"""Run the two-row Lean example on the actual delivery specification."""
import os
import sys

if __name__ == "__main__" and not (sys.flags.isolated and sys.flags.no_site):
    os.execv(sys.executable, [sys.executable, "-ISB", *sys.argv])

import argparse
import json
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
runner = runpy.run_path(str(ROOT / "verify.py"))


def check(sdk, profile):
    work = Path(os.environ["COMM_VERIFY_SCRATCH"])
    data = runner["DATA"]
    manifest = json.loads((data / f"sources.{profile}.json").read_bytes())
    spec = manifest["modules"]["ODSpec"]
    tools = {name: sdk / "bin" / name for name in ("lean", "leanchecker")}
    digest = runner["digest"]
    if {k: digest(p) for k, p in tools.items()} != manifest["tools"]:
        raise ValueError("Expected the pinned Lean 4.35.0 compiler and checker")
    shutil.copyfile(ROOT / spec["path"], work / "ODSpec.lean")
    shutil.copyfile(ROOT / "TwoRows.lean", work / "TwoRows.lean")
    if digest(work / "TwoRows.lean") != "65b5ef259f805e9241287552741a3d68a02088bf019a4beff7ec84845aa13b7f":
        raise ValueError("The example was edited. Restore TwoRows.lean for the published result.")
    if digest(work / "ODSpec.lean") != spec["sha256"]:
        raise ValueError("ODSpec source differs from the project manifest")
    env = dict(HOME=str(work), TMPDIR=str(work), PATH=str(sdk / "bin") + ":/usr/bin:/bin",
               LEAN_SYSROOT=str(sdk), LEAN_PATH=str(work),
               LEAN_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="")
    for module in ("ODSpec", "TwoRows"):
        subprocess.run([tools["lean"], "-j1", "-DwarningAsError=true", "-o", module + ".olean",
                        module + ".lean"], env=env, cwd=work, check=True)
        if module == "ODSpec" and digest(work / "ODSpec.olean") != spec["expected_object"]:
            raise ValueError("ODSpec object differs from the project manifest")
        result = subprocess.run([tools["leanchecker"], "-v", module], cwd=work,
                                         env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode or result.stdout.strip() != "replaying " + module:
            raise ValueError(result.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sdk", help="use an existing Lean 4.35.0 directory offline")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    host = (platform.system(), platform.machine())
    if host not in runner["HOSTS"]:
        parser.error("Use native Linux x86-64 or macOS arm64")
    name, suffix, expected = runner["HOSTS"][host]
    profile = "joint-realize-" + name
    if args.worker:
        sdk = Path(args.sdk) if args.sdk else runner["download"](suffix, expected)
        check(sdk, profile)
        return
    os.umask(0o077)
    sdk = runner["find_sdk"](args.sdk if args.sdk is not None else os.environ.get("SDK"), profile)
    if sdk is None:
        print("Downloading the pinned Lean 4.35.0 ZIP for this run…", flush=True)
    with tempfile.TemporaryDirectory(prefix="two-rows-", dir=ROOT) as tmp:
        cmd = [*runner["PYTHON"], ROOT / "tools/task_space.py", "run", "--task-dir", tmp,
               "--peak-gib", "1" if sdk else "9", "--", *runner["PYTHON"], Path(__file__).resolve(), "--worker"]
        if sdk:
            cmd.extend(["--sdk", sdk])
        if runner["supervise"](cmd, Path(tmp), 120 if sdk else 1320):
            for stream in ("stdout", "stderr"):
                print((Path(tmp) / stream).read_text(errors="replace"), file=sys.stderr)
            raise RuntimeError("Example did not complete")
    print("TwoRows checked with ODSpec")
    print("  Original and reversed rows preserve all four selections.")
    print("  Swapping weights 20 and 30 preserves both counts but violates tagged delivery.")
    print("Full protocol proof NOT_RUN. Use python3 verify.py for that.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as error:
        sys.exit(f"Example stopped: {error}")
