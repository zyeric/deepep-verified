"""Check the pinned DeepEP dispatch proof on a native CPU."""
import sys

if __name__ == "__main__" and not (sys.flags.isolated and sys.flags.no_site):
    import os
    os.execv(sys.executable, [sys.executable, "-ISB", *sys.argv])

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1"
PYTHON = [sys.executable, "-ISB"]
HOSTS = {
    ("Linux", "x86_64"): ("linux", "linux", "c8531faaa4a93d5a4dae0c742cbc1bd42a2993594d02f93a9d629ebf299fb2c8"),
    ("Darwin", "arm64"): ("darwin", "darwin_aarch64", "55132a570e3dfc6203626944b262793c0f0f6a8230c0d09344a06ac992fac4a9"),
}


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1048576), b""):
            h.update(chunk)
    return h.hexdigest()


def find_sdk(explicit, profile):
    if explicit is not None:
        if not explicit:
            raise ValueError("Empty SDK path")
        prefix = Path(explicit).expanduser().resolve()
        if not (prefix / "bin/lean").is_file():
            raise ValueError(f"No bin/lean under {prefix}. Supply the Lean 4.35.0 installation directory.")
        return prefix
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    candidates = [elan / "toolchains/leanprover--lean4---v4.35.0"]
    binary = shutil.which("lean")
    if binary:
        candidates.append(Path(binary).resolve().parent.parent)
    tools = json.loads((DATA / f"sources.{profile}.json").read_bytes())["tools"]
    for prefix in candidates:
        if all((prefix / "bin" / k).is_file() and digest(prefix / "bin" / k) == v
               for k, v in tools.items()):
            return prefix.resolve()
    return None


def download(suffix, expected):
    # Runs inside the build reservation. Only unpack an exact release archive.
    work = Path(os.environ["COMM_VERIFY_SCRATCH"])
    name = "lean-4.35.0-" + suffix
    archive = work / (name + ".zip")
    url = "https://github.com/leanprover/lean4/releases/download/v4.35.0/" + archive.name
    subprocess.run(["curl", "-q", "-fLsS", "--proto", "=https", "--proto-redir", "=https",
                    "--connect-timeout", "15", "--max-time", "900", "-o", archive, url], check=True)
    if digest(archive) != expected:
        raise ValueError("Lean archive SHA-256 mismatch. Refusing to extract.")
    subprocess.run(["unzip", "-q", archive, "-d", work], check=True, env={"PATH": "/usr/bin:/bin"})
    archive.unlink()
    return work / name


def processes():
    # No command lines or environment data. Lean may create new process groups.
    rows = subprocess.check_output(["/bin/ps", "-A", "-o", "pid=,ppid=,state="],
                                   text=True, timeout=3)
    return {int(pid): (int(parent), state[0]) for pid, parent, state in
            (line.split() for line in rows.splitlines())}


def stop_tree(job):
    """Stop parents before enumerating children. This replay joins its workers."""
    frozen = []
    deadline = time.monotonic() + 15

    def freeze(pid, parent):
        owner, state = processes().get(pid, (None, None))
        if owner != parent or state == "Z":
            return
        # The leader is unreaped, and each other parent is already stopped.
        try:
            os.kill(pid, signal.SIGSTOP)
        except ProcessLookupError:
            return
        frozen.append(pid)
        while time.monotonic() < deadline:
            table = processes()
            owner, state = table.get(pid, (None, None))
            if owner != parent or state == "Z":
                return
            if state == "T":
                for child, (ppid, _) in table.items():
                    if ppid == pid:
                        freeze(child, pid)
                return
            time.sleep(.02)
        raise TimeoutError("Could not stop all workers")

    try:
        freeze(job.pid, os.getpid())
    finally:
        for pid in reversed(frozen):
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        job.wait(timeout=5)
    while time.monotonic() < deadline:
        if not set(frozen).intersection(processes()):
            return
        time.sleep(.05)
    raise RuntimeError("Could not confirm worker cleanup. Inspect the retained scratch directory.")


def supervise(command, out, seconds):
    cancelled = False

    def cancel(*_):
        nonlocal cancelled
        cancelled = True

    if os.getpid() not in processes():
        raise RuntimeError("Cannot supervise the replay on this host")
    signals = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)
    job = None
    saved = {sig: signal.signal(sig, cancel) for sig in signals}
    try:
        start = time.monotonic()
        with (out / "stdout").open("xb") as stdout, (out / "stderr").open("xb") as stderr:
            job = subprocess.Popen(command, stdout=stdout, stderr=stderr, start_new_session=True)
            report = 60
            while True:
                elapsed = time.monotonic() - start
                if cancelled or elapsed >= seconds:
                    raise RuntimeError("Replay interrupted" if cancelled else "Replay timed out")
                if elapsed >= report:
                    print(f"  Still running ({int(elapsed // 60)} min).", flush=True)
                    report += 60
                try:
                    code = job.wait(timeout=min(1, seconds - elapsed))
                    if cancelled:
                        raise RuntimeError("Replay interrupted")
                    return code
                except subprocess.TimeoutExpired:
                    pass
    except BaseException:
        if job is not None and job.returncode is None:
            stop_tree(job)
        raise
    finally:
        for sig, previous in saved.items():
            signal.signal(sig, previous)


def validate(out, stage):
    result = json.loads((out / "stdout").read_bytes())
    receipt = out / "evidence/receipt.json"
    if (result["status"] != "SHARED_CLI_COMPLETE" or result["stage"] != stage
            or result["evidence"] != "PRESERVED" or result["receipt_sha256"] != digest(receipt)
            or result["declared_project_modules"] != 1829):
        raise ValueError("Incomplete replay or inconsistent receipt")
    if stage == "build" and not (
            result["proof_execution"] == "COLD_REPLAY_EXECUTED" and result["before_after"] == "MATCH"
            and result["new_cold"] == result["new_points"] == 1829 and result["fresh"] == ["ODJointRealize"]):
        raise ValueError("Incomplete proof check")


# The package builder pins the five reader files and one independent regression file.
READER = {
    "Counterexamples": "2795a6c54670f2adc3df305fd0f48f3f720795002e5d276fae992049d882ee8a",
    "Specification": "f85199bcdc2e7cec458003df3b4aef9cde11b09a88f167f9bd95ff1d0ed54e86",
    "Protocol": "6274e9cfc341c7f37a28351a9aea13b27eea4d956fa2f969be4e1c4fbbdf6852",
    "Assumptions": "d9aa5422ae57d324316d0ac7bd9eeee33bc4ad78c757324199cee8b47ac9dd65",
    "Correctness": "aa2a6393929a37cc147ee39c8c25049080345fb009dae4c63f129f8d4a2d83e6",
    "Audit": "2c6999701c7b55e066ee8d2dabc4b47e84db382ae49eaf37167a21cfdf5490fa"
}


def check_reader_sources(root):
    if len(READER) != 6:
        raise ValueError("Missing reader inventory")
    for name, expected in READER.items():
        if digest(root / "DeepEP" / (name + ".lean")) != expected:
            raise ValueError(f"Reader source differs: DeepEP/{name}.lean")


def check_reader(sdk, profile, objects, work):
    """Use the replay's exact objects, without changing its imports or receipt."""
    manifest = json.loads((DATA / f"sources.{profile}.json").read_bytes())
    for name, expected in manifest["tools"].items():
        if digest(sdk / "bin" / name) != expected:
            raise ValueError(f"Unexpected tool: {name}")
    for name, item in manifest["modules"].items():
        if digest(objects / (name.replace(".", "/") + ".olean")) != item["expected_object"]:
            raise ValueError(f"Unexpected project object: {name}")
    src = work / "DeepEP"
    src.mkdir(parents=True)
    for name in READER:
        shutil.copyfile(ROOT / "DeepEP" / (name + ".lean"), src / (name + ".lean"))
    check_reader_sources(work)
    env = dict(HOME=str(work), TMPDIR=str(work), PATH=str(sdk / "bin") + ":/usr/bin:/bin",
               LEAN_SYSROOT=str(sdk), LEAN_PATH=os.pathsep.join([str(work), str(objects)]),
               LEAN_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="")
    checked = {}
    for name in READER:
        module = "DeepEP." + name
        subprocess.run([sdk / "bin/lean", "-j1", "-s65536", "-DwarningAsError=true",
                        "-o", src / (name + ".olean"), src / (name + ".lean")],
                       stdout=sys.stderr, cwd=work, env=env, check=True)
        result = subprocess.run([sdk / "bin/leanchecker", "-v", module],
                                text=True, capture_output=True, cwd=work, env=env)
        if result.returncode or result.stdout.strip() != "replaying " + module or result.stderr:
            raise RuntimeError(f"{module}: {result.stdout}{result.stderr}")
        checked[name] = digest(src / (name + ".olean"))
    check_reader_sources(work)
    return dict(sources=READER, objects=checked, root=manifest["modules"]["ODJointRealize"]["expected_object"])


def replay_and_read(sdk, profile, args, receipt):
    # The offline driver owns stdout. Keep reader evidence separate from its JSON.
    work = Path(os.environ["COMM_VERIFY_SCRATCH"])
    command = [*PYTHON, ROOT / "verification/tools/lean_offline.py", *args, "--lean", sdk / "bin/lean"]
    code = subprocess.run(command).returncode
    if code:
        raise SystemExit(code)
    objects, = work.glob("offline-attempt-*/replay/objects")
    report = check_reader(sdk, profile, objects, work / "reader")
    with receipt.open("x") as f:
        json.dump(report, f, indent=2, sort_keys=True)


def run_stage(parent, profile, stage, sdk=None, reader=False):
    build = stage == "build"
    fetch = build and sdk is None
    out = parent / stage
    out.mkdir()
    args = ["--repo", ROOT, "--profile", DATA / "profiles" / (profile + ".json"),
            "--target-id", "occurrence-" + profile, "--stage", stage, "--evidence-dir", out / "evidence",
            "--seconds", "5100" if build else "30"]
    wrapper = ROOT / "verification/tools/lean_offline.py"
    if reader:
        command = [*PYTHON, __file__, "--replay-and-read", str(sdk) if sdk else "",
                   out / "reader.json", *args]
    elif fetch:
        command = [*PYTHON, __file__, "--download-and-run", *args]
    else:
        command = [*PYTHON, wrapper, *args]
        if build:
            command.extend(["--lean", sdk / "bin/lean"])
    peak = 9 if fetch else 4 if build else 1
    runner = [*PYTHON, ROOT / "tools/task_space.py", "run", "--task-dir", out,
              "--peak-gib", str(peak), "--", *command]
    code = supervise(runner, out, 6600 if fetch else 5400 if build else 90)
    if code:
        for path in [out / "stderr", out / "stdout", out / "evidence/wrapper-diagnostic.txt"]:
            if path.is_file():
                print(path.read_text(errors="replace")[-1500:], file=sys.stderr)
        raise RuntimeError(f"{stage} failed (exit {code}). See {out}")
    validate(out, stage)
    if reader:
        report = json.loads((out / "reader.json").read_bytes())
        if report["sources"] != READER or report["objects"].keys() != READER.keys():
            raise ValueError("Incomplete reader check")


def main():
    if sys.version_info < (3, 9):
        raise ValueError("Use CPython 3.9 or later")
    host = (platform.system(), platform.machine())
    if host not in HOSTS:
        raise ValueError("Use native Linux x86-64 or macOS arm64")
    name, suffix, expected = HOSTS[host]
    if sys.argv[1:2] == ["--replay-and-read"]:
        sdk = Path(sys.argv[2]) if sys.argv[2] else download(suffix, expected)
        return replay_and_read(sdk, "joint-realize-" + name, sys.argv[4:], Path(sys.argv[3]))
    if sys.argv[1:2] == ["--download-and-run"]:
        sdk = download(suffix, expected)
        os.execv(sys.executable, [*PYTHON, ROOT / "verification/tools/lean_offline.py",
                                  *sys.argv[2:], "--lean", sdk / "bin/lean"])
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reader", action="store_true", help="also check the five reader modules and the regression file")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inputs-only", action="store_true", help="check files offline without running Lean")
    mode.add_argument("--sdk", help="use this Lean 4.35.0 directory without downloading")
    args = parser.parse_args()
    os.chdir(ROOT)
    os.umask(0o077)
    profile = "joint-realize-" + name
    parent = Path(os.environ.get("RECEIPT_PARENT", ROOT.parent)).resolve()
    out = Path(tempfile.mkdtemp(prefix="deepep-replay-", dir=parent))
    print(f"Private receipts: {out}", flush=True)
    print(f"Checking inputs ({profile})…", flush=True)
    run_stage(out, profile, "inputs")
    if args.reader:
        check_reader_sources(ROOT)
        print("Reader sources OK (5 modules plus 1 regression file).", flush=True)
    if args.inputs_only:
        print("Inputs OK (1,829 modules). Proof NOT_RUN.")
        return
    sdk = find_sdk(os.environ.get("SDK") if args.sdk is None else args.sdk, profile)
    if sdk is None:
        if not all(shutil.which(tool) for tool in ("curl", "unzip")):
            raise ValueError("Install curl and unzip, or supply --sdk PATH")
        print("Downloading and checking Lean 4.35.0 from GitHub in temporary storage.", flush=True)
    else:
        # The Lean inventory excludes paths prefixed by the SDK string.
        actual = (sdk / "bin/lean").resolve(strict=True).parent.parent
        if str((ROOT / ".local/task-scratch").resolve()).startswith(str(actual)):
            raise ValueError("Use separate checkout and SDK paths without a shared SDK prefix")
        print(f"Using {sdk}", flush=True)
    print("Starting cold replay of 1,829 modules. Allow about an hour or more.", flush=True)
    run_stage(out, profile, "build", sdk, reader=args.reader)
    if args.reader:
        print("Reader check passed: DeepEP.Audit and its four reader dependencies, plus DeepEP.Counterexamples.")
    print("PASS: ODJointRealize — 1,829 modules compiled and kernel-checked.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(f"Verification stopped: {error}")
