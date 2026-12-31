# Manual replay

[One-command check](QUICKSTART.md) · [Check inputs](#check-the-inputs) · [Install Lean](#supply-the-lean-installation) · [Replay](#rebuild-and-check-the-proof) · [Troubleshooting](#find-the-first-failure) · [Source selection](#source-selection)

Start a single POSIX shell (`/bin/sh`) at the root of a clean checkout or extracted archive. Use a local filesystem with locking and a writable kit root for `.local/task-scratch`. Receipts go to new sibling directories by default. If needed, set `RECEIPT_PARENT` to an existing absolute path on the same volume, outside the scratch pool. Keep local logs and receipts out of version control. They may contain host-specific paths.

Run `python3 -ISB tools/task_space.py status` in the kit root. Check `available_gib` on stderr before each stage. Inputs need at least 1 and build needs at least 4 after SDK setup. With no other reservations, the build needs 8 GiB free above the disk safety margin (10% of the volume, capped at 100 GiB).

## Check the inputs

This step needs `python3` (CPython 3.9+ with its standard library), `mktemp` and `cat`. Choose one profile on the first line. Use the line shown for Linux x86-64. For macOS arm64, replace it with `name=joint-realize-darwin`. This checks the source and configuration without starting Lean.

```sh
name=joint-realize-linux
replay_joint_realize() (
  set -eu
  umask 077
  src=$(pwd -P)
  out=$(mktemp -d "${RECEIPT_PARENT:-${src%/*}}/realize.XXXXXXXX")
  printf 'Private receipts in %s\n' "$out"
  d=verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1
  stage=$1
  peak=$2
  shift 2
  rc=0
  python3 -ISB tools/task_space.py run --task-dir "$out" --peak-gib "$peak" -- \
    python3 -ISB verification/tools/lean_offline.py --repo "$src" \
    --profile "$src/$d/profiles/$name.json" --target-id "occurrence-$name" \
    --stage "$stage" --evidence-dir "$out/evidence" "$@" \
    >"$out/stdout" 2>"$out/stderr" || rc=$?
  cat "$out/stdout"
  cat "$out/stderr" >&2
  exit "$rc"
)
replay_joint_realize inputs 1 --seconds 30
```

Look for exit 0, `SHARED_CLI_COMPLETE` and 1,829 declared modules. The printed directory contains `evidence/receipt.json`. Its `source_gate` binds those modules and two tool files. Proof, toolchain and control execution remain `NOT_RUN`. Stop on failure. Keep the shell open for the next steps.

## Supply the Lean installation

Use the complete [Lean 4.35.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.35.0) at [eb6cafb7290e8bd5f2937522d8d804f58f02bafc](https://github.com/leanprover/lean4/commit/eb6cafb7290e8bd5f2937522d8d804f58f02bafc). The checker uses the bundled Lake shared library. Leave the SDK layout intact. The wrapper starts the driver with an empty home and clears inherited library search paths.

**Already installed or offline** — set `SDK` to the verified installation's absolute directory containing `bin/lean`, `bin/leanchecker` and `lib/lean`. Skip the download. Use distinct paths such as sibling `kit/` and `sdk/` directories. The project axiom scan uses a text prefix test, so the resolved kit path must not begin with the full resolved SDK path. Replay needs no network, Git checkout, external Lake packages, Mathlib, external solvers, pip packages, CUDA, GPU or NIC.

| Host | Matching distribution | Host runtime for the two tools and their Lean libraries |
| --- | --- | --- |
| Linux x86-64 | `lean-4.35.0-linux` | GNU/Linux with `/lib64/ld-linux-x86-64.so.2` and compatible glibc libraries including pthread, dl, m and rt |
| macOS arm64 | `lean-4.35.0-darwin_aarch64` | Native arm64 Python, system dynamic loader, libSystem and libc++ |

**Optional online setup** — this block sets `SDK` after downloading one official release archive, checking its SHA-256 and extracting it in a new sibling directory. Allow HTTPS access to GitHub release assets, a writable parent, `curl`, `zstd`, `tar` and room for the archive, intermediate tar and installation. Budget about 9 GiB for this step alone.

```sh
get_lean_sdk() (
  set -eu
  umask 077
  case "$1" in
    joint-realize-linux)
      dist=lean-4.35.0-linux
      sha=7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d ;;
    joint-realize-darwin)
      dist=lean-4.35.0-darwin_aarch64
      sha=c0c6f34f35ba1dcc5c4a5fd106fefab9eb5e8469712624dd2c868d51b63177c2 ;;
    *) exit 2 ;;
  esac
  dest=$(mktemp -d "$(pwd -P)/../sdk.XXXXXXXX")
  cd "$dest"
  curl -q -fLsS --proto '=https' --proto-redir '=https' --connect-timeout 15 --max-time 900 \
    -o "$dist.tar.zst" "https://github.com/leanprover/lean4/releases/download/v4.35.0/$dist.tar.zst"
  python3 -ISB - "$dist.tar.zst" "$sha" <<'PY'
import hashlib, sys
h = hashlib.sha256()
with open(sys.argv[1], 'rb') as f:
    for block in iter(lambda: f.read(1048576), b''):
        h.update(block)
if h.hexdigest() != sys.argv[2]:
    sys.exit("Lean archive SHA-256 mismatch")
PY
  zstd -q -d --single-thread "$dist.tar.zst" -o "$dist.tar"
  tar -xf "$dist.tar"
  cd "$dist"
  pwd -P
)
SDK=$(get_lean_sdk "$name")
```

## Rebuild and check the proof

The Linux manifest requests two workers for independent modules. The driver limits that count to the inherited CPU affinity, using one worker if affinity is unavailable. Linux parallelism needs Python support for `waitid` with `WNOWAIT`. See `native_execution.requested` and `native_execution.effective` in the receipt. Linux also checks ordered standard import paths, including implicit imports. The macOS profile uses the serial default without that extra policy. Both profiles check project dependencies, cold compilation and kernel replay before the named fresh check and load inventory.

**Before building**, use a foreground job with an enforced wall clock limit. The host must track the shell, evidence capture and every descendant, including Lean processes that start new sessions. It must terminate the whole tree on timeout, force any survivors to exit and confirm the job is empty. A timer on the shell's process group alone misses other sessions. On macOS a supervisor that follows child processes requires every parent to wait for its children and all workers to stay attached. If the host cannot provide these guarantees, stop after the inputs check.

In a supervised shell, run the following block. It reserves 4 GiB of scratch. Native commands share a 5,100-second budget capped at `ND_MAX_SECONDS` minus ten seconds (5,390 seconds if unset). The space manager provides no deadline. Leave time for setup, evidence and cleanup. For a longer job with a real 10,800-second allocation, the supervisor could pass `ND_MAX_SECONDS=10800` and `BUILD_SECONDS=10200`. These are limits. The run may need more time.

```sh
replay_joint_realize build 4 --seconds "${BUILD_SECONDS:-5100}" \
  --lean "${SDK:?set SDK to the Lean prefix}/bin/lean"
```

**For a batch job**, save the inputs block with your profile choice followed by the build block as `../replay.sh` in a private parent directory. Omit the download block. Have the supervisor run `/bin/sh -e ../replay.sh` from the kit root with `SDK` in the environment. This checks inputs again and stops on the first failure.

On a standalone Linux host where the systemd 255 user manager is the authorized supervisor, the following is an example for a 5,400-second allocation. It requires cgroup v2, the tools in `/usr/bin:/bin` and access to the same files. See `systemd-run(1)`, `systemd.service(5)` and `systemd.kill(5)`. On a scheduled host stay within the assigned job and use its supervisor.

Run this separate block in **Bash** from the kit root with `SDK` set. Use it only if the host has assigned exactly two logical CPUs to this job. Set `ASSIGNED_CPUS` to those two distinct decimal IDs, separated by a comma with no spaces or leading zeros. The service manager starts the process, so limiting the calling shell alone is insufficient. The block sets `CPUAffinity` on this service only (see `systemd.exec(5)`). Confirm the manager supports it and the host keeps the whole job on that pair. Otherwise use the host's approved supervisor or stop after inputs.

```bash
(
  set -eu
  pair='^(0|[1-9][0-9]*),(0|[1-9][0-9]*)$'
  if ! [[ ${ASSIGNED_CPUS:-} =~ $pair ]] || [[ ${BASH_REMATCH[1]} == "${BASH_REMATCH[2]}" ]]; then
    printf '%s\n' 'Set ASSIGNED_CPUS to two distinct assigned CPU IDs separated by a comma.' >&2
    exit 2
  fi
  systemd-run --user --wait --pipe --collect --same-dir --service-type=exec \
    -p "CPUAffinity=$ASSIGNED_CPUS" \
    -p ExitType=cgroup -p KillMode=control-group -p SendSIGKILL=yes \
    -p TimeoutStartSec=15s -p RuntimeMaxSec=5300s -p TimeoutStopSec=15s \
    --setenv="SDK=${SDK:?set SDK to the Lean prefix}" \
    --setenv="RECEIPT_PARENT=${RECEIPT_PARENT:-}" \
    --setenv=PATH=/usr/bin:/bin --setenv=CUDA_VISIBLE_DEVICES= \
    --setenv=ND_MAX_SECONDS=5300 --setenv=BUILD_SECONDS=5100 \
    -- /bin/sh -e ../replay.sh </dev/null
)
```

For this example, compare the **build** file `evidence/receipt.json` with the host allocation. Require `native_execution.affinity` to list exactly the assigned pair in ascending order, with `native_execution.requested` and `native_execution.effective` both equal to 2. A missing, null or mismatched value leaves the two-worker run unconfirmed. Keep the records. If the client is interrupted, the host must still stop the service, confirm cleanup and record the interruption as a failed run.

### Read the result

Require a successful supervisor exit and confirmed cleanup. If the job times out, leaves processes behind or reports `native_group_cleanup_refused`, keep the diagnostics and treat the proof as unresolved.

The shell prints the receipt directory immediately. The result and captured streams arrive when the run ends. Expect exit 0, `SHARED_CLI_COMPLETE`, `COLD_REPLAY_EXECUTED`, 1,829 each in `new_cold` and `new_points`, `fresh` naming `ODJointRealize`, and 1,829 project modules loaded for that root.

Check the empty `reused` list and `project_axioms.ODJointRealize` in `evidence/receipt.json`. The project scan excludes `propext`, `Classical.choice` and `Quot.sound`. The SDK guard checks both tools and 2,374 primary `Init`, `Lean` and `Std` objects before and after replay (`before_after` is `MATCH`). The host, loader and SDK remain trusted. The run does not rebuild the standard library.

Both profiles declare zero diagnostic proof controls. Expect `control_execution` to be `NOT_RUN`. To test **source rejection** separately, append a newline to [ODJointRealize.lean](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/lean/roots/ODJointRealize.lean) in a second disposable extraction and repeat the inputs block there. Expect exit 1, `SHARED_CLI_REFUSED` and a source identity error. Leave the original extraction intact.

## Find the first failure

Read `stdout` for the JSON result. The `stderr` file mixes runner events and plain status lines. Check that `released` matches `scratch`, the exit codes agree and the scratch path is gone. Retain `evidence/capture.json`, the receipt and both streams when produced.

- An unset `SDK` stops the shell before build. A missing explicit input can return 2. With a compiler path supplied, the platform check precedes the SDK check. Start with `evidence/wrapper-diagnostic.txt` for host or SDK mismatches. A refusal before launch has no shared receipt.
- For a loader failure check architecture, execute permissions, runtime libraries and the installation. Inspect `evidence/shared-cli.stderr` and the matching streams in `evidence/logs/`.
- Exit 125 can indicate refused scratch admission. A native timeout can record 124 while the wrapper returns 1. Check `last_command_refusal`, `evidence/commands.jsonl` and the receipt error together. Under parallel execution, the last refusal can belong to a stopped peer. An incomplete replay leaves the proof unresolved.

## Source selection

This edition selects one root, `ODJointRealize`. Its 1,829 Lean files, the [space manager](tools/task_space.py), [offline wrapper](verification/tools/lean_offline.py), [replay driver](verification/tools/lean_replay.py), two profiles and two manifests are all the project files required for replay. Each platform uses 1,834 of these files. You can check the inputs offline without access to the development repository.

| Native host | Profile | Pinned inputs |
| --- | --- | --- |
| Linux x86-64 | [joint-realize-linux](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/profiles/joint-realize-linux.json) | [Linux manifest](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/sources.joint-realize-linux.json) |
| macOS arm64 | [joint-realize-darwin](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/profiles/joint-realize-darwin.json) | [Darwin manifest](verification/examples/deepep-dispatch-core/rdma-transport-v1/normal-occurrence-delivery-v1/sources.joint-realize-darwin.json) |

The profiles share the same proof sources, ordered imports, expected project objects and standard library entries. Compiler and checker hashes are platform specific. Only Linux requests two workers and opts into the additional checks on standard imports. Darwin uses the serial path. The shared object expectations require a separate native check on each platform.

### Reading the replay records

The two manifests preserve a historical Linux summary of the larger source selection in `source_scope`. Those records predate the import reduction. It includes timings and an incomplete larger job that stopped at a module outside this selection. For this proof, check the fresh result for `ODJointRealize` and its 1,829 modules in the receipt from your own run.
