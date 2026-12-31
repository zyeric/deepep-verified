# Verify the proof

Use CPython 3.9+ from the checkout root on Linux x86-64 or macOS arm64. Both commands use Lean 4.35.0 and can download it if needed.

## Try two rows

```sh
python3 example.py
```

The [example](TwoRows.lean) imports the real delivery specification. It checks two explicit receiver rows, their reversal and a weight swap that preserves both counts but fails tagged delivery. The [example runner](example.py) compiles and kernel-checks just these two modules. It trusts the installed standard library and skips protocol execution, progress and the full root check. Expect seconds with a local SDK. The first download is much larger than the example.

## Verify the full protocol model

```sh
python3 verify.py
```

The [script](verify.py) checks the inputs, rebuilds the root and all its project dependencies (1,829 modules in total) from source, runs the Lean kernel checker and checks the [root theorem](README.md#what-the-lean-root-proves) again in a fresh process. Allow about an hour or more on CPU. No GPU, NIC or external Lean packages are needed.

**Success** means exit code 0 and `PASS: ODJointRealize — 1,829 modules compiled and kernel-checked.` This verifies the conditional Lean result. The [CUDA implementation questions](README.md#what-remains-open) remain open.

## Before you run

- **Lean** — The script looks for Lean 4.35.0 under elan and on `PATH`. If missing, it uses `curl` and `unzip` to install an [official ZIP](https://github.com/leanprover/lean4/releases/tag/v4.35.0) temporarily after checking its SHA-256. For offline use, run `python3 verify.py --sdk /path/to/lean-4.35.0` with the directory containing `bin/lean`. The same `--sdk` option works for the example.
- **Disk** — Use a writable checkout and parent directory on a local volume. Keep 18 GiB free above the safety margin (10% of the volume, capped at 100 GiB), or 8 GiB above it with a local SDK.
- **Inputs only** — `python3 verify.py --inputs-only` checks the pinned files offline in seconds. It reports `Proof NOT_RUN` and never starts Lean.

## Include the reader files

Run `python3 verify.py --reader` **instead of a separate full run** to check the [five-file guide](PROOF_MAP.md#read-the-claim-in-five-files) too. The launcher reuses the freshly verified objects before cleanup, compiles the five reader files and [regression tests](DeepEP/Counterexamples.lean), and calls Lean’s kernel checker on each. Look for `Reader check passed` and the normal root PASS. The extra receipt is `build/reader.json`. With `--reader --inputs-only`, only the input files and reader source hashes are checked.

## If the check stops

Look in the printed private directory for each stage’s `stdout`, `stderr` and `evidence/receipt.json` when available. The launcher supervises the attached process tree using `/bin/ps`. It allows 90 minutes for a local build and 20 extra minutes for setup when downloading. A forced stop may retain scratch. Keep logs private.

See [manual replay](REPLAY.md) for platform details, longer jobs, alternate installation instructions and [troubleshooting](REPLAY.md#find-the-first-failure).
