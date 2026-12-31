"""Shared admission control and disposable scratch for local foreground jobs."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import re
import select
import shutil
import stat
import subprocess
import sys
import tempfile

GIB = 1024**3
POOL = Path(__file__).resolve().parents[1] / ".local" / "task-scratch"
SYSTEM_TMP = Path("/tmp").resolve()


def report(**record):
    print(json.dumps(record, sort_keys=True), file=sys.stderr, flush=True)


def allocated(root):
    """Conservative allocation estimate. Never follow symlinks or ignore errors."""
    total = 0
    with os.scandir(root) as entries:
        for entry in entries:
            try:
                if entry.is_dir(follow_symlinks=False):
                    total += allocated(entry.path)
                else:
                    total += entry.stat(follow_symlinks=False).st_blocks * 512
            except FileNotFoundError:
                # A concurrent role may have finished and released scratch.
                continue
    return total


def scratch_path(entry):
    # Derive the path from our reservation, never from a child-written path
    # or from a scan of a shared temporary directory.
    if entry.name.startswith("tmp-"):
        return SYSTEM_TMP / ("comm-verify-" + entry.name)
    return entry


def check_directory(path):
    info = path.lstat()
    if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid():
        raise ValueError(f"unexpected scratch path {path}")
    return info


def reserve(pool, task, peak, *, system_tmp=False):
    # Directory creation publishes the reservation under the lock. A crash
    # leaves it charged until the owner has checked all readers.
    pool.mkdir(mode=0o700, parents=True, exist_ok=True)
    if pool.is_symlink() or pool.stat().st_uid != os.getuid():
        raise ValueError("expected an owned scratch pool")
    if task and (task.stat().st_dev != pool.stat().st_dev or
                 task.is_relative_to(pool) or pool.is_relative_to(task)):
        raise ValueError("task and pool must be separate directories on one volume")
    if system_tmp and (SYSTEM_TMP.stat().st_dev != pool.stat().st_dev or
                       (task and SYSTEM_TMP.is_relative_to(task))):
        raise ValueError("system temporary space must be outside the task on the pool volume")
    with (pool / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        jobs = {}
        observed = {}
        for entry in pool.iterdir():
            if entry.name == ".lock":
                continue
            match = re.fullmatch(r"(?:job|tmp)-([1-9][0-9]*)-([0-9]+)-[a-z0-9_]+", entry.name)
            if not match:
                raise ValueError(f"unexpected entry in scratch pool {entry}")
            scratch = scratch_path(entry)
            try:
                check_directory(entry)
                if scratch != entry:
                    check_directory(scratch)
                observed[entry.name] = allocated(scratch)
            except FileNotFoundError:
                if not entry.exists():
                    continue  # released between listing and measurement
                # A missing external path does not prove the job has exited.
                observed[entry.name] = 0
            jobs[entry.name] = int(match[1])
        retained = allocated(task) if task else 0
        disk = shutil.disk_usage(pool)
        floor = min(100 * GIB, disk.total // 10)
        # Retained outputs already reduce free space. Their block counts can
        # also include shared APFS extents, so report them only for diagnostics.
        budget = max(0, disk.free - floor) // 2
        reserved = sum(max(peak_gib * GIB, observed[name]) for name, peak_gib in jobs.items())
        # Keep active peaks charged in full, even if jobs have started writing.
        available = max(0, budget - reserved)
        report(pool=str(pool), free_bytes=disk.free, floor_bytes=floor,
               task=str(task) if task else None, retained_bytes=retained,
               budget_bytes=budget, reservations_gib=jobs, reserved_bytes=reserved,
               scratch_bytes=observed, available_gib=available // GIB,
               system_tmp_paths={name: str(scratch_path(pool / name))
                                 for name in jobs if name.startswith("tmp-")})
        if peak is None:
            return None
        if peak <= 0:
            raise ValueError("peak must be positive")
        if peak * GIB > available:
            raise ValueError(f"cannot reserve {peak} GiB with {available // GIB} GiB available. "
                             "Stagger jobs or reduce the working set")
        kind = "tmp" if system_tmp else "job"
        entry = Path(tempfile.mkdtemp(prefix=f"{kind}-{peak}-{os.getpid()}-", dir=pool))
        if system_tmp:
            try:
                scratch_path(entry).mkdir(mode=0o700)
            except OSError:
                entry.rmdir()
                raise
        return entry


def run(pool, task, peak, command, *, system_tmp=False):
    entry = reserve(pool, task, peak, system_tmp=system_tmp)
    job = scratch_path(entry)
    # Keep the directory inode alive across the command, including if renamed.
    directory = os.open(job, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        return execute(job, directory, peak, command, entry)
    finally:
        os.close(directory)


def execute(job, directory, peak, command, entry):
    reservation = check_directory(entry)

    def unchanged():
        return (os.path.samestat(os.fstat(directory), job.lstat()) and
                os.path.samestat(reservation, entry.lstat()))

    report(scratch=str(job), peak_gib=peak, reservation=str(entry))
    env = dict(os.environ, COMM_VERIFY_SCRATCH=str(job), TMPDIR=str(job),
               TMP=str(job), TEMP=str(job))
    # Only foreground commands with no surviving readers may use this runner.
    # Keep the reservation if the wrapper is interrupted or the path is replaced.
    # Detect background descendants that inherited the pipe. A command which
    # closes file descriptors still has to join its own children before exit.
    read_fd, write_fd = os.pipe()
    with os.fdopen(read_fd, "rb") as reader:
        try:
            with os.fdopen(write_fd, "wb") as writer:
                process = subprocess.Popen(command, env=env, pass_fds=(writer.fileno(),))
        except OSError:
            if unchanged():
                job.rmdir()  # launch failed, release only an empty directory
                if entry != job:
                    entry.rmdir()
            raise
        code = process.wait()
        eof = select.select([reader], [], [], 0)[0] and not reader.read(1)
    if code < 0 or not eof or not unchanged():
        report(retained=str(job), exit_code=code, reason="check process and path ownership")
        return 128 - code if code < 0 else 125
    size = allocated(job)
    if not unchanged():
        raise ValueError(f"scratch changed during accounting: {job}")
    shutil.rmtree(job)
    if entry != job:
        entry.rmdir()
    report(released=str(job), exit_code=code, scratch_end_bytes=size,
           over_estimate=size > peak * GIB, free_bytes=shutil.disk_usage(job.parent).free)
    return code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    status = actions.add_parser("status")
    status.add_argument("--task-dir", type=Path)
    launch = actions.add_parser("run")
    launch.add_argument("--task-dir", type=Path, required=True)
    launch.add_argument("--peak-gib", type=int, required=True)
    launch.add_argument("--system-tmp", action="store_true",
                        help="create this job's managed scratch under /tmp on the same volume")
    launch.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    try:
        task = args.task_dir.resolve(strict=True) if args.task_dir else None
        if args.action == "status":
            reserve(POOL, task, None)
            return 0
        command = args.command
        if command[:1] == ["--"]:
            command = command[1:]
        if not command:
            parser.error("expected a foreground command")
        return run(POOL, task, args.peak_gib, command, system_tmp=args.system_tmp)
    except (OSError, ValueError) as error:
        report(error=str(error))
        return 125


if __name__ == "__main__":
    sys.exit(main())
