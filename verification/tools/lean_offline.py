"""Run one explicitly pinned source-only or cold proof task using shared Lean replay."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import stat
import subprocess
import sys
import tempfile

DRIVER = Path('verification/tools/lean_replay.py')
STANDARD = ('Init', 'Lean', 'Std')


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def repo_file(repo, name):
    rel = Path(name)
    need(not rel.is_absolute() and '..' not in rel.parts, 'canonical relative input')
    path = repo / rel
    if not path.is_file():
        raise FileNotFoundError(rel)
    need(path.resolve(strict=True) == path, 'regular input; symlinks are outside the export contract')
    return path


def load_profile(repo, profile_path, expected_target, initial):
    if not profile_path.is_file():
        raise FileNotFoundError('explicit profile')
    profile_raw = profile_path.read_bytes()
    need(sha256(profile_raw).hexdigest() == initial['profile_sha256'], 'profile bytes changed before selection')
    profile = json.loads(profile_raw)
    need(target_id(expected_target), 'safe target identifier')
    need(profile['schema'] == 'comm-verify.lean-offline-profile.v1' and
         profile['target_id'] == expected_target, 'profile target identity')
    driver = repo_file(repo, DRIVER)
    manifest = repo_file(repo, profile['manifest']['path'])
    manifest_raw = manifest.read_bytes()
    need(digest(driver) == profile['replay_sha256'] == initial['driver_sha256'] and
         sha256(manifest_raw).hexdigest() == profile['manifest']['sha256'] == initial['manifest_sha256'],
         'shared driver and manifest identity')
    data = json.loads(manifest_raw)
    fresh = profile['fresh']
    need(fresh and len(fresh) == len(set(fresh)) and
         set(fresh) <= set(data['roots']) & set(data['inventory_roots']), 'named original fresh/load roots')
    negative_names = sorted(Path(path).stem for path in data['negative'])
    need(type(profile['require_controls']) is bool and
         (not profile['require_controls'] or negative_names) and
         len(set(negative_names)) == len(negative_names) and
         negative_names == sorted(profile['negative_names']), 'configured diagnostic controls')
    need(profile['lean_commit'] == data['lean_commit'], 'engine revision binding')
    return profile, driver, manifest, data


def installed(args, data):
    compiler = args.lean.resolve(strict=True)
    need(compiler.name == 'lean', 'explicit compiler binary must be named lean')
    checker = compiler.with_name('leanchecker')
    tools = {path.name: digest(path) for path in (compiler, checker)}
    need(tools == data['tools'], 'tool byte identities')
    lib = compiler.parent.parent / 'lib/lean'
    if not lib.is_dir():
        raise FileNotFoundError('explicit Lean standard library')
    inventory = {}
    for namespace in STANDARD:
        shim = lib / (namespace + '.olean')
        if shim.is_file():
            inventory[namespace] = digest(shim)
        for path in sorted((lib / namespace).rglob('*.olean')):
            name = '.'.join(path.relative_to(lib).with_suffix('').parts)
            need(path.resolve(strict=True) == path and name not in inventory, 'primary object path identity')
            inventory[name] = digest(path)
    expected = {name: row['object'] for name, row in data['stdlib'].items()}
    need(expected and inventory == expected, 'exact installed Init/Lean/Std membership and object vector')
    return compiler, tools, inventory


def command(args, repo, driver, manifest, profile, compiler, output):
    argv = [sys.executable, '-ISB', str(driver), '--repo', str(repo),
            '--manifest', str(manifest), '--stage', args.stage,
            '--output', str(output), '--seconds', str(args.seconds)]
    if args.stage == 'build':
        argv.extend(['--lean', str(compiler), '--fresh', *profile['fresh']])
    return argv


def verify_receipt(receipt, profile, data, stage):
    need(receipt['ok'] and receipt['stage'] == stage and
         receipt['driver'] == profile['replay_sha256'] and
         receipt['manifest'] == profile['manifest']['sha256'], 'actual shared receipt binding')
    summary = dict(stage=stage, declared_project_modules=len(data['modules']))
    if stage == 'inputs':
        need(not any(receipt[name] for name in ('compiled', 'kernel', 'fresh', 'loaded', 'negative', 'reused')),
             'source-only receipt unexpectedly contains proof execution')
        return {**summary, 'proof_execution': 'NOT_RUN', 'toolchain': 'NOT_RUN', 'control_execution': 'NOT_RUN'}
    need(receipt['tools'] == data['tools'] and not receipt['reused'] and receipt['compiled'] == receipt['kernel'] and
         set(receipt['compiled']) == set(data['modules']) and
         len(receipt['compiled']) == len(data['modules']), 'complete cold compile and kernel point')
    need(receipt['fresh'] == profile['fresh'] and set(receipt['loaded']) == set(data['inventory_roots']) and
         receipt['project_axioms'] == {root: [] for root in data['inventory_roots']},
         'whole fresh, loaded roots and project axiom inventory')
    need(sorted(x['name'] for x in receipt['negative']) == sorted(profile['negative_names']) and
         all(x['exit'] == 1 for x in receipt['negative']), 'actual diagnostic refusals')
    return {**summary, 'proof_execution': 'COLD_REPLAY_EXECUTED', 'new_cold': len(receipt['compiled']),
            'new_points': len(receipt['kernel']), 'fresh': receipt['fresh'],
            'loaded': {key: {'project':len(row['project']), 'stdlib':len(row['stdlib'])}
                       for key, row in receipt['loaded'].items()},
            'control_execution': 'EXECUTED' if profile['negative_names'] else 'NOT_RUN',
            'negative_diagnostics': sorted(profile['negative_names'])}


def target_id(value):
    return re.fullmatch(r'[a-z0-9][a-z0-9-]{0,63}', value) is not None


def json_line(record):
    return (json.dumps(record, sort_keys=True) + '\n').encode()


def input_identities(args):
    found = dict(profile_sha256=None, manifest_sha256=None, driver_sha256=None, task_space_sha256=None)
    repo = args.repo.resolve()
    if repo.is_dir():
        for member,key in ((DRIVER,'driver_sha256'), (Path('tools/task_space.py'),'task_space_sha256')):
            try:
                found[key] = digest(repo_file(repo, member))
            except (OSError, ValueError):
                pass
    try:
        raw = args.profile.read_bytes()
        found['profile_sha256'] = sha256(raw).hexdigest()
        profile = json.loads(raw)
        found['manifest_sha256'] = digest(repo_file(repo, profile['manifest']['path']))
    except (OSError, ValueError, KeyError, TypeError):
        pass
    return found


class Attempt:
    def __init__(self):
        self.path = None
        self.identity = None
        self.started = False

    def claim(self, scratch, args):
        path = Path(tempfile.mkdtemp(prefix='offline-attempt-', dir=scratch))
        current = path.stat()
        need(current.st_uid == os.getuid() and not (current.st_mode & 0o077), 'owner-only attempt directory')
        self.path, self.identity = path, current
        marker = dict(schema='comm-verify.lean-offline-attempt.v1', id=path.name,
                      pid=os.getpid(), target_id=args.target_id, stage=args.stage)
        with (path/'attempt.json').open('xb') as stream:
            stream.write(json_line(marker))
        return path

    def owned(self):
        try:
            return (self.path is not None and self.path.resolve(strict=True) == self.path and
                    os.path.samestat(self.identity, self.path.lstat()))
        except FileNotFoundError:
            return False

    def report(self):
        return dict(namespace=self.path.name if self.path is not None else None,
                    shared_process_started=self.started)


class PrivateEvidence:
    """Capture only named data products from this invocation, never rebuildable objects."""

    def __init__(self, requested, scratch):
        self.scratch = scratch
        parent = requested.absolute().parent.resolve(strict=True)
        path = parent / requested.name
        need(path.name not in ('', '.', '..') and not path.is_relative_to(scratch), 'new evidence outside admitted scratch')
        # A successful mkdir owns the directory; there is no adoption of an existing path.
        path.mkdir(mode=0o700)
        self.root = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        current = os.fstat(self.root)
        if current.st_uid != os.getuid() or (current.st_mode & 0o077):
            self.close()
            raise ValueError('owner-only evidence directory')
        self.files = {}
        self.missing = []
        self.refused = []

    @staticmethod
    def output(directory, name):
        mode = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
        return os.fdopen(os.open(name, mode, 0o600, dir_fd=directory), 'wb')

    def bytes(self, name, raw):
        with self.output(self.root, name) as stream:
            stream.write(raw)
        self.files[name] = dict(bytes=len(raw), sha256=sha256(raw).hexdigest())

    def copy(self, source, directory, name, label):
        if not source.exists() and not source.is_symlink():
            self.missing.append(label)
            return
        try:
            need(source.resolve(strict=True) == source and source.is_relative_to(self.scratch),
                 'stream requires a real scratch path')
            flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
            with os.fdopen(os.open(source, flags), 'rb') as stream:
                metadata = os.fstat(stream.fileno())
                need(stat.S_ISREG(metadata.st_mode) and metadata.st_nlink == 1, 'unique regular invocation stream')
                count, hashed = 0, sha256()
                with self.output(directory, name) as out:
                    while chunk := stream.read(1024 * 1024):
                        out.write(chunk)
                        hashed.update(chunk)
                        count += len(chunk)
                need(count == metadata.st_size, 'complete invocation stream')
            self.files[label] = dict(bytes=count, sha256=hashed.hexdigest())
        except (OSError, ValueError):
            self.refused.append(label)

    def streams(self, attempt):
        if not attempt.started:
            self.missing.append('no shared process for this attempt')
            return
        if not attempt.owned():
            self.refused.append('owned attempt directory changed')
            return
        outputs = attempt.path / 'replay'
        for path, name in (
            (outputs/'receipt.json','receipt.json'),
            (outputs/'commands.jsonl','commands.jsonl'),
            (attempt.path/'shared-cli.stdout','shared-cli.stdout'),
            (attempt.path/'shared-cli.stderr','shared-cli.stderr'),
            (attempt.path/'attempt.json','attempt.json'),
        ):
            self.copy(path,self.root,name,name)
        log_root = outputs / 'logs'
        if not log_root.exists() and not log_root.is_symlink():
            self.missing.append('logs/')
            self.check_ledger()
            return
        if not log_root.is_dir() or log_root.resolve(strict=True) != log_root:
            self.refused.append('logs/')
            return
        os.mkdir('logs',mode=0o700,dir_fd=self.root)
        fd = os.open('logs',os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,dir_fd=self.root)
        try:
            for path in sorted(log_root.iterdir()):
                if path.suffix not in ('.stdout','.stderr') or '\\' in path.name or any(ord(c)<32 for c in path.name):
                    self.refused.append('unexpected command stream entry')
                    continue
                self.copy(path,fd,path.name,'logs/'+path.name)
        finally:
            os.close(fd)
        self.check_ledger()

    def check_ledger(self):
        if 'commands.jsonl' not in self.files:
            return
        fd = os.open('commands.jsonl',os.O_RDONLY | os.O_NOFOLLOW,dir_fd=self.root)
        try:
            with os.fdopen(fd,'rb') as stream:
                for line in stream:
                    row = json.loads(line)
                    label = row['label']
                    need(isinstance(label,str) and Path(label).name == label and '\\' not in label,
                         'regular command label')
                    for channel in ('stdout','stderr'):
                        rel = 'logs/' + label + '.' + channel
                        if self.files.get(rel,{}).get('sha256') != row[channel]:
                            self.refused.append(rel)
        except (KeyError,ValueError,TypeError):
            self.refused.append('commands.jsonl')

    def close(self):
        os.close(self.root)


def scratch_root():
    if 'COMM_VERIFY_SCRATCH' not in os.environ:
        raise FileNotFoundError('managed scratch admission')
    return Path(os.environ['COMM_VERIFY_SCRATCH']).resolve(strict=True)


def run(args, attempt, initial):
    repo = args.repo.resolve(strict=True)
    profile, driver, manifest, data = load_profile(repo, args.profile, args.target_id, initial)
    if args.describe:
        return dict(status='STATIC_PROFILE_BOUND', target_id=args.target_id, requested_stage=args.stage,
                    manifest_sha256=profile['manifest']['sha256'], named_fresh=profile['fresh'],
                    named_controls=profile['negative_names'], proof_execution='NOT_RUN')
    scratch = scratch_root()
    need(args.seconds > 0, 'positive replay budget')
    compiler, tools, standards = None, None, None
    if args.stage == 'build':
        if args.lean is None:
            raise FileNotFoundError('explicit Lean compiler')
        need(profile['platform'] == {'os':platform.system(), 'machine':platform.machine()},
             'profile operating system and architecture')
        compiler, tools, standards = installed(args, data)
    workspace = attempt.claim(scratch, args)
    output = workspace / 'replay'
    need(not output.exists() and not output.is_symlink(), 'new owned replay output')
    home = workspace / 'home'
    home.mkdir()
    env = dict(PATH='/usr/bin:/bin', HOME=str(home), TMPDIR=str(workspace), TMP=str(workspace),
               TEMP=str(workspace), COMM_VERIFY_SCRATCH=str(workspace), CUDA_VISIBLE_DEVICES='')
    if 'ND_MAX_SECONDS' in os.environ:
        env['ND_MAX_SECONDS'] = os.environ['ND_MAX_SECONDS']
    with (workspace/'shared-cli.stdout').open('xb') as out, (workspace/'shared-cli.stderr').open('xb') as err:
        with subprocess.Popen(command(args, repo, driver, manifest, profile, compiler, output),
                              cwd=repo, env=env, stdout=out, stderr=err) as process:
            attempt.started = True
            try:
                result = process.wait()
            except KeyboardInterrupt:
                if process.poll() is None:
                    process.terminate()
                try:
                    process.wait(timeout=6)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
                raise
    if standards is not None:
        need(installed(args, data) == (compiler, tools, standards), 'tool and installed standard post-guard')
    need(digest(driver) == profile['replay_sha256'] and
         digest(manifest) == profile['manifest']['sha256'], 'driver and manifest post-guard')
    receipt_path = output / 'receipt.json'
    if result:
        answer = dict(status=('NOT_RUN_MISSING_EXPLICIT_INPUT' if result == 2 else 'SHARED_CLI_REFUSED'),
                      exit=result, target_id=args.target_id)
        if receipt_path.is_file():
            answer['receipt_sha256'] = digest(receipt_path)
        ledger = output / 'commands.jsonl'
        if ledger.is_file():
            failures = [record for record in map(json.loads,ledger.read_text().splitlines())
                        if record['exit'] != (1 if record['label'].startswith('negative-') else 0)]
            if failures:
                answer['last_command_refusal'] = {key: failures[-1][key]
                                                  for key in ('label','exit','stdout','stderr')}
        return answer
    need(receipt_path.is_file(), 'successful shared process returned no receipt')
    summary = verify_receipt(json.loads(receipt_path.read_bytes()), profile, data, args.stage)
    answer = dict(status='SHARED_CLI_COMPLETE', target_id=args.target_id, receipt_sha256=digest(receipt_path), **summary)
    if standards is not None:
        vector = sha256(json.dumps(standards,sort_keys=True,separators=(',', ':')).encode()).hexdigest()
        answer.update(installed_primary_objects=len(standards), installed_standard_vector_sha256=vector,
                      tools=tools, before_after='MATCH')
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--profile', type=Path, required=True)
    parser.add_argument('--target-id', required=True)
    parser.add_argument('--stage', choices=('inputs', 'build'), required=True)
    parser.add_argument('--lean', type=Path)
    parser.add_argument('--seconds', type=int, default=5400)
    parser.add_argument('--describe', action='store_true')
    parser.add_argument('--evidence-dir', type=Path, help='fresh owner-only directory outside scratch for private raw evidence')
    args = parser.parse_args()
    evidence = None
    attempt = Attempt()
    before = None
    detail = None
    response = dict(status='INTERRUPTED',exit=130)
    try:
        if args.evidence_dir is not None:
            evidence = PrivateEvidence(args.evidence_dir,scratch_root())
        before = input_identities(args)
        response = run(args,attempt,before)
    except FileNotFoundError as error:
        response = dict(status='NOT_RUN_MISSING_EXPLICIT_INPUT', exit=2)
        detail = str(error)
    except (KeyError, OSError, TypeError, ValueError) as error:
        response = dict(status='PROFILE_OR_RECEIPT_REFUSED', exit=1)
        detail = str(error)
    except KeyboardInterrupt:
        detail = 'interrupted through the foreground'
    finally:
        after = input_identities(args) if before is not None else None
        if before != after:
            changed = sorted(key for key,value in before.items() if after[key] != value)
            original = dict(status=response['status'],exit=response.get('exit',0))
            response.update(status='INPUT_IDENTITY_DRIFT', exit=1, prior_result=original,
                            changed_identities=changed)
            detail = '\n'.join(x for x in (detail,'Input identities changed: '+', '.join(changed)) if x)
        if evidence is not None:
            try:
                evidence.streams(attempt)
                response['evidence'] = 'PARTIAL' if evidence.refused else 'PRESERVED'
                if evidence.refused and response.get('exit',0) == 0:
                    response.update(status='EVIDENCE_CAPTURE_REFUSED',exit=1)
                stdout = json_line(response)
                stderr = output_stderr(response)
                evidence.bytes('wrapper.stdout',stdout)
                evidence.bytes('wrapper.stderr',stderr)
                if detail:
                    evidence.bytes('wrapper-diagnostic.txt',(detail+'\n').encode())
                identity = dict(before=before, after=after)
                evidence.bytes('capture.json',json_line(dict(
                    schema='comm-verify.lean-offline-private-capture.v1', inputs=identity, attempt=attempt.report(),
                    result=response, files=evidence.files, unavailable=evidence.missing,
                    refused=evidence.refused, export='PRIVATE_RAW_ONLY')))
            except (OSError,ValueError):
                response.update(status='EVIDENCE_CAPTURE_REFUSED', evidence='PARTIAL', exit=response.get('exit') or 1)
            finally:
                evidence.close()
    sys.stdout.buffer.write(json_line(response))
    sys.stderr.buffer.write(output_stderr(response))
    return response.get('exit',0)


def output_stderr(response):
    return (response['status'] + '\n').encode() if response.get('exit',0) else b''


if __name__ == '__main__':
    raise SystemExit(main())
