"""Replay an explicit Lean source closure with pinned tools and actual import paths.

This is manifest-driven build orchestration. Correctness is checked by the
shared Lean compiler/kernel and the supplied proof modules. No protocol name or
expected protocol execution is built into this tool. The source, dependency,
object and environment gates follow native-composition-v1/check.py; that older
sealed entry and its manifest remain unchanged.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
from hashlib import sha256
import heapq
import json
import os
from pathlib import Path, PurePosixPath
import re
import selectors
import shutil
import signal
import subprocess
import sys
import threading
import time
import traceback

def digest(p):return sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(p.read_text())
def need(ok,message):
    if not ok:raise ValueError(str(message))
def stamp():return datetime.now(timezone.utc).isoformat()
def imports(body):
    return [word for row in re.findall(r'^import\s+([^\n]+)',body.decode(),re.M) for word in row.split()]
def inside(repo,relative):
    p=PurePosixPath(relative)
    need(not p.is_absolute() and '..' not in p.parts and str(p)==relative,('relative path',relative))
    path=repo/relative
    need(path.resolve(strict=True)==path and path.is_file(),('regular input',relative))
    return path
def closure(modules,roots,standard=('Lean','Init')):
    seen=set();active=set();order=[]
    def visit(k):
        if k in standard or k in seen:return
        need(k in modules and k not in active,('missing/cyclic module',k));active.add(k)
        for d in modules[k]['imports']:visit(d)
        active.remove(k);seen.add(k);order.append(k)
    for root in roots:visit(root)
    return order
def source_gate(repo,m):
    policy=standard_policy(m)
    standard=('Lean','Init') if policy is None else policy['explicit_imports']
    selected=m['modules']
    need(len(set(e['path'] for e in selected.values()))==len(selected),'one source per module')
    for k,e in selected.items():
        need(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*',k),('module name',k))
        p=inside(repo,e['path'])
        need(digest(p)==e['sha256'],('source identity',k,e['path']))
        need(imports(p.read_bytes())==e['imports'],('source imports',k))
        need(all(d in selected or d in standard for d in e['imports']),('source closure',k))
        if policy is not None:qualified_header(p.read_bytes())
    for relative,h in m['files'].items():need(digest(inside(repo,relative))==h,('input identity',relative))
    if policy is not None:
        used={d for row in selected.values() for d in row['imports'] if d in m['stdlib']}
        need(type(m['negative']) is dict,'negative source map')
        for relative,spec in m['negative'].items():
            body=inside(repo,relative).read_bytes()
            need(sha256(body).hexdigest()==spec['source'],('negative source identity',relative))
            lexical=qualified_header(body)
            need(all(d in selected or d in standard for d in lexical),('negative source closure',relative))
            used.update(d for d in lexical if d in m['stdlib'])
        need(used-set(('Init','Lean'))==set(standard)-set(('Init','Lean')),'unused or unapproved named standard reference')
        observer_names=['LeanLoaded'+root.replace('.','_') for root in m['inventory_roots']]
        occupied={k.casefold() for k in (*selected,*m['stdlib'])}
        need(len({k.casefold() for k in observer_names})==len(observer_names) and not any(k.casefold() in occupied for k in observer_names),'generated observer module collision')
    order=closure(selected,m['roots'],standard)
    need(set(order)==set(selected),('unreachable supplied source',sorted(set(selected)-set(order))))
    return order


def canonical_hash(value):
    return sha256(json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()).hexdigest()

def standard_policy(m):
    """Optional exact installed-object references; inputs does not open an SDK."""
    if 'standard_import_policy' not in m:return None
    p=m['standard_import_policy'];table=m['stdlib'];project=m['modules']
    need(type(p) is dict and set(p)=={'schema','stdlib_table_sha256','explicit_imports','implicit_init_slots','header_grammar'},'standard policy shape')
    need(p['schema']=='comm-verify.lean-replay.standard-object-references.v1' and
         p['header_grammar']=='ordinary-import-lines.v1' and
         type(p['implicit_init_slots']) is int and p['implicit_init_slots']==2,'qualified standard policy')
    need(type(table) is dict and table and canonical_hash(table)==p['stdlib_table_sha256'],'complete standard table binding')
    safe=lambda k:type(k) is str and re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*',k)
    for name,row in table.items():
        need(safe(name) and name.split('.')[0] in ('Init','Lean','Std'),'standard namespace domain')
        need(type(row) is dict and set(row)=={'object','imports'} and type(row['object']) is str and
             re.fullmatch(r'[0-9a-f]{64}',row['object']) and type(row['imports']) is list and
             all(safe(k) and k in table for k in row['imports']),('standard table row',name))
    need(not set(project)&set(table),'project/standard name collision')
    all_names=list(project)+list(table)
    need(len({k.casefold() for k in all_names})==len(all_names),'case alias in declared module names')
    names=p['explicit_imports']
    need(type(names) is list and all(type(k) is str and k in table for k in names) and
         len(names)==len(set(names)) and {'Init','Lean'}<=set(names),'explicit exact standard references')
    used={k for row in project.values() for k in row['imports'] if k in table}
    need(used-set(('Init','Lean'))<=set(names)-set(('Init','Lean')),'unapproved named standard reference')
    for key in ('roots','inventory_roots'):
        need(type(m[key]) is list and m[key] and len(m[key])==len(set(m[key])) and
             all(k in project for k in m[key]),('project roots only',key))
    standard_closure(table,list(table))
    return p

def qualified_header(body):
    """Qualify this limited ordinary header, retaining exact lexical slots."""
    text=body.decode('utf-8');position=0;found=[]
    def skipped(index):
        while index<len(text):
            if text[index].isspace():index+=1;continue
            if text.startswith('--',index):
                line=text.find('\n',index);index=len(text) if line<0 else line+1;continue
            if text.startswith('/-',index):
                depth=1;index+=2
                while depth and index<len(text):
                    if text.startswith('/-',index):depth+=1;index+=2
                    elif text.startswith('-/',index):depth-=1;index+=2
                    else:index+=1
                need(depth==0,'unterminated import-header comment');continue
            break
        return index
    while True:
        position=skipped(position)
        tail=text[position:]
        # The comment skipper also separates modifiers; whitespace alone is insufficient.
        modifier_end=position
        while True:
            modifier=re.match(r'(?:public|private|meta)\b',text[modifier_end:])
            if modifier is None:break
            modifier_end=skipped(modifier_end+modifier.end())
        need(not re.match(r'(?:prelude|module)\b',tail) and
             not (modifier_end!=position and re.match(r'import\b',text[modifier_end:])),
             'unsupported explicit-lane import header')
        if not re.match(r'import\b',tail):break
        need(position==0 or text[position-1]=='\n','column-zero import line required')
        end=text.find('\n',position);end=len(text) if end<0 else end
        line=text[position:end]
        need(re.fullmatch(r'import[ \t]+[A-Za-z_][A-Za-z0-9_.]*(?:[ \t]+[A-Za-z_][A-Za-z0-9_.]*)*[ \t]*',line),
             'unsupported import-line syntax')
        names=line.split()[1:]
        need(all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*',k) for k in names),
             'qualified import module names')
        found.extend(names);position=end
    need(found==imports(body),'header/byte-derived import list mismatch')
    return found

def manifest_from_bytes(raw):
    parsed=json.loads(raw)
    if 'standard_import_policy' not in parsed and 'native_execution' not in parsed:return parsed
    def unique(pairs):
        out={}
        for name,value in pairs:
            need(name not in out,('duplicate manifest key',name));out[name]=value
        return out
    def constant(value):raise ValueError('nonfinite manifest constant: '+value)
    return json.loads(raw,object_pairs_hook=unique,parse_constant=constant)


def execution_config(manifest):
    config=manifest.get('native_execution')
    if 'native_execution' not in manifest:return None
    need(type(config) is dict and set(config)=={'schema','max_workers'}
         and config['schema']=='comm-verify.lean-replay.execution.v1'
         and type(config['max_workers']) is int and 1<=config['max_workers']<=4,
         'native execution config requires an integer worker request from 1 to 4')
    affinity=None
    if sys.platform=='linux' and hasattr(os,'sched_getaffinity'):
        try:affinity=sorted(os.sched_getaffinity(0))
        except OSError:pass
    return dict(requested=config['max_workers'],
                effective=min(config['max_workers'],max(1,len(affinity or ()))),
                affinity=affinity)


def group_absent(pgid):
    try:os.killpg(pgid,0)
    except ProcessLookupError:return True
    except PermissionError:return False
    return False


class NativeCommands:
    """One owner per child. Cancel peers cooperatively and keep raw paired streams."""
    def __init__(self,deadline):
        self.deadline=deadline
        self.interrupted=None
        self.failure=None
        self.lock=threading.Lock()
        self.launch_lock=threading.Lock()
        self.active={}
        self.unclosed=[]
        self.cleanup_observations=[]
        self.anchored_wait=all(hasattr(os,k) for k in ('waitid','P_PID','WEXITED','WNOHANG','WNOWAIT','CLD_EXITED'))

    def interrupt(self,signum,_frame):
        # No locks and no exceptions in the signal handler. In-flight Popen
        # returns its handle to the owning worker before it observes the stop.
        if self.interrupted is None:self.interrupted=signum

    def fail(self,error):
        with self.lock:
            if self.failure is None:self.failure=error

    def check(self):
        if self.interrupted is not None:raise SystemExit(130)
        if self.failure is not None:raise RuntimeError('native replay already stopped')

    def status(self,child):
        if self.anchored_wait:
            event=os.waitid(os.P_PID,child.pid,os.WEXITED|os.WNOHANG|os.WNOWAIT)
            if event is None:return None
            return event.si_status if event.si_code==os.CLD_EXITED else -event.si_status
        return child.poll()

    @staticmethod
    def signal_group(child,signum):
        try:os.killpg(child.pid,signum)
        except ProcessLookupError:pass

    def drain(self,child,observations=None):
        if observations is None:observations=[]

        def note(operation,error):
            observations.append(dict(operation=operation,error_type=type(error).__name__,
                                     errno=getattr(error,'errno',None),error=str(error)))

        def send(signum):
            try:os.killpg(child.pid,signum)
            except OSError as error:note(signum.name,error)

        try:
            if child.returncode is None:
                # Both signals precede reaping, even if the leader has exited.
                send(signal.SIGTERM)
                deadline=min(self.deadline+5,time.monotonic()+(5 if self.anchored_wait else .1))
                if self.anchored_wait:
                    try:
                        while time.monotonic()<deadline and self.status(child) is None:time.sleep(.02)
                    except OSError as error:note('unreaped exit probe',error)
                elif time.monotonic()<deadline:
                    time.sleep(max(0,deadline-time.monotonic()))
                send(signal.SIGKILL)
        finally:
            if child.returncode is None:
                try:child.wait(timeout=5)
                except (OSError,subprocess.TimeoutExpired) as error:note('bounded reap',error)
        absent=False
        try:os.killpg(child.pid,0)
        except ProcessLookupError:absent=True
        except OSError as error:note('post-wait group probe',error)
        need(child.returncode is not None and absent,
             ('owned native process group not absent or leader not reaped',child.pid))
        return observations

    @staticmethod
    def collect(reader,seconds):
        for key,_ in reader.select(seconds):
            try:chunk=os.read(key.fd,65536)
            except BlockingIOError:continue
            if chunk:key.data.write(chunk)
            else:reader.unregister(key.fileobj)

    def execute(self,label,argv,expected,stdout_only,*,cwd,env,logs,ledger,started,observe):
        self.check()
        need(time.monotonic()<self.deadline,'foreground budget')
        argv=list(map(str,argv));tick=time.monotonic();at=stamp()
        so=logs/(label+'.stdout');se=logs/(label+'.stderr')
        child=None;code=None;failure=None;unclosed=None;observations=[]
        with so.open('xb') as out_stream,se.open('xb') as err_stream,selectors.DefaultSelector() as reader:
            try:
                with self.launch_lock:
                    self.check()
                    need(time.monotonic()<self.deadline,'foreground budget')
                    child=subprocess.Popen(argv,cwd=cwd,env=env,stdout=subprocess.PIPE,
                                           stderr=subprocess.PIPE,start_new_session=True)
                    with self.lock:
                        self.active[child.pid]=label
                        if started is not None:started.append(label)
                for pipe,sink in ((child.stdout,out_stream),(child.stderr,err_stream)):
                    os.set_blocking(pipe.fileno(),False)
                    reader.register(pipe,selectors.EVENT_READ,sink)
                while True:
                    self.check()
                    remaining=self.deadline-time.monotonic()
                    if remaining<=0:
                        code=124
                        raise ValueError((label,code,'foreground budget'))
                    if self.anchored_wait or not reader.get_map():
                        code=self.status(child)
                        if code is not None:
                            need(code==expected,('native command exit',label,code))
                            if not reader.get_map():break
                    if reader.get_map():self.collect(reader,min(.02,remaining))
                    else:time.sleep(min(.01,remaining))
                self.check()
                if self.anchored_wait:
                    # The leader has exited and both pipes reached EOF. Its
                    # unreaped PID still anchors any remaining group members.
                    self.signal_group(child,signal.SIGKILL)
                child.wait()
                need(group_absent(child.pid),('owned native process group not absent',label,child.pid))
            except BaseException as error:
                failure=error;self.fail(error)
                if child is not None:
                    try:self.drain(child,observations)
                    except BaseException as close_error:
                        unclosed=dict(label=label,pid=child.pid,error=str(close_error))
                    try:
                        tail=min(self.deadline+10,time.monotonic()+1)
                        while reader.get_map() and time.monotonic()<tail:self.collect(reader,.02)
                        need(not reader.get_map(),('owned native output pipe not at EOF',label))
                    except BaseException as pipe_error:
                        if unclosed is None:unclosed=dict(label=label,pid=child.pid,error=str(pipe_error))
                    if unclosed is not None:
                        with self.lock:self.unclosed.append(unclosed)
                    if observations:
                        with self.lock:
                            self.cleanup_observations.append(dict(label=label,pid=child.pid,errors=observations))
            finally:
                if child is not None:
                    child.stdout.close();child.stderr.close()
                    if unclosed is None:
                        with self.lock:self.active.pop(child.pid)
        if child is not None:
            row=dict(label=label,argv=argv,at=at,exit=code if code is not None else child.returncode,
                     seconds=round(time.monotonic()-tick,4),stdout=digest(so),stderr=digest(se))
            if code!=child.returncode:row['actual_exit']=child.returncode
            if unclosed:row['group_cleanup']=unclosed
            if observations:row['group_cleanup_observations']=observations
            if observe:
                row.update(pid=child.pid,pgid=child.pid,group_absent=group_absent(child.pid))
            with self.lock:
                with ledger.open('a') as stream:stream.write(json.dumps(row,sort_keys=True)+'\n')
        if failure is not None:
            if isinstance(failure,ValueError) and code is not None and code!=expected:
                failure.args=((label,code,so.read_text(errors='replace')[-1800:],
                               se.read_text(errors='replace')[-1000:]),)
            raise failure
        text=so.read_text();err=se.read_text()
        if stdout_only:need(not err,('unexpected dependency stderr',label))
        return text if stdout_only else text+err


def replay_dag(order,modules,workers,replay,parent_context,complete,commands):
    if workers==1:
        for name in order:
            commands.check()
            complete(name,replay(name,parent_context(name)))
        return
    priority={name:i for i,name in enumerate(order)}
    blockers={name:0 for name in order}
    dependents={name:[] for name in order}
    for name in order:
        for parent in modules[name]['imports']:
            if parent in modules:
                blockers[name]+=1
                dependents[parent].append(name)
    ready=[(priority[name],name) for name in order if blockers[name]==0]
    heapq.heapify(ready)
    active={}
    with ThreadPoolExecutor(max_workers=workers) as executor:
        try:
            while ready or active:
                commands.check()
                while ready and len(active)<workers:
                    commands.check()
                    _,name=heapq.heappop(ready)
                    active[executor.submit(replay,name,parent_context(name))]=name
                finished,_=wait(active,timeout=.05,return_when=FIRST_COMPLETED)
                for future in sorted(finished,key=lambda f:priority[active[f]]):
                    name=active.pop(future)
                    complete(name,future.result())
                    for dependent in dependents[name]:
                        blockers[dependent]-=1
                        if blockers[dependent]==0:
                            heapq.heappush(ready,(priority[dependent],dependent))
            commands.check()
        except BaseException as error:
            commands.fail(error)
            for future in active:future.cancel()
            raise commands.failure


def standard_closure(table,roots):
    seen=set();active=set()
    def visit(k):
        if k in seen:return
        need(k in table and k not in active,('missing/cyclic standard module',k));active.add(k)
        for parent in table[k]['imports']:visit(parent)
        active.remove(k);seen.add(k)
    for root in roots:visit(root)
    return seen

def installed_standard(stdlib,m):
    """Exact primary Init/Lean/Std domain, not the whole host installation."""
    need(stdlib.resolve(strict=True)==stdlib and stdlib.is_dir(),'canonical SDK object root')
    actual={}
    for namespace in ('Init','Lean','Std'):
        files=[stdlib/(namespace+'.olean'),*sorted((stdlib/namespace).rglob('*.olean'))]
        for path in files:
            if not path.exists():continue
            need(path.resolve(strict=True)==path and path.is_file(),'canonical primary object')
            name='.'.join(path.relative_to(stdlib).with_suffix('').parts)
            need(name not in actual,'duplicate SDK primary object');actual[name]=digest(path)
    need(actual=={k:v['object'] for k,v in m['stdlib'].items()},'exact installed primary SDK domain')
    return dict(domain=['Init','Lean','Std'],objects=len(actual),object_vector_sha256=canonical_hash(actual))

def direct_names(explicit,policy):return ['Init']*policy['implicit_init_slots']+list(explicit)

def object_path(k,objects,stdlib,m,policy):
    if k in m['modules']:return objects/(k.replace('.','/')+'.olean')
    need(k in policy['explicit_imports'] and k in m['stdlib'],('unapproved standard edge',k))
    return stdlib/(k.replace('.','/')+'.olean')

def bind_direct_output(text,explicit,objects,stdlib,m,policy):
    names=direct_names(explicit,policy)
    paths=[object_path(k,objects,stdlib,m,policy) for k in names]
    need(text.splitlines()==list(map(str,paths)),'complete ordered actual dependency vector')
    rows=[]
    for name,path in zip(names,paths):
        need(path.resolve(strict=True)==path and path.is_file(),('canonical actual direct object',name))
        want=m['modules'][name]['expected_object'] if name in m['modules'] else m['stdlib'][name]['object']
        need(digest(path)==want,('actual direct object bytes',name))
        rows.append(dict(module=name,path=str(path),object=want,owner='project' if name in m['modules'] else 'standard'))
    return rows

def sdk_contexts(table):
    out={}
    def visit(k):
        if k not in out:
            out[k]=canonical_hash(dict(module=k,object=table[k]['object'],parents=[visit(p) for p in table[k]['imports']]))
        return out[k]
    for k in table:visit(k)
    return out

INVENTORY='''
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let sysroot ← liftIO findSysroot
  let mut rows : Array Json := #[]
  let mut custom : Array String := #[]
  for i in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]!
    let path ← liftIO <| Lean.findOLean name
    let data := env.header.moduleData[i]!
    rows := rows.push <| Json.mkObj
      [("module",toJson name.toString),("path",toJson path.toString),
       ("imports",toJson (data.imports.map (fun a => a.module.toString)))]
    if !(path.toString.startsWith sysroot.toString) then
      for c in data.constants do
        if let .axiomInfo _ := c then
          if c.name != ``propext && c.name != ``Classical.choice && c.name != ``Quot.sound then
            custom := custom.push c.name.toString
  unless custom.isEmpty do throwError "unapproved project axioms: {custom}"
  logInfo m!"LEAN_MODULES {Json.compress (.arr rows)}"
  logInfo m!"LEAN_PROJECT_AXIOMS {Json.compress (toJson custom)}"
'''

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['repo','manifest','output']:p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--stage',choices=['inputs','build'],default='inputs')
    p.add_argument('--lean',type=Path)
    p.add_argument('--reuse',type=Path)
    p.add_argument('--recompile',nargs='*',default=[])
    p.add_argument('--fresh',nargs='*',default=[])
    p.add_argument('--seconds',type=int,default=5400)
    a=p.parse_args()
    need(sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode,'use python3 -ISB')
    repo=a.repo.resolve(strict=True);mf=a.manifest.resolve(strict=True)
    need(mf.is_relative_to(repo) and mf.is_file(),'regular manifest inside selected repository')
    manifest_bytes=mf.read_bytes();parsed_manifest=manifest_from_bytes(manifest_bytes)
    scratch=Path(os.environ['COMM_VERIFY_SCRATCH']).resolve(strict=True)
    out=a.output.absolute();need(not out.exists() and out.is_relative_to(scratch) and out!=scratch,'new admitted output')
    if 'standard_import_policy' in parsed_manifest or 'native_execution' in parsed_manifest:
        need(out.parent.resolve(strict=True)==out.parent and out.resolve(strict=False)==out,'canonical new explicit-lane output')
    out.mkdir(parents=True)
    rec=dict(schema='comm-verify.lean-replay.v1',at=stamp(),driver=digest(Path(__file__)),
        manifest=sha256(manifest_bytes).hexdigest(),stage=a.stage,modules={},compiled=[],reused=[],kernel=[],fresh=[],
        negative=[],loaded={},project_axioms={},gpu_nic='NOT_RUN',ok=False)
    began=time.monotonic();limit=min(a.seconds,int(os.environ.get('ND_MAX_SECONDS','5400'))-10)
    commands=NativeCommands(began+limit)
    signal.signal(signal.SIGTERM,commands.interrupt);signal.signal(signal.SIGINT,commands.interrupt)
    order=[]
    policy=None
    try:
        m=parsed_manifest;execution=execution_config(m);order=source_gate(repo,m);policy=standard_policy(m)
        workers=execution['effective'] if execution is not None else 1
        if execution is not None:
            need(workers==1 or commands.anchored_wait,'parallel native execution needs a non-reaping wait')
            rec['native_execution']=execution
            if a.stage=='build':
                need(all(isinstance(row.get('expected_object'),str) and re.fullmatch('[0-9a-f]{64}',row['expected_object'])
                         for row in m['modules'].values()),'all native project object pins required')
        if execution is not None or policy is not None:rec['native_commands_started']=[]
        if policy is not None:
            rec['standard_reference_binding']=dict(status='STANDARD_OBJECT_REFERENCES_DECLARED_NOT_EXECUTED',policy=policy,sdk_source_bytes='NOT_RUN',native='NOT_RUN')
            rec['direct_dependencies']={};rec['module_contexts']={}
            rec['module_context_scope']='CURRENT_EXECUTION_ONLY;NO_OBJECT_REUSE_AUTHORITY'
        rec['source_gate']=dict(modules=len(order),files=len(m['files']),status='BOUND_CURRENT_INPUTS')
        commands.check()
        if a.stage=='inputs':
            if policy is not None or execution is not None:
                need(mf.read_bytes()==manifest_bytes and digest(Path(__file__))==rec['driver'],'final input manifest/driver snapshot')
            rec['ok']=True;print(json.dumps(rec,sort_keys=True));return 0
        need(a.lean is not None and os.environ.get('CUDA_VISIBLE_DEVICES')=='','explicit Lean and CPU-only environment')
        lean=a.lean.resolve(strict=True);checker=lean.with_name('leanchecker')
        tools={f.name:digest(f) for f in (lean,checker)};need(tools==m['tools'],'pinned compiler/checker bytes')
        sysroot=lean.parent.parent;stdlib=sysroot/'lib/lean';rec['tools']=tools
        if policy is not None:
            need(a.reuse is None,'explicit SDK lane does not authorize object reuse')
            rec['standard_before']=installed_standard(stdlib,m);std_context=sdk_contexts(m['stdlib'])
        for k,e in m['stdlib'].items():need(digest(stdlib/(k.replace('.','/')+'.olean'))==e['object'],('stdlib object',k))
        src=out/'src';objects=out/'objects';logs=out/'logs'
        for d in (src,objects,logs):d.mkdir()
        env=dict(os.environ,PATH=str(lean.parent)+':/usr/bin:/bin',LEAN_PATH=str(objects),
            LEAN_SYSROOT=str(sysroot),XDG_CACHE_HOME=str(out/'cache'),LC_ALL='C',CUDA_VISIBLE_DEVICES='')
        for k in ['LEAN_NUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS',
                  'NUMEXPR_NUM_THREADS','VECLIB_MAXIMUM_THREADS','BLIS_NUM_THREADS','RAYON_NUM_THREADS']:env[k]='1'
        def run(label,argv,expected=0,stdout_only=False):
            return commands.execute(label,argv,expected,stdout_only,cwd=objects,env=env,
                                    logs=logs,ledger=out/'commands.jsonl',started=rec.get('native_commands_started'),
                                    observe=execution is not None)
        rec['version']=run('version',[lean,'-j1','--version']).strip();need(m['lean_commit'] in rec['version'],'Lean revision')
        prior=load(a.reuse/'receipt.json') if a.reuse else None
        if prior:need(prior['ok'] and prior['manifest']==rec['manifest'] and prior['tools']==tools,'reuse context identity')
        recompile=set(a.recompile)
        need(recompile<=set(order),'recompile roots supplied')

        def parent_context(k):
            if policy is None:return None
            return [dict(module=d,context=std_context[d] if d in m['stdlib'] else rec['module_contexts'][d])
                    for d in direct_names(m['modules'][k]['imports'],policy)]

        def replay_module(k,parents):
            try:return replay_body(k,parents)
            except BaseException as error:
                commands.fail(error)
                raise

        def replay_body(k,parents):
            commands.check()
            e=m['modules'][k];rel=k.replace('.','/');f=src/(rel+'.lean');obj=objects/(rel+'.olean')
            f.parent.mkdir(parents=True,exist_ok=True);obj.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(repo/e['path'],f)
            reused=prior is not None and k not in recompile
            if reused:
                old=prior['modules'][k];oldobj=a.reuse/'objects'/(rel+'.olean')
                need(old['source']==e['sha256'] and old['imports']==e['imports'] and digest(oldobj)==old['object'],('reuse source/object/import',k))
                shutil.copyfile(oldobj,obj)
            deps_text=run('deps-'+k,[lean,'-j1','--deps',f],stdout_only=policy is not None)
            direct=None
            if policy is not None:
                direct=bind_direct_output(deps_text,e['imports'],objects,stdlib,m,policy)
            deps=[Path(s).resolve(strict=True) for s in deps_text.splitlines()]
            expected=[objects/(d.replace('.','/')+'.olean') for d in e['imports'] if d in m['modules']] if policy is not None else [objects/(d.replace('.','/')+'.olean') for d in e['imports'] if d not in ('Init','Lean')]
            need([q for q in deps if not q.is_relative_to(stdlib)]==expected,('actual direct project paths',k))
            need(all(q.is_relative_to(stdlib) or q.is_relative_to(objects) for q in deps),('foreign import',k))
            if not reused:
                text=run('compile-'+k,[lean,'-j1','-s65536','-DwarningAsError=true','--root='+str(src),'-o',obj,f])
                need(not any(s in text for s in ('sorryAx','warning:','error:')),('compiler diagnostics',k))
                replay=run('kernel-'+k,[checker,'-v',k]).splitlines()
                need('replaying '+k in replay and all(s.startswith('replaying ') and
                    (s[10:]==k or s[10:].startswith(k+'.')) and s[10:] in m['modules'] for s in replay),('kernel target and admitted nested modules',k,replay))
            actual=digest(obj)
            need(digest(f)==e['sha256'] and actual==e['expected_object'],('reviewed source/object identity',k))
            result=dict(source=e['sha256'],object=actual,imports=e['imports'])
            context=canonical_hash(dict(module=k,driver=rec['driver'],tools=tools,policy=policy,
                                        source=e['sha256'],object=actual,parents=parents)) if policy is not None else None
            return result,reused,direct,context

        def complete(k,completed):
            result,reused,direct,context=completed
            rec['modules'][k]=result
            if reused:rec['reused'].append(k)
            else:rec['compiled'].append(k);rec['kernel'].append(k)
            if policy is not None:
                rec['direct_dependencies'][k]=direct
                rec['module_contexts'][k]=context
            count=len(rec['modules'])
            if count%50==0:print(stamp(),count,'/',len(order),k,flush=True)

        replay_dag(order,m['modules'],workers,replay_module,parent_context,complete,commands)
        need(len(rec['modules'])==len(order),'complete native module barrier')
        for root in a.fresh:
            need(root in m['modules'],'fresh root supplied')
            text=run('fresh-'+root,[checker,'-v','--fresh',root])
            need(text.strip()=='replaying '+root+' with --fresh',('fresh completion',root));rec['fresh'].append(root)
        for root in m['inventory_roots']:
            name='LeanLoaded'+root.replace('.','_');f=src/(name+'.lean')
            f.write_text('import '+root+'\nimport Lean\n'+INVENTORY)
            if policy is not None:
                qualified_header(f.read_bytes())
                bind_direct_output(run('deps-loaded-'+root,[lean,'-j1','--deps',f],stdout_only=True),[root,'Lean'],objects,stdlib,m,policy)
            text=run('loaded-'+root,[lean,'-j1','-s65536','-DwarningAsError=true','--root='+str(src),'-o',objects/(name+'.olean'),f])
            payload=[json.loads(s.split('LEAN_MODULES ',1)[1]) for s in text.splitlines() if 'LEAN_MODULES ' in s]
            axioms=[json.loads(s.split('LEAN_PROJECT_AXIOMS ',1)[1]) for s in text.splitlines() if 'LEAN_PROJECT_AXIOMS ' in s]
            need(len(payload)==1 and axioms==[[]],('actual inventory and project axioms',root))
            expected=set(closure(m['modules'],[root],('Lean','Init') if policy is None else policy['explicit_imports']));project={};standard={}
            if policy is not None:
                expected_std=standard_closure(m['stdlib'],['Init','Lean']+[d for n in expected for d in m['modules'][n]['imports'] if d in m['stdlib']])
                need(len({row['module'] for row in payload[0]})==len(payload[0]),'unique loaded module names')
            for row in payload[0]:
                k=row['module'];q=Path(row['path']).resolve(strict=True)
                if policy is not None:need(str(q)==row['path'],'canonical raw actual loaded path')
                if q.is_relative_to(objects):
                    need(k in expected and q==objects/(k.replace('.','/')+'.olean'),'actual project path')
                    need(digest(q)==rec['modules'][k]['object'],('actual loaded object',k))
                    clean=lambda ds:list(dict.fromkeys(d for d in ds if d!='Init'))
                    need((row['imports']==direct_names(m['modules'][k]['imports'],policy)) if policy is not None else (clean(row['imports'])==clean(m['modules'][k]['imports'])),('actual loaded imports',k))
                    project[k]=dict(object=digest(q),imports=row['imports'])
                else:
                    need(q==stdlib/(k.replace('.','/')+'.olean') and k in m['stdlib'],'actual stdlib path')
                    need(digest(q)==m['stdlib'][k]['object'] and row['imports']==m['stdlib'][k]['imports'],('loaded stdlib identity',k))
                    standard[k]=dict(object=digest(q),imports=row['imports'])
            need(set(project)==expected,('actual closure',root))
            if policy is not None:need(set(standard)==expected_std,('complete actual standard closure',root))
            rec['loaded'][root]=dict(project=project,stdlib=standard);rec['project_axioms'][root]=[]
        for relative,spec in m['negative'].items():
            f=inside(repo,relative);need(digest(f)==spec['source'],'negative source identity')
            if policy is not None:
                qualified_header(f.read_bytes())
                bind_direct_output(run('deps-negative-'+f.stem,[lean,'-j1','--deps',f],stdout_only=True),imports(f.read_bytes()),objects,stdlib,m,policy)
            text=run('negative-'+f.stem,[lean,'-j1','-s65536','-DwarningAsError=true','--root='+str(f.parent),f],1)
            need(text.count('error:')==1 and all(token.lower() in text.lower() for token in spec['diagnostic']),('specific rejection',f.stem,text))
            need(not any(s in text.lower() for s in ('unknown identifier','unknown module','warning:','unapproved axioms')),('false negative',f.stem))
            rec['negative'].append(dict(name=f.stem,exit=1,source=digest(f)))
        need(source_gate(repo,m)==order,'input drift during replay')
        if policy is not None or execution is not None:
            need(mf.read_bytes()==manifest_bytes and digest(Path(__file__))==rec['driver'],'final manifest/driver byte snapshot')
        if policy is not None:
            rec['standard_after']=installed_standard(stdlib,m)
            need(rec['standard_after']==rec['standard_before'] and {f.name:digest(f) for f in (lean,checker)}==tools,'final tool and SDK domain guard')
            rec['standard_reference_binding']['native']='ACTUAL_INSTALLED_OBJECTS_AND_ORDERED_CONTEXTS_CHECKED'
        commands.check()
        need(not commands.active,'unclosed native commands')
        rec['ok']=True
        print(json.dumps(dict(ok=True,modules=len(order),compiled=len(rec['compiled']),reused=len(rec['reused']),fresh=rec['fresh'],negative=len(rec['negative']))))
        return 0
    except FileNotFoundError as exc:
        rec['error']=str(exc)
        if rec.get('native_commands_started'):
            rec['failure_stage']='STARTED_NATIVE_MISSING_FILE';print('FAIL started native missing file:',exc,file=sys.stderr);return 1
        print('NOT_RUN missing explicit evidence:',exc,file=sys.stderr);return 2
    except BaseException:
        rec['error']=traceback.format_exc();raise
    finally:
        for key in ('compiled','kernel','reused'):
            complete_modules=set(rec[key])
            rec[key]=[name for name in order if name in complete_modules]
        if commands.unclosed:
            rec['native_group_cleanup_refused']=commands.unclosed
        if commands.cleanup_observations:
            rec['native_group_cleanup_observations']=commands.cleanup_observations
        rec.update(end=stamp(),seconds=round(time.monotonic()-began,4))
        (out/'receipt.json').write_text(json.dumps(rec,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':sys.exit(main())
