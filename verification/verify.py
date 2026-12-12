#!/usr/bin/env python3
"""Clean build using pinned Lake package or the given Lean + Mathlib installation."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, tempfile, time
if not __debug__:
    raise SystemExit('Run without -O or PYTHONOPTIMIZE.')
base=Path(__file__).resolve().parent
lean=base.parent/'lean'
modules=(base/'modules.txt').read_text().split()+['Audit']
if sorted(m+'.lean' for m in modules) != sorted(f.name for f in lean.glob('*.lean')):
    raise SystemExit('Unexpected module list')
for m in modules:
    src=(lean/(m+'.lean')).read_text()
    if re.search(r'(?<!\w)(?:sorry|admit|axiom|native_decide|unsafe|partial)(?!\w)',src):
        raise SystemExit('Forbidden marker: '+m)
expected=set(re.findall(r"^#print axioms (\S+)$",(lean/'Audit.lean').read_text(),re.M))
required={'Median.Adaptive.ordered_request','Median.Adaptive.rank_best',
    'Median.Adaptive.fixed_vector_lower','Median.Adaptive.legal','Median.Adaptive.both_generic',
    'Median.Adaptive.market_promised','Median.Adaptive.tape_promised','Median.Continuous.same_run',
    'Median.Continuous.second_generic','Median.Adaptive.profiles_product','Median.Adaptive.iid_lower','Median.Adaptive.xos_query_lower',
    'Median.Adaptive.actual_transfer','Median.Adaptive.concrete_compiler',
    'Median.Adaptive.valuation_promise','Median.Adaptive.second_utility',
    'Median.Adaptive.truthful','Median.Continuous.median_grid',
    'Median.Continuous.actual_decoder','Median.Block.decoder_from_grid','Median.continuous_queries'}
if not required <= expected:
    raise SystemExit('Missing required declarations')
def lake(cmd):
    return subprocess.check_output(['lake','env',*cmd],cwd=lean,text=True).strip()
binary=os.environ.get('LEAN_BIN') or lake(['which','lean'])
lib=os.environ.get('MATHLIB_PATH') or lake(['printenv','LEAN_PATH'])
def revision_ok(path,expected):
    folder=Path(path)
    if not (folder/'.git').exists():
        raise SystemExit('Missing dependency checkout: '+folder.name)
    revision=subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD'],text=True).strip()
    if revision!=expected:
        raise SystemExit('Wrong dependency revision for '+folder.name)
def libraries(path):
    return [(lean/p).resolve() for p in path.split(os.pathsep) if p]
packages=json.loads((lean/'lake-manifest.json').read_text())['packages']
pins={p['name']:p['rev'] for p in packages}
if pins.get('mathlib')!='0df444a360eaa60ab8c11dca51a86af692955474':
    raise SystemExit('Wrong Mathlib manifest pin')
found=set()
for path in libraries(lib):
    if path.parts[-4:]!=('.lake','build','lib','lean'): continue
    pkg=path.parents[3]
    name=pkg.name
    if (pkg/'Mathlib.lean').is_file(): name='mathlib'
    if name in pins: revision_ok(pkg,pins[name]); found.add(name)
if 'mathlib' not in found:
    raise SystemExit('No pinned Mathlib checkout in the dependency path')
lib=os.pathsep.join(str((lean/path).resolve()) for path in lib.split(os.pathsep)
    if path and (lean/path).resolve() != (lean/'.lake/build/lib/lean').resolve())
start=time.monotonic()
record=[]
def run(cmd,env):
    proc=subprocess.run(cmd,cwd=lean,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    record.append(proc.stdout)
    if proc.returncode or any(w in proc.stdout for w in ('error:', 'warning:', 'sorryAx')):
        sys.stderr.write(proc.stdout)
        raise SystemExit(proc.returncode or 1)
    return proc.stdout
with tempfile.TemporaryDirectory(prefix='median-check-') as tmp:
    env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+lib)
    version=run([binary,'--version'],env)
    if not version.startswith('Lean (version 4.33.1,') or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
        raise SystemExit('Unexpected Lean version: '+version)
    for module in modules:
        line='CHECK '+module
        record.append(line+'\n')
        print(line,flush=True)
        printed=run([binary,'-o',str(Path(tmp)/(module+'.olean')),module+'.lean'],env)
elapsed=round(time.monotonic()-start,2)
allowed={'propext','Classical.choice','Quot.sound'}
audited={}
for name,ax in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",printed,re.M):
    audited[name]=set(ax.split(', ')) if ax else set()
for name in re.findall(r"^'([^']+)' does not depend on any axioms$",printed,re.M):
    audited[name]=set()
if set(audited)!=expected:
    raise SystemExit('Mismatched declarations: '+str(set(audited)^expected))
seen=set().union(*audited.values())
if not seen <= allowed:
    raise SystemExit('Nonstandard dependencies: '+str(seen-allowed))
log=''.join(record)
res=dict(status='PASS',scope='Conditional reduction only; PaperAFP is an explicit hypothesis.',
    lean=version.strip(),mathlib='v4.33.1',exit_code=0,build_seconds=elapsed,modules=len(modules),
    named_theorems=len(audited),axioms=sorted(seen),
    log_sha256=hashlib.sha256(log.encode()).hexdigest())
dest=Path(os.environ.get('VERIFY_OUT',str(base)))
dest.mkdir(exist_ok=True,parents=True)
(dest/'kernel.log').write_text(log)
(dest/'kernel.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res,sort_keys=True))

