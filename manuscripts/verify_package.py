"""Reproduce archived checks offline. Run python -B verify_package.py --help.

The manifest detects missing or damaged files. It cannot authenticate the
original publisher. Code here never downloads or installs dependencies.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import csv, os, subprocess, sys

ROOT=Path(__file__).resolve().parent
M=ROOT/'inward_persistence'
P=ROOT/'unbounded_switches'

def check(ok,msg):
    if not ok: raise RuntimeError(str(msg))

def report(s): print(s,flush=True)

def integrity():
    files=set()
    for line in (ROOT/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        digest,rel=line.split('  ',1)
        dest=(ROOT/rel).resolve()
        check(dest.is_relative_to(ROOT) and dest not in files and dest.is_file(),('path',rel))
        check(sha256(dest.read_bytes()).hexdigest()==digest,('SHA256 mismatch',rel))
        files.add(dest)
    for sub,name in [(ROOT,'README.md'),(ROOT,'verify_package.py'),(M,'inward-threshold.pdf'),
                     (ROOT/'guide','Milestones_zh.pdf'),(M,'last-2000.csv'),(P,'ABAC.json'),
                     (P,'optimal-covers.pdf'),(M,'audit_sample.py'),(P,'verify_covers.py')]:
        check((sub/name).resolve() in files,('missing manifest entry',name))
    report(f'PASS  SHA-256 for {len(files)} archived files.')

def stats():
    csvfile=M/'last-2000.csv'
    with csvfile.open(encoding='utf-8',newline='') as f: rows=list(csv.reader(f))[1:]
    b=set()
    for i,(n,t,idx,approx) in enumerate(rows,1):
        r=list(map(int,idx.split()))
        check(int(n)==i and int(t)>0 and len(r) in (1,2) and max(r)-min(r)==len(r)-1,('CSV',n))
        if len(r)==2:b.add(i)
    counts={h:sum(j+h in b for j in b) for h in (1,2,6)}
    check(len(rows)==2000 and len(b)==339 and counts=={1:13,2:0,6:0},counts)
    check(min(j for j in b if j+1 in b)==232,'first adjacent')
    report(f'PASS  CSV counts. Rows = {len(rows)}, double negatives = {len(b)}, pairs = {counts}.')

def replay(base,args,expected,reference=None):
    report('RUN   '+base.name+' / '+' '.join(str(z) for z in args[:3]))
    job=subprocess.run([sys.executable,'-B',*args],cwd=base,
       env={**os.environ,'PYTHONUTF8':'1','PYTHONIOENCODING':'utf-8','PYTHONDONTWRITEBYTECODE':'1'},
       capture_output=True,encoding='utf-8')
    if job.returncode: raise RuntimeError((args,job.stdout[-1500:],job.stderr[-2500:]))
    check(all(m in job.stdout for m in expected),('unexpected output',args,job.stdout[-500:]))
    if reference:
        check(job.stdout.strip()==(base/reference).read_text(encoding='utf-8').strip(),
              ('archived output differs',args,reference))
    report('PASS  '+str(args[0])+' / '+job.stdout.strip().splitlines()[-1][:132])
    return job.stdout.strip()

def regenerate():
    with TemporaryDirectory(prefix='threshold_check_') as d:
        path=Path(d)/'rebuilt.csv'
        replay(M,['last_failure.py','--limit','2000','--csv',str(path)],
               ['through 2000 : one = 1661 two = 339','PASS  Last-row check.'])
        old=(M/'last-2000.csv').read_bytes()
        new=path.read_bytes()
        check(old==new,'regenerated sample differs')
        report('PASS  Byte-identical 2000-row regeneration, SHA256 '+sha256(new).hexdigest())

def independent():
    replay(M,['audit_sample.py'],['All 2000 threshold and last-failure entries'], 'audit_sample.txt')

def advanced():
    out=replay(M,['verify_all.py'],['Rows: 172704','PASS  All nine replay stages completed.',
                'All cross-checks completed.','c=100000 T=293236251010'])
    check('$ python -B verify_all.py\n'+out==(M/'replay.txt').read_text(encoding='utf-8').strip(),
          'math replay output differs from the archived log')

def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--full',action='store_true',help='run the nine stages, raw integer audit and graph tests (SymPy, NetworkX)')
    cli.add_argument('--sample',action='store_true',help='rebuild the CSV and run a second implementation on all 2000 rows (standard library)')
    cli.add_argument('--serial',action='store_true',help='run the package-level tasks one at a time (verify_all still uses up to 3 workers)')
    cli.add_argument('--hash-only',action='store_true',help='verify file checksums only')
    args=cli.parse_args()
    check(sys.version_info>=(3,10),'Python >= 3.10 required')
    integrity()
    if args.hash_only:return
    stats()
    replay(M,['threshold.py','12','45','100','1000'],['c=12 T=4169','c=45 T=59181','(592, -1,','(593, 1,',
                  'c=100 T=292793','c=1000 T=29319240'])
    a=replay(P,['verify_covers.py'],['ring =','46232','comparisons: 24','All 16','PASS  All finite checks.'])
    tasks=[]
    if args.full:
        b=replay(P,['build_graph.py'],['vertices = 136','vertices = 340','vertices = 914'])
        check('$ python -B verify_covers.py\n'+a+'\n\n$ python -B build_graph.py\n'+b==
              (P/'replay.txt').read_text(encoding='utf-8').strip(),'physics output differs')
        tasks.extend([advanced,lambda: replay(M,['raw45.py'],['digits=142193','digits=142192'],'raw45.txt')])
    if args.sample: tasks.extend([regenerate,independent])
    if tasks:
        with ThreadPoolExecutor(max_workers=1 if args.serial else len(tasks)) as pool:
            list(pool.map(lambda f:f(),tasks))
    report('PASS  All requested checks completed. Analytic proofs require separate reading.')

if __name__=='__main__': main()
