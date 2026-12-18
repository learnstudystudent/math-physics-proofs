"""Run every proof certificate and cross-check in an isolated Python process.

Run python -B verify_all.py. No arguments are needed. No network calls,
package installation or file edits are performed. Every failing process
or missing success message raises an exception.
"""
import sys, subprocess, os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
base=Path(__file__).resolve().parent
jobs=[
('finite.py', 'Rows: 172704 [top negative, witness negative, all positive, other negative]: [930, 141226, 30457, 91]'),
('infinite.py','PASS. All polynomial signs and error bounds verified.'),
('sharp.py','PASS. Uniform two-candidate bracket.'),
('threshold.py --self-test','PASS'),
('threshold.py 12 13 45 100 1000 10000 100000','c=100000 T=293236251010'),
('lattice.py','PASS. Rational enclosures and sign tests.'),
('last_failure.py','PASS  Last-row check.'),
('lag_check.py','PASS  Phase exclusion and lag constants.'),
('cross_check.py --extended','PASS  All cross-checks completed.')]
def run(job):
    cmd,require=job
    result=subprocess.run([sys.executable,'-B']+cmd.split(),cwd=base,
       capture_output=True,text=True,encoding='utf-8',
       env={**os.environ,'PYTHONUTF8':'1','PYTHONIOENCODING':'utf-8'})
    if result.returncode or require not in result.stdout:
        raise RuntimeError((cmd,result.returncode,result.stdout,result.stderr))
    return '$ python -B '+cmd+'\n'+result.stdout.strip()+'\n'
def main():
    with ThreadPoolExecutor(max_workers=3) as pool:
        for report in pool.map(run,jobs): print(report,flush=True)
    print('PASS  All nine replay stages completed.')
if __name__=='__main__': main()
