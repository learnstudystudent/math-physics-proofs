"""Recheck all three projects from the root of the formal proof set.
The default is offline and only needs Python 3.10+. Optional modes require dependencies.
"""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
PROJECTS=("franel","rising","ising")


def run(folder,script,*args,via_lake=False):
    cwd=ROOT/folder
    cmd=[sys.executable,"-B","-u",script,*args]
    if via_lake:
        cmd=["lake","env",*cmd]
    print("\n==>",folder,script,*args,flush=True)
    env={**os.environ,"PYTHONUTF8":"1","PYTHONDONTWRITEBYTECODE":"1"}
    subprocess.run(cmd,cwd=cwd,env=env,check=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--symbolic",action="store_true",help="Also use SymPy and 200-row examples.")
    p.add_argument("--terms",action="store_true",help="Run all six executables on each archived export.")
    p.add_argument("--audit",action="store_true",help="Read declarations and validate hashes, without kernel replay.")
    p.add_argument("--rebuild",action="store_true",help="Rebuild all projects with LEAN_PATH, or an already prepared Lake tree.")
    opt=p.parse_args()
    if opt.terms and opt.audit:
        p.error("--terms includes --audit")
    run(".","verify_bundle.py")
    extra=["--rows","200","--symbolic"] if opt.symbolic else []
    run("franel","franel_check.py")
    run("franel","generate_franel.py","--check")
    run("franel","examples.py",*extra)
    run("rising","square_check.py")
    run("rising","generate_signs.py","--check")
    run("rising","cubic_check.py")
    run("rising","examples.py",*extra)
    run("rising","row_checks.py","--rows","50","--powers","20")
    run("ising","ising_check.py")
    run("ising","exact_examples.py")
    run(".","compare_rows.py")
    if opt.terms or opt.audit:
        for f in PROJECTS:
            run(f,"check_terms.py",*([] if opt.terms else ["--audit-only"]))
    if opt.rebuild:
        use_lake=not bool(os.environ.get("LEAN_PATH","").strip())
        if use_lake and not shutil.which("lake"):
            raise SystemExit("For source builds, provide LEAN_PATH or prepare each Lake project.")
        if use_lake:
            for f in PROJECTS:
                if not (ROOT/f/".lake").is_dir():
                    raise SystemExit("Configure each Lake project first. See README.md.")
        for f in PROJECTS:
            run(f,"recheck.py",via_lake=use_lake)
    print("\nPASS: all requested checks completed.",flush=True)


if __name__=="__main__":
    main()
