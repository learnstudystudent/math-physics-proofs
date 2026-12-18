"""Offline replay. Run with --physics, --transitions, --math, --full or --integrity.
With no options a short smoke test is run. See README.md before use.
"""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from time import monotonic
import difflib,os,subprocess,sys

ROOT=Path(__file__).resolve().parent


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def integrity():
    manifest=ROOT/'SHA256SUMS'
    names=set()
    for line in manifest.read_text(encoding="ascii").splitlines():
        d,sep,name=line.partition("  ")
        if not sep or not name or name.startswith(".") or "/" in name or "\\" in name or ":" in name or name in names:
            raise ValueError("Invalid manifest entry")
        names.add(name)
        p=ROOT/name
        if p.is_symlink() or not p.is_file() or digest(p)!=d:
            raise ValueError("Missing file or digest mismatch: "+name)
    if not {p.name for p in ROOT.glob("*.py")}<=names or not {"verify.py","README.md","cubic_ledger.json"}<=names:
        raise ValueError("Incomplete manifest or extra Python source in package")
    print("PASS  SHA256SUMS (%d files)"%len(names),flush=True)


def check(script,reference,*args):
    t=monotonic()
    print("START",script,flush=True)
    call=[sys.executable,"-B","-u",str(ROOT/(script+".py")),*map(str,args)]
    r=subprocess.run(call,cwd=ROOT,stdout=subprocess.PIPE,encoding="utf-8",
                     env=dict(os.environ,PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1",PYTHONIOENCODING="utf-8"))
    if r.returncode:
        print(r.stdout[-1200:])
        raise RuntimeError("Nonzero exit status: "+script)
    def normalized(s):
        return [l.rstrip() for l in s.strip().splitlines()]
    expected=normalized((ROOT/(reference+".txt")).read_text(encoding="utf-8-sig"))
    actual=normalized(r.stdout)
    if expected!=actual:
        print("\n".join(list(difflib.unified_diff(expected,actual,fromfile=reference+".txt",tofile="replayed",lineterm=""))[:14]))
        raise ValueError("Transcript differs. Inspect the difference, including possible software-version effects.")
    print("PASS  %s   %d lines   %.1f s"%(script,len(actual),monotonic()-t),flush=True)


def physics(workers):
    check("small_bases","catalog")
    check("cubic_graphs","bases")
    check("cube_covers","cube_classes")
    check("cube_bound","cube_bound")
    check("audit_cube","audit_cube")
    with TemporaryDirectory(prefix="cover_test_") as tmp:
        regenerated=Path(tmp)/"ledger.json"
        check("prove_cubic","cubic","--ledger",regenerated)
        if digest(regenerated)!=digest(ROOT/"cubic_ledger.json"):
            raise ArithmeticError("Rebuilt polynomial ledger differs")
        print("PASS  8-vertex polynomial table, byte for byte",flush=True)
        check("audit_cubic","audit_cubic",regenerated)
        check("fixed_coupling","fixed")
        check("audit_fixed","audit_fixed",regenerated)
    check("extremal_edges","edges")
    check("small_proof","small_proof","--workers",workers)
    check("audit_small","audit_small","--workers",workers)
    check("switch_graph","switch")
    check("switch_all","switch_all","--workers",workers)
    check("audit_switch","audit_switch","--workers",workers)
    transitions(workers)


def transitions(workers):
    check("phase_exclusion","phase_exclusion","--workers",workers)
    check("phase_exclusion","phase_audit","--audit","--workers",workers)
    check("phase_count","phase_count")
    check("audit_phase","audit_phase")


def math_checks(workers):
    check("check_constants","constants")
    check("check_identities","identities")
    check("check_rows","row_pairs")
    check("check_finite","finite","--workers",workers)


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--workers",type=int,default=4,help="number of processes in multicore stages (default 4)")
    mode=ap.add_mutually_exclusive_group()
    for name in ["integrity","math","physics","transitions","full"]:
        mode.add_argument("--"+name,action="store_true")
    args=ap.parse_args()
    if not 1<=args.workers<=61:ap.error("choose 1 to 61 workers")
    t=monotonic()
    integrity()
    if args.integrity:return
    if args.full or args.physics:physics(args.workers)
    if args.full or args.math:math_checks(args.workers)
    if args.transitions:transitions(args.workers)
    if not (args.full or args.physics or args.math or args.transitions):
        check("check_constants","constants")
        check("cube_bound","cube_bound")
        check("audit_cube","audit_cube")
        check("switch_graph","switch")
        check("phase_count","phase_count")
        check("audit_phase","audit_phase")
        print("Short test only. Use --full for all primary computations.")
    print("PASS  Selected computations reproduced in %.1f s."%(monotonic()-t))
    print("These are program checks. They do not verify all steps of the manuscripts.")


if __name__=="__main__":
    main()
