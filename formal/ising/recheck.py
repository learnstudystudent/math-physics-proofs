"""Fresh Lean build, replay and optional export. Requires Lean and Mathlib 4.36.0."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ('IsingBase', 'IsingCircle', 'IsingPeel', 'IsingBounds', 'IsingClosed', 'IsingFront',
    'IsingAngle', 'IsingDerivative', 'IsingRemainder', 'IsingGap', 'IsingConnect',
    'IsingExample', 'IsingThreeCore', 'IsingThree', 'IsingThreeSharp', 'IsingThreeEnd',
    'IsingMass', 'IsingFast')
TARGETS = ('Ising.inside_nonzero', 'Ising.outside_nonzero', 'Ising.circle', 'Ising.eliminate',
    'Ising.enclosure', 'Ising.improvement', 'Ising.closed_enclosure',
    'Ising.closed_nonzero', 'Ising.closed_disk', 'Ising.align', 'Ising.euler',
    'Ising.root_slope', 'Ising.derivative_bound', 'Ising.simple', 'Ising.centered_energy',
    'Ising.slope_upper', 'Ising.separation', 'Ising.separation_ratio',
    'Ising.uniform_slope', 'Ising.connected_simple', 'Ising.uniform_gap',
    'Ising.Example.triangle_poly', 'Ising.Example.triangle_gap',
    'Ising.Example.decoupled', 'Ising.Example.sharp_pair', 'Ising.Three.polynomial',
    'Ising.Three.exact_distances', 'Ising.Three.exact_minimum', 'Ising.Three.equal_case',
    'Ising.Three.sharp_gap', 'Ising.Three.sharp_path', 'Ising.Three.sharp_over_models',
    'Ising.mass_difference', 'Ising.optimal_center', 'Ising.pair_central',
    'Ising.tree_total', 'Ising.central_mass', 'Ising.fast_mass', 'Ising.fast_gap')

def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="Write a new NDJSON proof file. Must not exist.")
    args = parser.parse_args()
    if args.export:
        args.export = args.export.resolve()
        if args.export.exists() or not args.export.parent.is_dir():
            raise SystemExit("Choose a new file in an existing directory for --export.")
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep)
             if p and Path(p).resolve() != ROOT]
    if not paths:
        raise SystemExit("Use lake env python recheck.py in the configured proof directory.")
    tools = ["lean", "leanchecker"] + (["leanexport"] if args.export else [])
    for cmd in tools:
        if not shutil.which(cmd):
            raise SystemExit("Missing executable: " + cmd)
    with tempfile.TemporaryDirectory(prefix="check_", dir=ROOT) as td:
        location = Path(td)
        env["LEAN_PATH"] = os.pathsep.join([td] + paths)
        def run(cmd):
            print("$", " ".join(cmd), flush=True)
            proc = subprocess.run(cmd, cwd=td, env=env, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            if proc.stdout.strip():
                print(proc.stdout.strip(),flush=True)
            proc.check_returncode()
            if any(x in proc.stdout for x in ("warning:", "sorryAx")):
                raise ValueError("Unexpected compiler warning or incomplete proof")
            return proc.stdout
        if "4.36.0" not in run(["lean","--version"]):
            raise ValueError("Lean 4.36.0 is required")
        logs = []
        for name in MODULES:
            src = ROOT/(name + ".lean")
            data = src.read_bytes()
            text = data.decode("utf-8")
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern)\b", text):
                raise ValueError("Unexpected shortcut in " + src.name)
            imports = [s[7:] for s in text.splitlines() if s.startswith("import ")]
            if not imports or not all(s.startswith("Mathlib.") or
                                   s in MODULES[:MODULES.index(name)] for s in imports):
                raise ValueError("Unexpected import in " + src.name)
            print("SHA256", sha256(data).hexdigest(), src.name, flush=True)
            (location/src.name).write_bytes(data)
            logs.append(run(["lean","-j","2","-s","65536","-M","5600",
                             "-o",name+".olean",src.name]))
            if "replaying "+name not in run(["leanchecker","--verbose",name]):
                raise ValueError("No replay recorded for " + name)
        for thm in TARGETS:
            expected = "'"+thm+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if not any(expected in s for s in logs):
                raise RuntimeError("Unexpected axioms for "+thm)
        if "Ising.separation_ratio." not in logs[MODULES.index("IsingGap")]:
            raise RuntimeError("Missing root separation inequality")
        if "Ising.Example.triangle_gap " not in logs[MODULES.index("IsingExample")]:
            raise RuntimeError("Missing triangle example")
        if "Ising.Three.sharp_over_models " not in logs[MODULES.index("IsingThreeEnd")]:
            raise RuntimeError("Missing sharp three-vertex bound")
        if "Ising.fast_gap." not in logs[MODULES.index("IsingFast")]:
            raise RuntimeError("Missing size-threshold corollary")
        print(f"PASS: {len(MODULES)} modules rebuilt and replayed. {len(TARGETS)} targets checked.")
        if args.export:
            tmp=location/"export.ndjson"
            cmd=["leanexport","IsingFast","--",*TARGETS]
            print("$", " ".join(cmd), flush=True)
            with tmp.open("wb") as dest:
                subprocess.run(cmd, stdout=dest, cwd=td, env=env, check=True)
            with tmp.open("rb") as f, args.export.open("xb") as dest:
                shutil.copyfileobj(f,dest)
            print("Exported",args.export.name, args.export.stat().st_size, "bytes.")

if __name__ == "__main__":
    main()
