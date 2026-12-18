"""Offline checks for the public archive. By default use only the Python standard library."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path, PurePosixPath
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def check_manifest():
    """Check the release manifest and its relative paths before running any scripts."""
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not match:
            raise ValueError("Malformed SHA256SUMS entry")
        expected, name = match.groups()
        rel = PurePosixPath(name)
        path = ROOT / rel
        if (name in seen or rel.is_absolute() or name != rel.as_posix() or ".." in rel.parts
                or ":" in name or "\\" in name or path.is_symlink()
                or not path.resolve().is_relative_to(ROOT) or not path.is_file()):
            raise ValueError("Missing, duplicate or unsafe path " + name)
        h = sha256()
        with path.open("rb") as source:
            for block in iter(lambda: source.read(1024 * 1024), b""):
                h.update(block)
        if h.hexdigest() != expected:
            raise ValueError("SHA-256 mismatch " + name)
        seen.add(name)
    required = {"README.md", "verify.py", "LICENSE", "NOTICE.md", "formal/SHA256SUMS.txt",
                "manuscripts/SHA256SUMS", "precedence_review/SHA256SUMS", "research_screen/SHA256SUMS",
                "row_1000_audit/SHA256SUMS", "research_screen_audit/SHA256SUMS", "examples.py"}
    if not required.issubset(seen):
        raise ValueError("Missing release inputs " + str(sorted(required - seen)))
    print(f"PASS  SHA-256 for {len(seen)} listed files", flush=True)


def run(script, *args):
    print("\nRUN  ", script, *args, flush=True)
    path = ROOT / script
    env = dict(os.environ, PYTHONUTF8="1", PYTHONIOENCODING="utf-8", PYTHONDONTWRITEBYTECODE="1")
    subprocess.run([sys.executable, "-B", "-u", str(path), *args],
                   cwd=path.parent, env=env, check=True)


def main():
    cli = ArgumentParser(description=__doc__)
    exclusive = cli.add_mutually_exclusive_group()
    exclusive.add_argument("--hash-only", action="store_true", help="check all listed files only")
    exclusive.add_argument("--full", action="store_true", help="all Python computations, including enumerations")
    cli.add_argument("--workers", type=int, default=4, help="worker limit for research_screen (1..61)")
    cli.add_argument("--terms", action="store_true", help="also invoke six checkers per export, requires Lean 4.36")
    cli.add_argument("--rebuild", action="store_true", help="also rebuild Lean sources in prepared environments")
    args = cli.parse_args()
    if not 1 <= args.workers <= 61:
        cli.error("--workers must be between 1 and 61")
    if args.hash_only and (args.terms or args.rebuild):
        cli.error("--hash-only excludes --terms and --rebuild")
    if sys.flags.optimize:
        cli.error("Disable -O, -OO and PYTHONOPTIMIZE so all checks run.")
    check_manifest()
    if args.hash_only:
        return
    run("examples.py")
    modes = []
    if args.full:
        modes.append("--symbolic")
    if args.terms:
        modes.append("--terms")
    if args.rebuild:
        modes.append("--rebuild")
    run("formal/verify_all.py", *modes)
    run("precedence_review/verify.py", *(["--sympy"] if args.full else []))
    run("manuscripts/verify_package.py", *(["--full", "--sample", "--serial"] if args.full else []))
    run("research_screen/verify.py", *(["--full", "--workers", str(args.workers)] if args.full else []))
    if args.full:
        run("research_screen_audit/matching_recurrence.py")
        run("research_screen_audit/independent_asymptotic.py")
        run("row_1000_audit/check_limit.py")
        run("row_1000_audit/verify_rows.py")
    print("\nPASS  Requested checks complete. Read the manuscripts for the analytic arguments.")
    if not args.terms and not args.rebuild:
        print("Lean was not invoked. Use --terms or --rebuild in a prepared environment.")


if __name__ == "__main__":
    main()
