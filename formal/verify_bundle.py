"""Validate the stored source, outputs, verification logs and proof archives."""
from hashlib import sha256
from pathlib import Path
import sys

root=Path(__file__).resolve().parent
n=0
for line in (root/"SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
    ref,name=line.split("  ",1)
    path=(root/name).resolve()
    if not path.is_relative_to(root): raise SystemExit("Invalid path")
    h=sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda:f.read(1<<20),b""):h.update(chunk)
    if h.hexdigest()!=ref: raise SystemExit("Integrity check failed for "+name)
    n+=1
print("PASS:",n,"files match SHA256SUMS.txt.")
