"""Prepare exact edge tables for the small-base certificate, outside n=8.
Only the standard library is needed. Compressed tables are disposable.
"""
import gzip,json,sys
from pathlib import Path
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from small_bases import catalog,word
from cubic_graphs import table
from check_constants import require


def path(root,n,k):
    return Path(root)/("rows_%02d_%02d.json.gz"%(n,k))


def compute(g):
    reps=g.classes()
    w,e,t,h,c=g.choose()
    require(w in reps,"witness")
    rows={word(k):table(g.edges(k))[0] for k in reps}
    return {"n":g.n,"id":g.key,"base":g.E,"tree":g.tree,"free":g.free,
            "w":word(w),"edge":e,"trees":t,"score":h,"ties":c,"rows":rows}


def store(obj):
    root,g=obj
    f=compute(g)
    fn=path(root,g.n,g.key)
    fn.write_bytes(gzip.compress(json.dumps(f,separators=(',',':')).encode("ascii"),compresslevel=2,mtime=0))
    return g.n,g.key,len(f["rows"]),f["w"],fn.stat().st_size


def generate(root,workers):
    root=Path(root)
    root.mkdir(exist_ok=True,parents=True)
    graphs=[g for n in (4,6,10) for g in catalog(n)]
    require(len(graphs)==22,"graph list")
    total=0
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for n,k,count,w,size in pool.map(store,[(root,g) for g in graphs]):
            print(n,k,count,w,size,flush=True)
            total+=count
    print("Total connected lift classes outside n=8:",total)


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("directory",type=Path)
    cli.add_argument("--workers",type=int,default=4)
    opts=cli.parse_args()
    generate(opts.directory,opts.workers)
