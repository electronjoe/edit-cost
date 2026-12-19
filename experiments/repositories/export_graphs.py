"""Re-extract numeric undirected import graphs from pinned trees. No code execution."""
import sys,csv,hashlib,tarfile,collections,multiprocessing,json,gzip
import graphs as g
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
def one(job):
    panel,r,folder=job
    s=r['commit'];name=r['repo'].split('/')[1]
    roots=g.froots[name].split() if panel=='features' else [g.roots.get(name,name)]
    f=Path(folder)/(s+'.tar.gz')
    assert hashlib.sha256(f.read_bytes()).hexdigest()==r['sha256']
    files={};names={}
    with tarfile.open(f,'r:gz') as archive:
        for m in archive:
            path=m.name.partition('/')[2]
            root=next((root for root in roots if path.startswith(root+'/')),None)
            if not m.isfile() or not path.endswith('.py') or root is None:continue
            if set(path.split('/')) & {'test','tests','testing','benchmarks','examples','__pycache__'} or path.split('/')[-1].startswith('test_'):continue
            mod=path[len(root)-len(root.split('/')[-1]):].removesuffix('.py').replace('/','.').removesuffix('.__init__')
            data=archive.extractfile(m).read()
            names[mod]=path
            files[path]=g.parse(data,path,mod)[0]
    ids={path:i for i,path in enumerate(sorted(files))}
    edges={(ids[path],ids[names[imp]]) for path,imports in files.items() for imp in imports if imp in names and names[imp]!=path}
    return dict(panel=panel,snapshot=s,repo=r['repo'],n=len(ids),arcs=len(edges),edges=sorted(set(tuple(sorted(e)) for e in edges)))
if __name__=='__main__':
    jobs=[]
    for panel,folder in zip(['data','features'],sys.argv[1:3]):
        tasks=list(csv.DictReader(open(g.ROOT/panel/'archives.csv')))
        jobs.extend((panel,r,folder) for r in tasks)
    with ProcessPoolExecutor(max_workers=4) as ex:
        data=list(ex.map(one,jobs))
    assert len(data)==233
    enc=json.dumps(data,separators=(',',':')).encode()
    (g.ROOT/'data'/'networks.json.gz').write_bytes(gzip.compress(enc,mtime=0))
    print('Source trees',len(data),'modules',sum(x['n'] for x in data),'undirected edges',sum(len(x['edges']) for x in data))
