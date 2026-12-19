"""Fetch one pre-change tree for the earliest benchmark instance in each repo/version band.
Read only Python text, and never import or execute code from an archive."""
from pathlib import Path
import csv,sys,tarfile,time,urllib.request,hashlib,shutil,concurrent.futures
BASE=Path(__file__).resolve().parents[2]/'datasets'/'repositories'
cache=Path(sys.argv[1]) if len(sys.argv)>1 else BASE/'cache'
cache.mkdir(parents=True,exist_ok=True)
feature='--features' in sys.argv
folder='features' if feature else 'data'
tasks=sorted(csv.DictReader(open(BASE/folder/'tasks.csv')),key=lambda r:(r['created_at'],r['instance_id']))
group={}
for r in tasks: group.setdefault(r['base_commit'] if feature else (r['repo'],r['version']),r)
def fetch(r):
    s=r['base_commit']; f=cache/(s+'.tar.gz')
    url='https://codeload.github.com/'+r['repo']+'/tar.gz/'+s
    for i in range(3):
        try:
            if not f.exists():
                t=f.with_suffix('.part')
                with urllib.request.urlopen(url,timeout=70) as stream,t.open('wb') as out:shutil.copyfileobj(stream,out)
                with tarfile.open(t,'r:gz') as ar: assert ar.next().name.endswith(s)
                t.replace(f)
            h=hashlib.sha256(f.read_bytes()).hexdigest()
            print(r['repo'],r['version'],s[:8],f.stat().st_size,flush=True)
            return [r[k] for k in ['repo','version','instance_id','base_commit']]+[url,h]
        except Exception as e:
            print('RETRY',r['repo'],s[:8],e,flush=True);time.sleep(i+2)
    raise Exception(url)
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
    result=list(pool.map(fetch,group.values()))
with open(BASE/folder/'archives.csv','w') as f:
    w=csv.writer(f);w.writerow(['repo','version','representative','commit','url','sha256']);w.writerows(result)
