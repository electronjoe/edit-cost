"""Rebuild the pinned small sample of source archives. Fetches, does not run, upstream code."""
import hashlib,csv,urllib.request,sys
from pathlib import Path
dest=Path(sys.argv[1]);dest.mkdir(parents=True,exist_ok=True)
def fetch(url,sha,name):
    f=dest/name
    data=f.read_bytes() if f.exists() else urllib.request.urlopen(url,timeout=120).read()
    assert hashlib.sha256(data).hexdigest()==sha,(name,'SHA-256 mismatch')
    if not f.exists():f.write_bytes(data)
fetch('https://raw.githubusercontent.com/THU-Agent/FeatBench/8157fef1578ea61e76e651138a8faef5fb422f9d/dataset/featbench_v1_0.json','11cc5a5e210b6add6faf4ef3841488dd3fb45470916a163bd28eb18fddb8c042','tasks.json')
for r in csv.DictReader(open(Path(__file__).resolve().parents[2]/'datasets'/'landscapes'/'archives.csv')):
    fetch(r['url'],r['sha256'],r['commit']+'.tar.gz')
