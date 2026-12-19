"""Lossless encoding of observed failure sets. Standard library only.
Usage: python3 codec.py train history.json > book.json
       python3 codec.py encode book.json new.json > packet.json
       python3 codec.py decode book.json packet.json > restored.json
Both inputs history and new are JSON lists of lists of *test IDs*.
Keep every complete test log. The codebook digest identifies a version.
"""
from priority import priority
from pathlib import Path
import argparse,hashlib,json
def normalize(r):
    if not isinstance(r,(list,tuple)) or any(type(v) not in (str,int) for v in r):
        raise ValueError('Use a list of string or integer IDs.')
    return tuple(sorted(set(r)))
def fit(train):
    p=priority([normalize(r) for r in train])
    return p['maximum_matching']
def version(book):
    return hashlib.sha256(json.dumps(book,separators=(',',':')).encode()).hexdigest()
def dictionary(book):
    lookup={i:normalize(r) for i,r in book}
    if len(lookup)!=len(book) or len(set(lookup.values()))!=len(book) or any(i not in r for i,r in lookup.items()):
        raise ValueError('Invalid codebook')
    return lookup
def encode(book,batch):
    fwd={r:i for i,r in dictionary(book).items()}
    def send(r):
        if not r:return ['pass']
        if r in fwd:return ['one',fwd[r]]
        return ['full',list(r)]
    return dict(version=version(book),reports=[send(normalize(r)) for r in batch])
def decode(book,packet):
    if version(book)!=packet['version']:raise ValueError('Codebook mismatch')
    inv=dictionary(book)
    def read(w):
        if w==['pass']:return []
        mode,payload=w
        if mode=='one':return list(inv[payload])
        if mode=='full':return list(normalize(payload))
        raise ValueError('Invalid mode')
    return [read(w) for w in packet['reports']]
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('op',choices=['train','encode','decode'])
    ap.add_argument('first',type=Path);ap.add_argument('second',type=Path,nargs='?')
    a=ap.parse_args();x=json.loads(a.first.read_text())
    if a.op=='train':z=fit(x)
    else:z=(encode if a.op=='encode' else decode)(x,json.loads(a.second.read_text()))
    print(json.dumps(z))
