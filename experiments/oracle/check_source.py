"""Optional audit with PyMuPDF. Supply a local path to arXiv 2604.07789v2 PDF.
Check axis positions and printed numbers against the hand-transcribed arms.csv.
The default offline replay uses analyze.py and needs no PDF library."""
import csv, hashlib, sys
from pathlib import Path
import fitz

f=Path(sys.argv[1]);p=fitz.open(f)
assert hashlib.sha256(f.read_bytes()).hexdigest()=='e08d900ce8ed562f05bff7f7158274f0ca38e8dedf835be3981e2525d110953f'
rows=list(csv.DictReader((Path(__file__).resolve().parents[2]/'datasets'/'oracle'/'arms.csv').open()))
# Grid positions span 20 points in Fig. 4, 20 steps in Fig. 8 and $0.50 in Fig. 9.
for page,grid,unit,first,label in [(5,129,20,166,'success_pct'),(12,132,20,172,'steps'),(12,539,.5,582,'usd')]:
    shapes=p[page].get_drawings()
    dx=shapes[grid]['rect'].y0-shapes[grid+(5 if grid==539 else 4)]['rect'].y0
    for pair,col in enumerate([1,4]):
        for idx,offset in [(1,7),(2,28)]:
            r=shapes[first+offset+col]['rect']
            assert abs(r.height*unit/dx-float(rows[pair*4+idx][label]))<.002
for page,box,side,names in [(5,(172,172,175,174),0,['success_pct']),(5,(331,175,334,177),4,['success_pct']),
     (12,(163,218,166,221),0,['steps']),(12,(330,227,333,229),4,['steps']),
     (12,(166,507,170,512),0,['usd']),(12,(333,604,336,607),4,['usd']),
     (13,(210,587,340,590),3,['success_pct','usd','steps']),(13,(381,587,509,590),7,['success_pct','usd','steps'])]:
    values=[float(a[4].strip('%$')) for a in p[page].get_text('words') if box[0]<=a[0]<=box[2] and box[1]<=a[1]<=box[3]]
    assert values==[float(rows[side][name]) for name in names], (page,box,values,names)
print("All 24 ORACLE-SWE input cells match the pinned PDF.")
