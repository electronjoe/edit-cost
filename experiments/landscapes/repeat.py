"""Compare all primary base runs and every accepted candidate with a fresh run."""
import json,csv,sys
from pathlib import Path
D=Path(__file__).resolve().parents[2]/'datasets'/'landscapes'
logs=Path(sys.argv[1])/'logs'
rows=[]
for task in json.load(open(D/'observations.json')):
    if not task['primary']:continue
    d=logs/task['task']
    for i,fails in enumerate(task['failures']):
        if i and fails:continue
        def read(j):
            x=json.loads((d/f'{i}_{j}.json').read_text())
            return {k:v[:3] for k,v in x['tests'].items()},x['rc']
        orig,c0=read(0);new,c1=read(1)
        eq=int(orig==new and c0==c1)
        rows.append([d.name,i,len(orig),len(new),c0,c1,eq])
        if not eq:print(rows[-1])
print('Endpoint repeats',len(rows),'identical statuses',sum(x[-1] for x in rows))
with (D/'repeats.csv').open('w') as fp:
    w=csv.writer(fp);w.writerow('task mask initial_cases repeat_cases initial_exit repeat_exit identical'.split());w.writerows(rows)
