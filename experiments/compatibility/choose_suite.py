"""Select and check one run of a certified repeating schedule from the lab."""
from argparse import ArgumentParser
import json
import rotation as r
p=ArgumentParser(description=__doc__)
p.add_argument('budget',type=int,help='maximum inputs per run, up to 163')
p.add_argument('build',type=int,help='zero-based build number')
p.add_argument('--historical',action='store_true',help='also protect all differing replayed releases on every build')
a=p.parse_args()
if a.build<0 or not 1<=a.budget<=r.N:p.error('build must be nonnegative and budget between 1 and 163')
rows=r.altered(a.historical)
plans=json.loads((r.OUT/('release_rotation.json' if a.historical else 'rotation.json')).read_text())
r.check(rows,plans)
valid=[x for x in plans if x['budget']<=a.budget]
if not valid:p.error('no schedule can cover the whole corpus over time while meeting all modeled obligations every build')
plan=valid[-1];k=a.build%plan['cycle']
print(json.dumps(dict(period=plan['cycle'],position=k,probe_ids=plan['schedules'][k])))
