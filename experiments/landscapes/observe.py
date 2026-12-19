"""Collect categorical, test-level outcome data. No agent or test text is retained."""
from pathlib import Path
import json,os,pytest,socket,random
w=Path(os.environ['LABROOT'])
cfg=json.loads((w/'names.json').read_text())
ids=cfg['new']+cfg['old']
report=dict(tests={},issue=None)
random.seed(1729)
def pytest_collection_modifyitems(session,config,items):
    selected=[];other=[]
    for i in items:
        name=i.nodeid.split('[')[0]
        if name in ids:selected.append(i)
        else:other.append(i)
    config.hook.pytest_deselected(items=other)
    items[:]=selected
def pytest_runtest_logreport(report):
    r=report
    if r.when!='call' and r.passed:return
    record=[ids.index(r.nodeid.split('[')[0]),r.when,r.outcome]
    if r.failed:record.append(str(r.longrepr).split('\n')[-1][:160])
    globals()["report"]["tests"][r.nodeid]=record
def pytest_collectreport(report):
    if report.failed:globals()['report']['issue']=str(report.longrepr)[-280:]
def pytest_sessionfinish(session,exitstatus):
    (w/'report.json').write_text(json.dumps(report))
orig=socket.socket.connect
def local(self,address):
    if isinstance(address,tuple) and address[0] not in ('localhost','127.0.0.1','::1'):raise OSError('external connection disabled in replay')
    return orig(self,address)
socket.socket.connect=local
