"""Ablation: all reads before proposals versus unrestricted interleaving.
Also permits a constrained policy that spends no reads until one failed submission.
"""
from analyze import HERE,write,query_sets,decisions,FEE
import sys,csv,json
def compare(q,R,S,p):
    m=1<<q
    pure=[0]*m;stage=[0]*m;joint=[0]*m
    ptotal=[0]*m;stotal=[0]*m;jtotal=[0]*m
    for s in range(1,m):
        n=s.bit_count()
        if n==1:
            pure[s]=stage[s]=joint[s]=ptotal[s]=stotal[s]=jtotal[s]=FEE
            from_feedback=from_feedback_avg=FEE
            continue
        pure[s]=FEE+min(max(pure[k] for k in g) for g in S[s])
        ptotal[s]=FEE*n+min(sum(ptotal[k] for k in g) for g in S[s])
        from_feedback=FEE+min(max(joint[k] for k in g) for g in S[s])
        from_feedback_avg=FEE*n+min(sum(jtotal[k] for k in g) for g in S[s])
        joint[s]=from_feedback;jtotal[s]=from_feedback_avg
        stage[s]=pure[s];stotal[s]=ptotal[s]
        for g in R[s]:
            stage[s]=min(stage[s],p+max(stage[k] for k in g))
            stotal[s]=min(stotal[s],p*n+sum(stotal[k] for k in g))
            joint[s]=min(joint[s],p+max(joint[k] for k in g))
            jtotal[s]=min(jtotal[s],n*p+sum(jtotal[k] for k in g))
        assert joint[s]<=stage[s]<=pure[s] and jtotal[s]<=stotal[s]<=ptotal[s]
    return pure[-1],stage[-1],from_feedback,joint[-1],ptotal[-1],stotal[-1],from_feedback_avg,jtotal[-1]
def main():
    dest=HERE if len(sys.argv)==1 else __import__('pathlib').Path(sys.argv[1])
    games=json.loads((HERE/'active.json').read_text())
    checks={(r['program'],r['access'],r['feedback'],int(r['read_quarters'])):
        (int(r['worst_quarters']),int(r['prior_total_quarters'])) for r in csv.DictReader(open(HERE/'values.csv')) if r['selection']=='closest'}
    out=[]
    for n,g in games.items():
        X=g['worlds'];q=len(X)
        options,feedback=query_sets(X,g['official'])
        R={k:decisions(q,z) for k,z in options.items() if k!='none'}
        for fb,proposals in feedback.items():
            S=decisions(q,proposals)
            for a in ['examples','full']:
                for price in [1,2,4,8]:
                    b,e,h,u,b0,e0,h0,u0=compare(q,R[a],S,price)
                    assert checks[n,'none',fb,0]==(b,b0)
                    assert checks[n,a,fb,price]==(u,u0)
                    out.append(dict(program=n,access=a,feedback=fb,read_quarters=price,worlds=q,
                        submit_only=b/4,read_first_stage=e/4,submit_first=h/4,interleaved=u/4,
                        uniform_submit_only=b0/(4*q),uniform_read_first_stage=e0/(4*q),uniform_submit_first=h0/(4*q),uniform_interleaved=u0/(4*q)))
    write(dest,'staging',out)
    print('Compared staged vs adaptive access in',len(out),'priced games.')
if __name__=='__main__':main()
