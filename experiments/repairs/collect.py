"""Collect empirical equality partitions. Run in isolated Linux CPython 3.12.
Executes pinned upstream code and its local variants. Does not install packages.
See README.md for assumptions. Keep assertions enabled.
"""
import ast,copy,hashlib,io,json,random,resource,sys,tarfile,types,urllib.request
from pathlib import Path
REV='4257f44b0ff1181dedaedee6a447e133219fcebf'
URL='https://codeload.github.com/jkoppel/QuixBugs/tar.gz/'+REV
SHA='b9f87db002c152e579f9fab860417b122ad9d7e6240f311dbf49082965151b1f'
HERE=Path(__file__).resolve().parents[2]/'datasets'/'repairs'
def corpus(name,testcases):
    r=random.Random('edit-cost/3/v1/'+name)
    I=r.randint
    V=lambda:[I(-5,5) for _ in range(I(0,8))]
    S=lambda:''.join(r.choice('abcz') for _ in range(I(0,5)))
    def fresh():
        if name=='bitcount': return [I(0,1024)]
        if name=='bucketsort':
            k=I(1,8);return [[I(0,k-1) for _ in range(I(0,8))],k]
        if name in ('find_first_in_sorted','find_in_sorted'):
            x=sorted(V());return [x,r.choice([I(-6,6)]+x)]
        if name=='flatten':
            def gen(h):return [I(0,9) if h==0 or r.random()<0.55 else gen(h-1) for _ in range(I(0,4))]
            return [gen(3)]
        if name=='gcd':return [I(1,75),I(0,75)]
        if name=='get_factors':return [I(1,200)]
        if name=='hanoi':return [I(0,7),*r.sample([1,2,3],2)]
        if name=='is_valid_parenthesization':
            return [''.join(r.choice('()') for _ in range(I(0,12)))]
        if name=='kheapsort':
            x=r.sample(range(20),I(2,8));k=max(abs(i-sorted(x).index(v)) for i,v in enumerate(x));return [x,I(k,len(x)-1)]
        if name=='knapsack':return [I(1,12),[[I(1,10),I(1,10)] for _ in range(I(1,6))]]
        if name=='kth':
            x=[I(0,5) for _ in range(I(1,7))];return [x,r.randrange(len(x))]
        if name in ('lcs_length','longest_common_subsequence','levenshtein'):return [S(),S()]
        if name=='lis':return [r.sample(range(15),I(0,8))]
        if name in ('quicksort','mergesort','max_sublist_sum'):return [V()]
        if name=='next_palindrome':
            h=I(1,4);a=[I(1,9)]+[I(0,9) for _ in range(h-1)];return [a+a[::-1][I(0,1):]]
        if name=='next_permutation':return [r.sample(range(10),I(2,6))]
        if name=='pascal':return [I(1,12)]
        if name=='possible_change':return [sorted(r.sample(range(1,8),I(1,5))),I(0,20)]
        if name=='powerset':return [r.sample(range(10),I(0,5))]
        if name=='rpn_eval':
            t=[float(I(1,7))]
            for _ in range(I(1,4)):t.extend([float(I(1,6)),r.choice('+-*/')])
            return [t]
        if name=='shunting_yard':
            t=[I(1,6)]
            for _ in range(I(0,4)):t.extend([r.choice('+-*/'),I(1,6)])
            return [t]
        if name=='sieve':return [I(1,100)]
        if name=='sqrt':return [I(1,100),r.choice([.01,.1,.25,.5])]
        if name=='subsequences':
            a=I(0,6);b=a+I(1,8);return [a,b,I(0,b-a+1)]
        if name=='to_base':return [I(1,512),I(2,35)]
        if name=='wrap':
            return [' '.join(['x'*I(1,6) for _ in range(I(1,8))]),I(1,9)]
        raise ValueError(name)
    extra=[]
    for _ in range(8000):
        q=fresh()
        if q not in testcases and q not in extra:extra.append(q)
        if len(extra)>=64:break
    return extra

def variants(t):
    args=sorted({e.arg for e in ast.walk(t) if isinstance(e,ast.arg)}|{e.id for e in ast.walk(t) if isinstance(e,ast.Name) and isinstance(e.ctx,ast.Store)})
    for i,e in enumerate(ast.walk(t)):
        def changed(replace,label):
            p=copy.deepcopy(t); f=list(ast.walk(p))[i]
            for k,v in replace.items():setattr(f,k,copy.deepcopy(v))
            return label,e.lineno,e.col_offset,ast.fix_missing_locations(p)
        if isinstance(e,ast.Compare) and len(e.ops)==1 and isinstance(e.ops[0],(ast.Lt,ast.Gt,ast.Eq,ast.NotEq,ast.LtE,ast.GtE)):
            for k in (ast.Lt,ast.Gt,ast.Eq,ast.NotEq,ast.LtE,ast.GtE):
                if type(e.ops[0])!=k: yield changed({'ops':[k()]},'compare')
        if isinstance(e,ast.BoolOp):yield changed({'op':ast.Or() if isinstance(e.op,ast.And) else ast.And()},'boolean')
        if isinstance(e,ast.Constant) and type(e.value)==int:
            for x in sorted({0,1,e.value-1,e.value+1}-{e.value}):yield changed({'value':x},'offset')
        if isinstance(e,(ast.If,ast.IfExp,ast.While)):
            yield changed({'test':ast.UnaryOp(op=ast.Not(),operand=e.test)},'negate')
        if isinstance(e,ast.BinOp):
            if isinstance(e.op,(ast.Add,ast.Sub)):
                yield changed({'op':ast.Sub() if isinstance(e.op,ast.Add) else ast.Add()},'arithmetic')
            yield changed({'left':e.right,'right':e.left},'reverse')
        if isinstance(e,ast.AugAssign) and isinstance(e.op,(ast.Add,ast.Sub)):
            yield changed({'op':ast.Sub() if isinstance(e.op,ast.Add) else ast.Add()},'accumulate')
        if isinstance(e,ast.Call):
            for j in range(1,len(e.args)):
                a=list(e.args);a[j-1],a[j]=a[j],a[j-1];yield changed({'args':a},'swap')
            if isinstance(e.func,ast.Name) and e.func.id in ('min','max','any','all'):
                k={'min':'max','max':'min','any':'all','all':'any'}[e.func.id]
                yield changed({'func':ast.Name(id=k,ctx=ast.Load())},'aggregate')
        if isinstance(e,ast.Name) and isinstance(e.ctx,ast.Load) and e.id in args:
            for other in args:
                if other!=e.id:yield changed({'id':other},'rename')
        if isinstance(e,ast.Slice):
            for k in ('lower','upper'):
                if getattr(e,k) is not None:yield changed({k:None},'slice')
        if isinstance(e,ast.Return) and e.value is not None:
            for val in [False,True,0,1,-1,[],None]:
                new=ast.parse(repr(val),mode='eval').body
                if ast.dump(new)!=ast.dump(e.value):yield changed({'value':new},'return')

def plain(x,budget):
    budget[0]-=1
    if budget[0]<0:raise OverflowError
    if isinstance(x,(types.GeneratorType,tuple,list)):
        if isinstance(x,(tuple,list)) and len(x)>5000: raise OverflowError
        return [plain(k,budget) for k in x]
    if type(x)==float and x.is_integer():return int(x)
    if type(x) in (str,int,float,bool,type(None)):return x
    raise TypeError
def encode(x):return json.dumps(plain(x,[10000]),separators=(',',':'),allow_nan=False)
class Budget(Exception):pass
def lookup(t,name,qs,early=None):
    env={}
    try:exec(compile(t,'<subject>','exec'),env)
    except Exception:return ['ERR']*len(qs)
    out=[]
    def watch(frame,event,arg):
        nonlocal steps
        if frame.f_code.co_filename=='<subject>':
            if event=='line':
                steps+=1
                if steps>80000:raise Budget()
            return watch
        return None
    for q in qs:
        args=copy.deepcopy(q);steps=0
        try:
            sys.settrace(watch)
            try: v=encode(env[name](*args))
            finally:sys.settrace(None)
            out.append(v if len(v)<50000 else 'ERR')
        except Exception:
            out.append('ERR')
        if early is not None and out[-1]=='ERR' and len(out)>=early:
            return out+['SKIP']*(len(qs)-len(out))
        if early is not None and len(out)==early and 'ERR' in out:
            return out+['SKIP']*(len(qs)-len(out))
    return out
def read(path):
    archive=Path(path)
    if not archive.exists():
        with urllib.request.urlopen(URL,timeout=90) as f:data=f.read()
        assert hashlib.sha256(data).hexdigest()==SHA
        archive.write_bytes(data)
    payload=archive.read_bytes()
    assert hashlib.sha256(payload).hexdigest()==SHA
    with tarfile.open(fileobj=io.BytesIO(payload),mode='r:gz') as ar:
        return {f.name.partition('/')[2]:ar.extractfile(f).read().decode() for f in ar if f.isfile() and f.name.partition('/')[2].startswith(('correct_python_programs/','python_programs/','json_testcases/'))}
def main():
    import warnings
    warnings.filterwarnings('ignore',category=SyntaxWarning)
    assert __debug__
    resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
    raw=read(sys.argv[1])
    dest=Path(sys.argv[2]);dest.mkdir(exist_ok=True,parents=True)
    allp={}
    for file in sorted(k for k in raw if k.startswith('json_testcases/') and k.endswith('.json')):
        name=Path(file).stem
        t=ast.parse(raw['correct_python_programs/'+name+'.py'])
        b=ast.parse(raw['python_programs/'+name+'.py'])
        cases=[json.loads(s) for s in raw[file].splitlines()]
        actual=list(range(len(cases)))
        testcases=[q for q,v in cases];aux=corpus(name,testcases)
        initial=lookup(t,name,testcases+aux)
        idx=[i for i in actual if initial[i]!='ERR']
        gen=[j for j in range(len(aux)) if initial[len(cases)+j]!='ERR']
        qs=[testcases[i] for i in idx]+[aux[j] for j in gen]
        base=lookup(t,name,qs)
        assert 'ERR' not in base
        mismatch=[idx[i] for i,x in enumerate(base[:len(idx)]) if x!=encode(cases[idx[i]][1])]
        symbols=[{} for _ in qs]
        def label(v):
            return [-1 if x=='ERR' else -2 if x=='SKIP' else d.setdefault(x,len(d)) for d,x in zip(symbols,v)]
        def typ(v):
            if v in ('ERR','SKIP'):return '-'
            if v=='null':return 'none'
            if v in ('true','false'):return 'bool'
            if v.startswith('['):return 'list'
            if v.startswith('"'):return 'str'
            return 'number'
        def row(f,l,c,s):
            code=ast.dump(s);key=hashlib.sha256(code.encode()).hexdigest()
            values=lookup(s,name,qs,len(idx))
            broad_type=all(typ(v) in {typ(k) for k in base} for v in values)
            return {'class':f,'line':l,'col':c,'ast_hash':key,'broad_type':broad_type,'values':label(values)}
        ref=row('reference',0,0,t)
        defect=row('defect',0,0,b)
        data=[];seen={ast.dump(t),ast.dump(b)}
        for f,l,c,s in variants(t):
            key=ast.dump(s)
            if key in seen:continue
            seen.add(key)
            data.append(row(f,l,c,s))
        allp[name]=dict(official=len(cases),used=idx,generated=len(aux),retained=gen,mismatches=mismatch,ref=ref,bug=defect,variants=data)
        print(name,len(idx),len(aux),'mismatch',mismatch,'variants',len(data),'valid',sum(-1 not in r['values'] for r in data),flush=True)
        (dest/'matrix.json').write_text(json.dumps(allp,separators=(',',':'))+'\n')
if __name__=='__main__':main()
