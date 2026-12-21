"""E015-A. Run in a disposable directory. Outputs overwrite prior files."""
import os
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[k]='1'
import numpy as np, csv, json, itertools, time
from sklearn.datasets import load_digits
from scipy.special import softmax,expit
from pathlib import Path
clock=time.process_time
X,y=load_digits(return_X_y=True)
X=X/8-1
K=[0,2,4,8,16,32]
rows=[]
def unit(x): return x/np.maximum(1e-10,np.linalg.norm(x,axis=1,keepdims=True))
def init(d,r):return r.normal(0,.125,(64,d)),np.zeros(d)
def feat(x,w):return np.tanh(x@w[0]+w[1])
def train(w,x,t,seed,binary=False):
    W,b=[a.copy() for a in w]
    V=np.random.default_rng(seed).normal(0,.12,(len(b),t.shape[1]))
    c=np.zeros(t.shape[1])
    for j in range(60):
        h=np.tanh(x@W+b)
        f=h@V+c
        e=(expit(f)-t)/(len(x)*t.shape[1]**.5) if binary else (softmax(f,axis=1)-t)/len(x)
        g=(e@V.T)*(1-h*h)
        W-=.15*x.T@g
        b-=.15*g.sum(0)
        V-=.15*h.T@e
        c-=.15*e.sum(0)
    return (W,b),(V,c)
def scores(a,b,reverse=False):
    out=[.5]
    for k in K[1:]:
        s=np.vstack([a[:k],b[:k]])
        m=s.mean(0)
        s=s-m
        h=np.linalg.solve(s.T@s+np.eye(s.shape[1]),s.T@np.repeat([1.,-1.],k)*(-1 if reverse else 1))
        out.append(.5+.25*(np.sign((a[32:]-m)@h).mean()-np.sign((b[32:]-m)@h).mean())*(-1 if reverse else 1))
    return out
def case(seed,val):
    rng=np.random.default_rng(seed)
    idx=[rng.permutation(np.where(y==i)[0]) for i in range(10)]
    perm=rng.permutation(64)
    n=2 if val else 4
    bridge=idx[2:2+n]
    src=np.concatenate([a[:64] for a in bridge])
    ref=np.concatenate([a[64:96] for a in bridge])
    assert not set(ref)&set(src)
    labels=np.eye(n).repeat(64,axis=0)
    ix=np.r_[idx[0][:64],idx[1][:64]]
    oldtest=np.r_[idx[0][64:],idx[1][64:]]
    fresh=init(32,rng)
    t=clock()
    old,head=train(fresh,X[ix],np.eye(2).repeat(64,axis=0),seed)
    oldcost=clock()-t
    t=clock()
    teacher,th=train(init(64,rng),X[src],labels,seed)
    tcost=clock()-t
    sides=rng.integers(0,n,8)
    other=(sides+rng.integers(1,n,8))%n
    def compare(srcx,refx):
        means=unit(labels.T@unit(srcx))
        return (unit(refx)@(means[sides]-means[other]).T>=0).astype(float)
    t=clock()
    msg=compare(feat(X[src],teacher),feat(X[ref],teacher))
    mcost=clock()-t
    t=clock()
    plain=compare(X[src],X[ref])
    pcost=clock()-t
    t=clock()
    soft=softmax(feat(X[ref],teacher)@th[0]+th[1],axis=1)
    scost=clock()-t
    del teacher,th
    arms={'fresh':(fresh,0.),'old':(old,oldcost),'discard':(old,oldcost+tcost+mcost),'pixels':(None,0.)}
    for arm,answers,prep,bi in [('comparison',msg,tcost+mcost,True),('fixed',plain,pcost,True),('shuffle',rng.permutation(msg),tcost+mcost,True),('supervised',np.eye(n).repeat(32,axis=0),0.,False),('distill',soft,tcost+scost,False)]:
        t=clock()
        receiver,_=train(old,X[ref],answers,seed+1000,bi)
        arms[arm]=receiver,oldcost+prep+clock()-t
    del msg,plain,soft,answers,_
    for arm,(w,cost) in arms.items():
        oldacc=None if w is None or arm=='fresh' else np.mean((feat(X[oldtest],w)@head[0]+head[1]).argmax(1)==y[oldtest])
        for a,b in itertools.combinations(range(4,6) if val else range(6,10),2):
            for mode in ('normal','reversed','permuted'):
                t=clock()
                def view(i):
                    z=X[idx[i]]
                    if mode=='permuted':z=z[:,perm]
                    return z if w is None else feat(z,w)
                s=scores(view(a),view(b),mode=='reversed')
                elapsed=clock()-t
                hit=next((k for k,f in zip(K,s) if f>=.85),None)
                rows.append(dict(seed=seed,split='validation' if val else 'test',pair=str(a)+str(b),mode=mode,arm=arm,first=hit,capped=hit or 32,miss=int(hit is None),old=oldacc,prep_cpu=cost,curve_cpu=elapsed,**{f'k{k}':v for k,v in zip(K,s)}))
def summary(split,mode):
    out={}
    for arm in sorted(set(r['arm'] for r in rows)):
        data=[r for r in rows if r['split']==split and r['mode']==mode and r['arm']==arm]
        out[arm]={k:np.mean([r[k] for r in data]) for k in ['capped','miss','prep_cpu','curve_cpu']+['k'+str(i) for i in K]}
        if data[0]['old'] is not None:out[arm]['old']=np.mean([r['old'] for r in data])
    return out
start=clock()
for i in range(811,835):case(i,True)
val=summary('validation','normal')
best=min(['fixed','supervised','distill','old','fresh','pixels'],key=lambda k:(val[k]['capped'],val[k]['miss'],-np.mean([val[k]['k'+str(j)] for j in K])))
for i in range(811,835):case(i,False)
out=dict(validation=val,best=best,normal=summary('test','normal'),shift=summary('test','permuted'))
def array(arm,mode,metric):
    return np.array([r[metric] for r in rows if r['arm']==arm and r['split']=='test' and r['mode']==mode]).reshape(24,6)
for arm in val:
    for k in K:
        assert np.array_equal(array(arm,'normal',f'k{k}'),array(arm,'reversed',f'k{k}'))
        assert np.array_equal(array('old','normal',f'k{k}'),array('discard','normal',f'k{k}'))
idx=np.random.default_rng(309).integers(24,size=(10000,24))
for arm in ['old','fixed','supervised','distill',best]:
    d=(array(arm,'normal','capped')-array('comparison','normal','capped')).mean(1)
    out['saving_vs_'+arm]=[d.mean(),*np.percentile(d[idx].mean(1),[2.5,97.5])]
out['cpu_seconds']=clock()-start
with open('rows.csv','w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
Path('summary.json').write_text(json.dumps(out,indent=2)+'\n')
print('best',best,out['cpu_seconds'])
for a,v in out['normal'].items():print(a,*(round(v.get(k,0),4) for k in ['capped','miss','k2','k32','old','prep_cpu','curve_cpu']),round(out['shift'][a]['k32'],4))
print({k:v for k,v in out.items() if k.startswith('saving')})
