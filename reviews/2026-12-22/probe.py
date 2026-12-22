# Two exploratory checks, not part of the published study.
import csv,numpy as np,collections
from pathlib import Path
R=str(Path(__file__).resolve().parents[2])+'/'
rows=[r for r in csv.DictReader(open(R+'E016/trajectories.csv')) if r['scenario']=='main']
b=list(csv.DictReader(open(R+'E016/benchmark.csv')))
print('E016 unique (dataset,seed,choice) among 500 fixed decisions:',len({(r['dataset'],r['seed'],r['choice']) for r in rows if r['policy']=='fixed'}))
by=collections.defaultdict(lambda:[0]*20)
for r in rows: by[r['policy']][int(r['seed'])-100]+=int(r['success'])
rng=np.random.default_rng(0)
for p in ['random','winner','rank','prune']:
    d=np.array(by['fixed'])-np.array(by[p]); m=d[rng.integers(20,size=(10000,20))].sum(1)
    print('fixed minus',p,'successes',d.sum(),'95% over seeds',np.percentile(m,[2.5,97.5]))
from sklearn import datasets
for n in ['iris','wine','digits','breast_cancer','diabetes']:
    N=len(getattr(datasets,'load_'+n)().target); print(n,'test examples ~',round(N*.2),'one error = %.1f points'%(100/(N*.2)))
# E001-H controls: what in the 1000 prior updates buys the 17-step saving?
N=512;g=np.random.default_rng(771904);w0=g.normal(0,.5,(N,2,16));v0=g.normal(0,.25,(N,16))
def score(w,v,x):
    h=np.tanh(x@w);return h,(h@v[...,None])[...,0]
def update(w,v,x):
    h,z=score(w,v,x);d=-1/(1+np.exp(z))/len(x);gr=x.T@((1-h*h)*d[:,:,None]*v[:,None,:]);v-=.1*(d[:,:,None]*h).sum(1);w-=.1*gr
train=np.array([[1.,2],[1.,-2]]);test=np.array([[1.,-3]])
def pre(x,n=1000):
    w=w0.copy();v=v0.copy()
    for _ in range(n):update(w,v,x)
    return w,v
def steps(w,v):
    w=w.copy();v=v.copy();t=np.full(N,201)
    for i in range(201):
        z=score(w,v,test)[1][:,0];t[(t==201)&(z>=np.log(9))]=i
        if i<200:update(w,v,train)
    return t
nrm=lambda a:np.sqrt((a**2).sum(axis=tuple(range(1,a.ndim)),keepdims=True))
wp,vp=pre(train[:1])
arms={'fresh':(w0,v0),'pretrained on shortcut (published)':(wp,vp),
 'fresh, rescaled to pretrained weight size':(w0*nrm(wp)/nrm(w0),v0*nrm(vp)/nrm(v0)),
 'pretrained on opposite label':pre(-train[:1]),
 'pretrained on irrelevant input (0,2)':pre(np.array([[0.,2]])),
 'pretrained on relevant input (1,0)':pre(np.array([[1.,0]]))}
for n in (10,50,100,300): arms[f'published recipe, only {n} prior updates']=pre(train[:1],n)
f=steps(w0,v0)
for k,a in arms.items():
    t=steps(*a);print(f'{k:45s} median {np.median(t):6.1f}  mean saved {(f-t).mean():6.2f}  never {int((t>200).sum())}')
