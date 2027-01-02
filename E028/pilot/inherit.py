import sys,time; sys.path.insert(0,'/root/work/intelligence-research/E028')
from world import *
lab=Lab(True); J=(8,60,20,50); E2=30; per=12
who=[g for g in lab.groups for _ in range(per)]; L=len(who); n=int(np.lcm.reduce([len(lab.away(g)) for g in lab.groups]))
fams=np.array([np.tile(lab.away(g),n//len(lab.away(g))) for g in who],np.int32)
def train(M,work,seed,life=200):
    x=blank(L); r=np.random.default_rng(seed)
    for k in range(work//(40*life)): x,_=lab.grow_solvers(np.array([r.choice(fams[l]) for l in range(L)],np.int32),seeds(seed,k,n=L),life,20,M,x)
    return x
def waits(M,X,R=24,W=(0,10,30,100,300,1000),seed=6):
    jobs=[(l,f) for l in range(L) for f in lab.home(who[l]) for _ in range(R)]; l=np.array([a for a,_ in jobs]); fam=np.array([b for _,b in jobs],np.int32); x=X[l].copy(); at=0; o=[]
    for i,w in enumerate(W):
        if w>at: x,_=lab.grow_solvers(fam,seeds(seed,i,n=len(jobs)),w-at,20,M[l],x); at=w
        o.append(lab.exam(fam,seeds(seed,99,n=len(jobs)),300,x).mean())
    return ' '.join(f'{v:.3f}' for v in o)
y=blank(L)
for g in range(4): y,w=lab.grow_methods(fams,seeds(21,g,n=L),E2,J,y.copy(),y)
W4=int(w[0])*4; y4=y.copy()
for g in range(4,8): y,w=lab.grow_methods(fams,seeds(21,g,n=L),E2,J,y.copy(),y)
b=blank(L); print('work half',W4,flush=True)
t=time.time(); Sh0=train(b,W4,31); print(time.time()-t,flush=True); Sh4=train(y4,W4,31); Sf=train(b,2*W4,32); Sf8=train(y,2*W4,32)
for nme,M,X in [('S0 M0',b,b),('S0 M4',y4,b),('S0 M8',y,b),('Shalf(M0) M0',b,Sh0),('Shalf(M0) M4',y4,Sh0),('Shalf(M4) M0',b,Sh4),('Shalf(M4) M4 = both',y4,Sh4),('Sfull(M0) M0 = solver',b,Sf),('Sfull(M8) M8 not matched',y,Sf8)]: print(f'{nme:28s}',waits(M,X),flush=True)
