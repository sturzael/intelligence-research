import sys,time; sys.path.insert(0,'/root/work/intelligence-research/E028')
from world import *
world,arm=sys.argv[1:3]; per=int(sys.argv[3]); G=int(sys.argv[4]); os.environ
lab=Lab(True); J=(8,60,20,50); E2=30
who=[g for g in lab.groups for _ in range(per)]; L=len(who)
m=max(len(lab.away(g)) for g in lab.groups); n=int(np.lcm.reduce([len(lab.away(g)) for g in lab.groups]))
fams=np.array([np.tile(lab.away(g),n//len(lab.away(g))) for g in who],np.int32)
names=np.tile(np.arange(OPS),(L,1))
if world=='B':
    r=np.random.default_rng(99)
    for l in range(L):
        while True:
            p=r.permutation(OPS)
            if (p!=np.arange(OPS)).all(): names[l]=p; break
def quality(Ms,R=24,edits=60,seed=5):
    jobs=[(l,f) for l in range(L) for f in lab.home(who[l]) for _ in range(R)]; l=np.array([a for a,_ in jobs]); fam=np.array([b for _,b in jobs],np.int32); sd=seeds(seed,n=len(jobs))
    x,w=lab.grow_solvers(fam,sd,edits,20,Ms[l],blank(len(fam))); e=lab.exam(fam,seeds(seed,2,n=len(jobs)),300,x); return np.array([e[l==i].mean() for i in range(L)])
y=blank(L); out=[quality(y)]; t=time.time()
for g in range(G):
    M={'fixed':blank(L),'self':y.copy(),'peer':np.roll(y.reshape(-1,per),1,1).reshape(-1).copy(),'coin':blank(L)}[arm]
    y,w=lab.grow_methods(fams,seeds(21,g,n=L),E2,J,M,y,int(arm=='coin'),names); out.append(quality(y))
o=np.array(out); print(world,arm,' '.join(f'{v:.3f}' for v in o.mean(1)),'| se last',round(o[-1].std()/L**.5,4),'groups',o[-1].reshape(-1,per).mean(1).round(3),f'{time.time()-t:.0f}s',flush=True)
np.save(f'/tmp/p3_{world}_{arm}.npy',o)
