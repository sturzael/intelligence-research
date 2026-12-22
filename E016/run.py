import os
for k in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']: os.environ[k]='1'
import csv, time, json, random, warnings
import numpy as np
from sklearn import datasets
from sklearn.linear_model import LogisticRegression
from sklearn.neighbors import KNeighborsClassifier,NearestCentroid
from sklearn.svm import SVC
from sklearn.naive_bayes import GaussianNB
from sklearn.tree import DecisionTreeClassifier
from sklearn.ensemble import RandomForestClassifier
from sklearn.discriminant_analysis import LinearDiscriminantAnalysis
from sklearn.preprocessing import StandardScaler
from sklearn.pipeline import make_pipeline
from sklearn.model_selection import train_test_split
from sklearn.metrics import balanced_accuracy_score
clock=time.process_time
names=['iris','wine','digits','breast_cancer','diabetes']
methods=['logistic','knn','nb','tree','svc','forest','lda','centroid']
seeds=range(100,120)
def write(path,data):
 with open(path,'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=list(data[0]));w.writeheader();w.writerows(data)
def bench():
 start=clock(); rows=[]
 for d in names:
  X,y=getattr(datasets,'load_'+d)(return_X_y=True)
  if d=='diabetes':y=(y>150).astype(int)
  for seed in seeds:
   a,z=train_test_split(np.arange(len(y)),test_size=.4,random_state=seed,stratify=y)
   b,c=train_test_split(z,test_size=.5,random_state=seed+1000,stratify=y[z])
   assert not (set(a)&set(b) or set(a)&set(c) or set(b)&set(c))
   for j,m in enumerate([LogisticRegression(max_iter=600),KNeighborsClassifier(5),GaussianNB(),DecisionTreeClassifier(max_depth=4,random_state=seed),SVC(),RandomForestClassifier(n_estimators=20,random_state=seed),LinearDiscriminantAnalysis(solver='lsqr',shrinkage='auto'),NearestCentroid()]):
    t=clock(); p=make_pipeline(StandardScaler(),m).fit(X[a],y[a])
    def acc(i):return balanced_accuracy_score(y[i],p.predict(X[i]))
    val=acc(b); f=clock()-t
    t=clock(); test=acc(c); g=clock()-t
    rows.append(dict(dataset=d,seed=seed,method=methods[j],validation=val,test=test,fit_cpu=f,test_cpu=g))
  print(d,flush=True)
 write('benchmark.csv',rows)
 return rows,clock()-start
def choose(query,history,policy,rng,early):
 order=list(range(8)); removed=[]
 if policy=='random':rng.shuffle(order)
 if policy=='winner':order.sort(key=lambda j:-sum(j==min(h,key=lambda k:(-h[k],k)) for h in history))
 if policy in ('rank','prune'):
  def score(j):
   vals=[h[j] for h in history if j in h]
   return sum(vals)/len(vals) if vals else .5
  order.sort(key=lambda j:-score(j))
  if policy=='prune':
   for j in order[::-1]:
    gaps=[max(h.values())-h[j] for h in history if j in h]
    if len(order)>3 and sum(x>=.05 for x in gaps)>=2 and min(gaps)>.02:
     removed.append(j);order.remove(j)
 h={}; cpu=0
 for j in order:
  h[j],cost=query(j);cpu+=cost
  if cpu>=1 or (early and len(h)>=2 and max(h.values())>=.95):break
 history.append(h)
 return min(h,key=lambda j:(-h[j],j)),h,removed,cpu
def simulate(rows):
 table={(r['dataset'],r['seed'],methods.index(r['method'])):r for r in rows}
 out=[]
 for scenario in ['main','reverse','no_stop']:
  for seed in seeds:
   for rotation in range(5):
    ds=names[rotation:]+names[:rotation]
    if scenario=='reverse':ds=ds[::-1]
    for policy in ['fixed','random','winner','rank','prune']:
     hist=[];rng=random.Random(100*seed+rotation);prev=False
     for i,d in enumerate(ds):
      def query(j):
       r=table[d,seed,j];return r['validation'],r['fit_cpu']
      t=clock();choice,h,removed,cpu=choose(query,hist,policy,rng,scenario!='no_stop')
      scores=[table[d,seed,j]['test'] for j in range(8)]
      wins={j for j,v in enumerate(scores) if abs(v-max(scores))<1e-10}
      good=int(max(scores)-scores[choice]<=.02+1e-12)
      lost=wins.issubset(removed)
      total=cpu+table[d,seed,choice]['test_cpu']+clock()-t
      out.append(dict(scenario=scenario,seed=seed,rotation=rotation,round=i+1,dataset=d,policy=policy,tried=' '.join(map(str,h)),removed=' '.join(map(str,removed)),choice=choice,attempts=len(h),charged=len(h) if good else 8,success=good,miss=int(choice not in wins),untried=int(wins.isdisjoint(h)),eliminated=int(lost),after_loss=int(prev),cpu=total,cap=int(cpu>=1)))
      prev=lost
 write('trajectories.csv',out)
 return out
def report(out):
 for scenario in ['main','reverse','no_stop']:
  print(scenario,'policy attempts charged success shifted_misses untried eliminated recovered eligible seconds cap')
  for p in ['fixed','random','winner','rank','prune']:
   group=[r for r in out if r['scenario']==scenario and r['policy']==p]
   assert len(group)==500
   def tot(k):return sum(r[k] for r in group)
   print(p,tot('attempts'),tot('charged'),tot('success'),sum(r['miss'] for r in group if r['round']>1),tot('untried'),tot('eliminated'),sum(r['after_loss']*r['success'] for r in group),tot('after_loss'),round(tot('cpu'),3),tot('cap'))
if __name__=='__main__':
 data,elapsed=bench();print('benchmark CPU',elapsed)
 report(simulate(data))
