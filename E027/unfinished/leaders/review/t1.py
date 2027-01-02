from lit import *
import time
L=lambda way,hear=None,same=False,lead=False:(way,hear,same,lead)
def paxos3(p): 
    return ([(L('conv',1 if p else None),(1,'any'))],('fork',L('cast',None,False,p),(0,'any'),(0,'any')),None,[(L('all',1 if p else None),(1,'any'))])
def paxos4(p): 
    return ([(L('conv',1 if p else None),(1,'any'))],('fork',L('cast',None,False,p),(0,'any'),(0,'any')),None,[(L('conv',1 if p else None),(1,'any')),(L('cast',None,False,p),(0,'any'))])
for name,px in (('paxos3',paxos3),('paxos4',paxos4)):
    print(name,'legal',legal(2,True,[px(False),px(True)]),'light',light(px(True)))
    for n in (1,2,3):
        t=time.time()
        print(name,n,'unpromised,promised:',solves(2,n,[px(False),px(True)],True),'unpromised only',solves(2,n,[px(False)],True), round(time.time()-t,1),'s',flush=True)
