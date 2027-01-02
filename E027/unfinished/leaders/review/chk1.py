from lit import *
w=[([],('fork',('all',1,False,False),(1,'all'),(1,'min')),None,[(('all',1,False,False),(1,'all'))])]
for n in (1,2,3): print(n, legal(2,False,w), solves(2,n,w,False),flush=True)
