# Best beta in lam (lam n)' >= beta lam n, n=|Y G^(1/2)|^2, provable by squares of words in G and d_i.   python -B third_order.py 4
import sys, numpy as np, time
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','search'))
from graph_search import *
t0=time.time()
def lamder(o):                                   # (1+lam d/dlam) acting on trace words (weight lam included): G -> -G - G D_k D_k G
    inv={v:k for k,v in idx.items()}; out=Vec()
    for k,c in list(o.items()):
        m,E=inv[k]; out[k]=out.get(k,0)+c*(1-m)
        for g in range(m):
            sh=lambda s:s if s<=g else s+1
            out.ad(W(m+1,[(sh(a),sh(b)) for a,b in E]+[(g+1,g+1)]),-c)
    return out
def base():
    f=Vec(); n_=Vec()
    for a,ca in (((0,),1),((1,),-1)):
        for b,cb in (((0,),1),((1,),-1)): prod((1,0,a,()),(1,0,b,()),(0,),f,ca*cb)
    A,Bm=(1,1,(),((0,1),)),(1,1,(),((1,1),))
    for X,cx in ((A,1),(Bm,-1)):
        for Y,cy in ((A,1),(Bm,-1)): prod(X,Y,(),n_,cx*cy)
    return f,n_
mm=int(sys.argv[1]); f,n_=base(); df,dn=lamder(f),lamder(n_)
K,fv,nv,bl,N,ni=build(mm); assert len(idx)==N; vec=lambda o:np.array([o.get(k,0.) for k in range(N)])@K
print("levels<=%d: check (lam f)' = 4n mod identities: residual %.1e"%(mm,np.linalg.norm(vec(df)-4*vec(n_))),flush=True)
r,y=solve(vec(n_),vec(dn)/4,bl); print("  beta* =",r if r is not None else "no interior t=%s"%y,"(%.1fs)"%(time.time()-t0),flush=True)
