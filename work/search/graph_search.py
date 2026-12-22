# Pointwise inequality 4|YG^{1/2}|^2 >= rho*f : best rho provable by sums of squares in the algebra of G and D_i only.
# trace words with m G's and 2m-2 D's  <->  multigraphs with m-1 edges on m cyclic slots.  Dual SDP: linear functionals l on words,
# l(identities)=0, l(f)=1, l(X X^T)>=0 for localised X (sum of coefficients 0);  rho* = min 4 l(n).
import sys, itertools, numpy as np, time
from functools import lru_cache
t0=time.time()
@lru_cache(None)
def canon(m,E):
    return (m,min(tuple(sorted(tuple(sorted(((f*u+r)%m,(f*v+r)%m))) for u,v in E)) for r in range(m) for f in (1,-1)))
def W(m,E): return canon(m,tuple(sorted(tuple(sorted(e)) for e in E)))
idx={}
def I(w): return idx.setdefault(w,len(idx))
class Vec(dict):
    def ad(s,w,c): s[I(w)]=s.get(I(w),0)+c
# monomial = (q, half, free slots tuple, edges tuple)
def prod(X,Y,perm,out,c,weight=None):
    q,h,fx,ex=X; _,_,fy,ey=Y; M=2*q+(1 if h else 0); mx=lambda s:s
    if weight=='T': M+=1                      # X G D_k D_k G Y^T
    vx=lambda s:s%M; vy=lambda s:(M-s)%M; E=[(vx(a),vx(b)) for a,b in ex]+[(vy(a),vy(b)) for a,b in ey]+[(vx(fx[k]),vy(fy[perm[k]])) for k in range(len(fx))]
    if weight=='T': E.append((q+1,q+1))
    out.ad(W(M,E),c*(1 if h else -1))
def contract(X,a,b): q,h,f,e=X; return (q,h,tuple(f[k] for k in range(len(f)) if k not in (a,b)),e+((f[a],f[b]),))
def sgn(p): return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def gram(kind,X,Y,w=None):
    o=Vec(); r=len(X[2])
    if kind in('0','1'): prod(X,Y,tuple(range(r)),o,1.,w)
    elif kind=='ST': prod(X,Y,(0,1),o,.5,w); prod(X,Y,(1,0),o,.5,w); prod(contract(X,0,1),contract(Y,0,1),(),o,-1/3,w)
    elif kind=='A2': prod(X,Y,(0,1),o,.5,w); prod(X,Y,(1,0),o,-.5,w)
    elif kind=='S3':
        for p in itertools.permutations(range(3)): prod(X,Y,p,o,1/6)
        for a in ((0,1),(0,2),(1,2)):
            for b in ((0,1),(0,2),(1,2)): prod(contract(X,*a),contract(Y,*b),(0,),o,-.6/9)
    elif kind=='A3':
        for p in itertools.permutations(range(3)): prod(X,Y,p,o,sgn(p)/6)
    elif kind=='M3':                          # l=2 part of B_il=1/2 eps_ljk X_ijk
        for c in (.125,.125): prod(X,Y,(0,1,2),o,c); prod(X,Y,(0,2,1),o,-c)
        for a,b,s in (((0,1),(0,1),-1),((0,2),(0,1),1),((0,1),(0,2),1),((0,2),(0,2),-1)): prod(contract(X,*a),contract(Y,*b),(0,),o,.125*s)
        for p in itertools.permutations(range(3)): prod(X,Y,p,o,-sgn(p)/12)
    return o
def edges(n,k): return list(itertools.combinations_with_replacement(list(itertools.combinations_with_replacement(range(n),2)),k))
def monos(q,h,kind,ne):
    S=range(q+1); E=edges(q+1,ne)
    if kind=='0': F=[()]
    elif kind=='1': F=[(s,) for s in S]
    elif kind=='ST': F=list(itertools.combinations_with_replacement(S,2))
    elif kind=='A2': F=list(itertools.combinations(S,2))
    elif kind=='S3': F=list(itertools.combinations_with_replacement(S,3))
    elif kind=='A3': F=list(itertools.combinations(S,3))
    elif kind=='M3': F=[(i,j,k) for i in S for j,k in itertools.combinations(S,2)]; F=[f for f in F if not (f[1]<f[2]<f[0])]
    return [(q,h,f,e) for f in F for e in E], kind in('0','1','ST','S3')
def xident(m):                                 # sum_j tr[x_j,W_j], W_j: m G's cyclic slots 0..m-1 (G number k sits between slot k and k+1), j at slot 0, m-1 edges
    out=[]
    for E in edges(m,m-1):
        o=Vec()
        for g in range(m):                     # insert new slot after slot g
            sh=lambda s:s if s<=g else s+1
            o.ad(W(m+1,[(sh(a),sh(b)) for a,b in E]+[(0,g+1)]),-2.)
        o.ad(W(m,list(E)),-3.)
        for n,(a,b) in enumerate(E):
            R=[e for k,e in enumerate(E) if k!=n]
            o.ad(W(m,R+[(b,0)]),-1.); o.ad(W(m,R+[(a,0)]),-1.)
        out.append(o)
    return [Vec({k:out[n].get(k,0)-out[0].get(k,0) for k in set(out[n])|set(out[0])}) for n in range(1,len(out))]
def build(mmax,skip=()):
    bl=[(1,0,'1',0),(1,1,'ST',0),(1,1,'A2',0),(1,1,'0',1)]
    if mmax>=4: bl+=[(2,0,'1',1),(2,0,'S3',0),(2,0,'M3',0),(2,0,'A3',0),(1,'P','ST',0),(1,'P','A2',0),(1,'P','0',1)]
    if mmax>=5: bl+=[(2,1,'0',2),(2,1,'ST',1),(2,1,'A2',1)]
    B=[]
    for q,h,kind,ne in bl:
        if (q,h,kind) in skip: continue
        L,loc=monos(q,1 if h=='P' else h,kind,ne); n=len(L); G=[[None]*n for _ in L]
        for a in range(n):
            for b in range(a,n):
                if h=='P':
                    o=gram(kind,L[a],L[b])
                    for k,c in gram(kind,L[a],L[b],'T').items(): o[k]=o.get(k,0)+c        # G + G D_k D_k G = G - GTG = GUG >= 0
                else: o=gram(kind,L[a],L[b])
                G[a][b]=G[b][a]=o
        P=np.linalg.svd(np.ones((1,n)))[2][1:].T if loc else np.eye(n); B.append(((q,h,kind),L,G,P))
    ids=[o for m in range(2,mmax) for o in xident(m)]
    f=Vec(); prod((1,0,(0,),()),(1,0,(0,),()),(0,),f,1.); prod((1,0,(1,),()),(1,0,(1,),()),(0,),f,1.); prod((1,0,(0,),()),(1,0,(1,),()),(0,),f,-1.); prod((1,0,(1,),()),(1,0,(0,),()),(0,),f,-1.)
    n_=Vec(); A,Bm=(1,1,(),((0,1),)),(1,1,(),((1,1),))
    for X,cx in ((A,1),(Bm,-1)):
        for Y,cy in ((A,1),(Bm,-1)): prod(X,Y,(),n_,cx*cy)
    N=len(idx); vec=lambda o:np.array([o.get(k,0.) for k in range(N)])
    Id=np.array([vec(o) for o in ids]).T; U,s,_=np.linalg.svd(Id,full_matrices=True); K=U[:,np.sum(s>1e-9*s[0]):]     # functionals l = K z
    blocks=[]
    for name,L,G,P in B:
        T=np.array([[vec(o) for o in row] for row in G]); blocks.append((name,np.einsum('ab,acn,cd,nk->kbd',P,T,P,K,optimize=True)))
    return K,vec(f)@K,vec(n_)@K,blocks,N,Id.shape[1]
def solve(fv,nv,blocks,verbose=True,mu_end=1e-8):
    # variables z with f.z=1; phase I: max t with M_b(z)>=t I ; phase II: min 4 n.z
    q=len(fv); z0=fv/(fv@fv); Nf=np.linalg.svd(fv[None,:])[2][1:].T
    # drop directions of z that no block sees
    S=np.concatenate([M.reshape(q,-1) for _,M in blocks],axis=1); S=np.c_[S,nv[:,None]]; u,s,vt=np.linalg.svd(Nf.T@S,full_matrices=False); Nf=Nf@u[:,s>1e-10*s[0]]
    A0=[np.tensordot(z0,M,1) for _,M in blocks]; A=[np.tensordot(Nf.T,M,1) for _,M in blocks]; k=Nf.shape[1]; c=4*nv@Nf; c0=4*nv@z0
    def newton(y,mu,obj,ext):                 # minimise obj.y - mu sum logdet(A0+A.y (- t I))
        for _ in range(60):
            g=obj.copy(); H=np.zeros((len(y),len(y)))
            for a0,a in zip(A0,A):
                m=len(a0); aa=a if not ext else np.concatenate([a,-np.eye(m)[None]]); W_=np.linalg.inv(a0+np.tensordot(y,aa,1)); WA=(W_@aa).reshape(len(y),-1); WAt=np.transpose(W_@aa,(0,2,1)).reshape(len(y),-1)
                g-=mu*np.einsum('kii->k',W_@aa); H+=mu*(WA@WAt.T)
            st=-np.linalg.solve(H+1e-14*np.trace(H)*np.eye(len(y)),g); dec=-g@st; al=1.
            def ok(v): return all(np.linalg.eigvalsh(a0+np.tensordot(v,a if not ext else np.concatenate([a,-np.eye(len(a0))[None]]),1))[0]>0 for a0,a in zip(A0,A))
            while al>1e-12 and not ok(y+al*st): al*=.5
            y=y+al*st
            if dec<1e-7*mu: break
        return y
    t=min(np.linalg.eigvalsh(a0)[0] for a0 in A0)-1; y=np.r_[np.zeros(k),t]; mu=1.
    while mu>1e-7 and y[-1]<=1e-4*0+1e-9: y=newton(y,mu,np.r_[np.zeros(k),-1.],True); mu*=.2
    if y[-1]<=0: return None,y[-1]
    y=y[:-1]; mu=1e-1
    while mu>mu_end: y=newton(y,mu,c,False); mu*=.2
    return c0+c@y,y
if __name__=="__main__":
    mm=int(sys.argv[1]); K,fv,nv,bl,N,ni=build(mm); print("levels<=%d words %d identities %d quotient %d blocks %s (%.1fs)"%(mm,N,ni,K.shape[1],[(b[0],b[1].shape[1]) for b in bl],time.time()-t0),flush=True)
    r,y=solve(fv,nv,bl); print("rho* =",r if r is not None else ("no interior point, t=%s"%y)," -> c=1/2-rho (%.1fs)"%(time.time()-t0),flush=True)
