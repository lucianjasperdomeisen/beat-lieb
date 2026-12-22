# Partial-wave computation of f and |Y G^(1/2)|^2 for a radial potential (module for eta.py and pointwise.py; run directly it tests Lemma 3).
import numpy as np, sys
from numpy.polynomial import legendre as Lg
def gll(n):
    c=np.zeros(n+1); c[n]=1; x=np.concatenate([[-1],np.sort(Lg.legroots(Lg.legder(c)).real),[1]]); w=2/(n*(n+1)*Lg.legval(x,c)**2)
    P=Lg.legval(x,c); D=np.zeros((n+1,n+1))
    for i in range(n+1):
        for j in range(n+1):
            if i!=j: D[i,j]=P[i]/(P[j]*(x[i]-x[j]))
    D[0,0]=-n*(n+1)/4; D[n,n]=n*(n+1)/4; return x,w,D
def mesh(br,n):
    x,w,D=gll(n); N=n*(len(br)-1)+1; r=np.zeros(N); m=np.zeros(N); K=np.zeros((N,N)); Dw=np.zeros((N,N))
    for e in range(len(br)-1):
        h=(br[e+1]-br[e])/2; s=slice(e*n,e*n+n+1); r[s]=br[e]+h*(x+1); m[s]+=h*w; K[s,s]+=(D.T*w)@D/h; Dw[s,s]+=(w[:,None]*D)   # weak d/dr:  int phi_i phi_j'
    i=slice(1,N-1); r,m=r[i],m[i]; q=1/np.sqrt(m); return r,(q[:,None]*K[i,i])*q,(q[:,None]*Dw[i,i])*q
def setup(br,n): return mesh(np.array(br,float),n)
def quant(r,K,D,V,dV,al,E,lam,lmax):
    U=lam*(al*V+E); dU=lam*al*dV; G=[np.linalg.inv(K+np.diag(l*(l+1)/r**2+U)) for l in range(lmax+2)]
    f=0; y=0
    for l in range(lmax+1):
        A=G[l]@(dU[:,None]*G[l+1]); f+=2*(l+1)*np.sum(A*A)
        # u=r psi:  (d/dr - l/r)psi -> (d/dr-(l+1)/r)u ;  (d/dr+(l+1)/r)psi -> (d/dr + l/r)u
        X=(l+1)/(2*l+1)*G[l+1]@(D-np.diag((l+1)/r))
        if l>0: X=X+l/(2*l+1)*G[l-1]@(D+np.diag(l/r))
        Y=-G[l]@(dU[:,None]*X); y+=(2*l+1)*np.sum((Y@G[l])*Y)
    return f,y
if __name__=="__main__":
    pots={"gauss":(lambda r:np.exp(-r*r),lambda r:-2*r*np.exp(-r*r)),
          "shell":(lambda r:np.exp(-4*(r-1.5)**2),lambda r:-8*(r-1.5)*np.exp(-4*(r-1.5)**2))}
    name=sys.argv[1]; V,dV=pots[name]
    for (al,E,lmax) in ((3.,1.,14),(12.,.5,18),(40.,2.,24)):
        for n in (10,14):
            r,K,D=setup([0,.5,1,1.5,2,2.5,3,4,5.5,8,12],n); h=1e-3
            g=lambda lam:quant(r,K,D,V(r),dV(r),al,E,lam,lmax)
            f0,y0=g(1.); fp=g(1+h)[0]*(1+h); fm=g(1-h)[0]*(1-h); d=(fp-fm)/(2*h)
            print(f"{name} alpha={al} E={E} n={n} lmax={lmax}: lam(lam f)'={d:.8f}  4|YG^1/2|^2={4*y0:.8f}  ratio={d/(4*y0):.6f}   f={f0:.6f}",flush=True)
