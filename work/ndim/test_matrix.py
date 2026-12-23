"""Numerical test (floating point, NOT a proof) of Theorem 3 of proof4.tex for matrix-valued V.
Radial 2x2 potentials V(r) >= 0 that do not commute for different r. Prints the minimum over alpha of
p1(theta)R/R, p2(theta)R/R, theta R/R (all should be >= 0) and max P/Weyl (should be <= 1).
The first line is a scalar control. Sums over l >= 40 are extrapolated; without this the control fails.
Usage: test_matrix.py [X], where X = largest alpha/kappa_1 (default 10, about 1 minute)."""
import numpy as np,sys
AM=float(sys.argv[1]) if len(sys.argv)>1 else 10.
from numpy.polynomial import polynomial as Po
p1=[1,-1.01452,-0.01086,0.45596,-0.19161,0.02296,-0.000157]
p2=[-1,-0.0743,5.1667,2.3119,1.1307,-0.0041,-0.0542]
def Q(p):            # p(theta)rho = p0 rho + x Q(t)
    q=np.array([0,.5,-1.]); tot=p[1]*q
    for c in p[2:]:
        q=Po.polyadd(q,Po.polymul([0,1,-1],Po.polyder(q))); tot=Po.polyadd(tot,c*q)
    return tot
def app(p,x):
    t=x/(1+x); return p[0]*(x*x/(1+x)-1.5*(x-np.log1p(x)))+x*Po.polyval(t,Q(p))
def spec(V,edges,L=40,k=24):
    g,w=np.polynomial.legendre.leggauss(k)
    r=np.concatenate([(a+b)/2+(b-a)/2*g for a,b in zip(edges,edges[1:])]); W=np.concatenate([(b-a)/2*w for a,b in zip(edges,edges[1:])])
    M=np.array([V(s) for s in r]); e,U=np.linalg.eigh(M); e=np.clip(e,0,None)
    S=np.einsum('nij,nj,nkj->nik',U,np.sqrt(e),U)
    weyl=(4*np.pi*r**2*W*(e**1.5).sum(1)).sum()/(4*np.pi)
    out=[]; lo=np.minimum.outer(r,r); hi=np.maximum.outer(r,r)
    for l in range(L):
        G=lo*(lo/hi)**l/(2*l+1)*np.sqrt(np.outer(W,W))
        K=np.einsum('nij,nm,mjk->nimk',S,G,S).reshape(2*len(r),-1)
        m=np.linalg.eigvalsh(K); m=m[m>1e-9]; out.append((2*l+1,m))
    return out,weyl
rng=np.random.default_rng(1); al=np.geomspace(.03,AM,40)
def run(name,V,edges):
    sp,wy=spec(V,edges); top=max(m.max() for _,m in sp); a=al/top*1.0
    def R(f):
        T=np.array([[n*f(A*m).sum() for n,m in sp] for A in a])      # alpha x l
        l=np.arange(T.shape[1])+.5; k=slice(-12,None)
        B=np.stack([l[k]**-2.,l[k]**-4.,l[k]**-6.],1); c=np.linalg.lstsq(B,T[:,k].T,rcond=None)[0]
        L=T.shape[1]; far=np.arange(L,200000)+.5
        return T.sum(1)+c.T@np.array([(far**-q).sum() for q in (2.,4.,6.)])
    R0=R(lambda x:x*x/(1+x)-1.5*(x-np.log1p(x)))
    r=[(R(lambda x:app(p,x))/R0).min() for p in (p1,p2,[0,1.])]
    P=R(lambda x:x*x/(1+x))/a**1.5
    print(f"{name:26s} min p1 {r[0]:+.5f}  p2 {r[1]:+.5f}  thetaR {r[2]:+.5f}  max P/Weyl {P.max()/wy:.4f}")
def rot(f,om): 
    def V(r):
        c,s=np.cos(om*r),np.sin(om*r); return f(r)*np.array([[c*c,c*s],[c*s,s*s]])
    return V
ed=np.linspace(0,1,17)
run("scalar x 1 ball",lambda r:np.eye(2),ed)
for om in (1,3,10,30): run(f"rotating rank one om={om}",rot(lambda r:1.,om),ed)
for om in (3,10): run(f"rot 1/r^2 shell om={om}",(lambda om:lambda r:rot(lambda r:1/r**2,0)(r) if om==0 else (lambda c,s:np.array([[c*c,c*s],[c*s,s*s]])/r**2)(np.cos(om*np.log(r)),np.sin(om*np.log(r))))(om),np.geomspace(1,100,25))
for k in range(8):
    A=rng.normal(size=(16,2,2))*np.exp(rng.normal(size=(16,1,1)))
    run(f"random steps {k}",lambda r,A=A:(lambda B:B@B.T)(A[min(int(r*16),15)]),ed)
