# Quadratic order in V: best ratio reachable by certificates of low degree, against the exact ratio.
import numpy as np
from scipy.optimize import linprog
def best(k,deg,M):
    # unknown F = sum_{j<=deg, m+n=M} c_{jm} t^j /(a^m b^(M-m)),  maximise rho s.t. density>=0 on grid (s=1)
    t=np.concatenate([np.tan(np.linspace(-1.5607,1.5607,1201))]); a=t*t+1; b=(t+k)**2+1; cols=[]
    for m in range(0,M+1):
        n=M-m
        for j in range(deg+1):
            if j<2*M-1: cols.append(j*t**(j-1.)*(j>0)/(a**m*b**n) if j else 0*t); cols[-1]=cols[-1]-t**j*(m*2*t/a+n*2*(t+k)/b)/(a**m*b**n)
    w=(a*b)**2.0; A=np.array(cols).T*w[:,None]; f0=.5*(4*t*t/(a**3*b*b)+4*(t+k)**2/(b**3*a*a))*w; g=np.ones_like(t)
    s=np.abs(A).max(0); r=linprog(np.r_[np.zeros(A.shape[1]),-1],A_ub=np.c_[-A/s,g],b_ub=f0,bounds=[(None,None)]*A.shape[1]+[(None,None)],method='highs'); return -r.fun if r.status==0 else None
def exact(k):
    t=np.tan(np.linspace(-1.5707,1.5707,400001)); w=1+t*t; a=t*t+1; b=(t+k)**2+1; return 4*np.sum(w*t*t/(a**3*b*b))/np.sum(w/(a*a*b*b))
for k in (.3,1.,2.,4.): print("k=%.1f exact ratio %.4f"%(k,exact(k)),[(deg,M,None if best(k,deg,M) is None else round(best(k,deg,M),4)) for deg,M in ((1,4),(3,5),(5,6))],flush=True)
