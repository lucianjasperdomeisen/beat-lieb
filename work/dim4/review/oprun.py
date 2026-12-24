# Helpers for op4.py.  dump: writes the squares of a certificate for op.cpp.  Rdel: R_4 (with energies above alpha*delta) for the model of op.cpp from the closed formula of proof6, Steps 10-12.
# lhs: q(theta) R_4, the derivatives in ln(alpha) come from values at complex alpha (Cauchy's formula).
import json, sys, subprocess, numpy as np
from fractions import Fraction as Fr
from ffprep import proj
from math import pi, factorial, gamma
def dump(fn,out,scale={}):
    J=json.load(open(fn)); d=J.get('d',3); o=[d,len(J['blocks'])]
    for B in J['blocks']:
        n,M=proj(B['type'],d); sc=scale.get(B['type'],1.); o+=[int(B['form']=='V'),n,B['l'],B['r'] or 0]+[float(x)*sc for r in M for x in r]+[len(B['monomials'])]
        for t,f,e in B['monomials']: o+=[t]+f+[len(e)]+[x for y in e for x in y]
        o.append(len(B['rows']))
        for row in B['rows']: o.append(len(row)); [o.extend((int(i),repr(float(Fr(x))))) for i,x in row.items()]
        Z=B['Z']; k=len(Z); o+=[repr(float(Fr(Z[max(i,j)][min(i,j)]))) for i in range(k) for j in range(k)]
    open(out,'w').write(' '.join(map(str,o))); return [float(Fr(x)) for x in J['p']]
def grid(h,hb,amax,cx):
    a=np.arange(-int(amax/h),int(amax/h)+1)*h; b=(np.arange(int(amax/hb)+1)+.5)*hb; return a,b
def Rdel(al,V,D,dl,d,h=.1,amax=9.):
    """1/2 int_{al del}^oo F dE from the closed formula of Steps 10-12 (d=4), al may be complex.  D: N x 2 momenta"""
    N=len(V); cx=1 if N==2 else 2; e=al*dl; perp=d-cx; sph=2*pi**(perp/2)/gamma(perp/2)
    # second order: al^2 (1/2) sum |V_ab|^2 k^2 (1/16pi^2) int t(1-t)/(t(1-t)k^2+e) dt
    x,w=np.polynomial.legendre.leggauss(200); t=(x+1)/2; w=w/2; s2=0
    for a in range(N):
        for b in range(N):
            k2=((D[a]-D[b])**2).sum()
            if a!=b: s2+=.5*V[a,b]**2*k2/(16*pi**2)*(w*t*(1-t)/(t*(1-t)*k2+e)).sum()
    c=.7*np.sqrt(abs(e)+.3); a,b=grid(h,h,amax,cx); P1=c*np.sinh(a); W1=h*c*np.cosh(a); rho=c*np.sinh(b); Wr=h*c*np.cosh(b)*sph*rho**(perp-1)/(2*pi)**d
    if cx==1: p1,r=np.meshgrid(P1,rho,indexing='ij'); W=(W1[:,None]*Wr[None]).ravel(); pts=np.stack([p1.ravel(),0*p1.ravel(),r.ravel()],1)
    else: p1,p2,r=np.meshgrid(P1,P1,rho,indexing='ij'); W=(W1[:,None,None]*W1[None,:,None]*Wr[None,None]).ravel(); pts=np.stack([p1.ravel(),p2.ravel(),r.ravel()],1)
    lam,Q=np.linalg.eigh(V); v=(Q*np.sqrt(np.maximum(lam,0)))@Q.T; tot=0
    for i in range(0,len(W),200000):
        q=pts[i:i+200000]; k2=((q[:,None,:2]+D[None])**2).sum(2)+q[:,2:]**2; g=1/(k2+e); K=np.einsum('ab,nb,bc->nac',v,g,v); K2=np.einsum('ab,nb,bc->nac',v,g*g,v); x_,S=np.linalg.eig(al*K); Si=np.linalg.inv(S)
        f=lambda y:np.where(abs(y)<1e-2,y**3*(1/3-y/2+3*y*y/5-2*y**3/3+5*y**4/7-3*y**5/4),y**3/(1+y)-2*(np.log(1+y+0j)-y+y*y/2))    # x^3/(1+x)-2h(x) = g(x)
        B=f(x_).sum(1)-e*al*np.einsum('nab,nb,nbc,nca->n',S,x_**2/(1+x_),Si,K2)      # E al^3 tr K^2/(1+al K) v G0^2 v
        tot+=(W[i:i+200000]*B).sum()
    return al**2*s2-tot
def lhs(q,al,V,D,dl,d,**kw):
    n=24; r=.7; z=r*np.exp(2j*pi*np.arange(n)/n); half=[Rdel(al*np.exp(s),V,D,dl,d,**kw) for s in z[:n//2+1]]; f=np.array(half+[np.conj(half[n-k]) for k in range(n//2+1,n)]); c=np.fft.fft(f)/n
    return [sum(p*factorial(k)*c[k].real/r**k for k,p in enumerate(P)) for P in q]
