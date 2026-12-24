# Numerical tests for d = 4 (numpy).   python -B test_dim4.py
# (1) trace bound and counting on the family on S^4 (stereographic potential), without a field
# (2) lower bounds with a field: V = (mu - w^2|x|^2)_+ in a constant field of rank 4
import numpy as np
beta=16500113199971/4e12; L=1/(32*np.pi**2)
l=np.arange(0,400.); kap=(l+1)*(l+2); m=(2*l+3)*kap/6; I=8*np.pi**2/3                    # c=1: int V^2 = 8 pi^2/3, V = 4c/(1+|x|^2)^2, kappa = (l+1)(l+2)/c
c=np.geomspace(.2,2000,4000); ex=np.array([np.sum(m*np.exp(2*(1-kap/x))) for x in c])/(c*c*I*L); co=np.array([np.sum(m*(kap<x*(1-1e-12))) for x in c])/(c*c*I*L)
print("S^4 family: sup sum e^{2(1-k)} = %.4f L_cl, sup N = %.4f L_cl, bound %.4f"%(ex.max(),co.max(),beta)); assert ex.max()<beta and co.max()<beta
# field b in both planes. One plane: (p-A)^2 + w^2 r^2 = p^2 + (w^2+b^2/4) r^2 - b l has the levels 2 Om (k+1) - b l, l = -k, -k+2, ..., k
best=0
for w in (1.,):
    for b in (0.,.5,1,2,4,8,16):
        Om=np.sqrt(w*w+b*b/4); n=np.arange(0,80)
        lev=np.array([2*Om*(k+1)-b*(k-2*j) for k in n for j in range(k+1)]); lev=np.sort(lev)[:900]; two=np.sort((lev[:,None]+lev[None,:]).ravel()); mmax=lev[-1]+lev[0]; mu=np.geomspace(two[0]*1.0001,mmax,400)
        N=np.searchsorted(two,mu); I2=2*np.pi**2*(mu**4/w**4)*(1/4-2/6+1/8)                    # int (mu-w^2r^2)^2 r^3 dr
        r=(N/(I2*L)).max(); best=max(best,r); assert r<beta
print("oscillator in a rank 4 constant field: largest lower bound for N_A/(L int V^2) = %.4f < %.4f"%(best,beta)); print("ALL TESTS PASSED")
