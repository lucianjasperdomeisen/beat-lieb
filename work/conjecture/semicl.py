# Semiclassical test of S_0 pointwise in E: a negative slack means that no simple sum of two squares exists.
import numpy as np
from scipy.optimize import minimize
def slack(z):
    a,s=z; b=1/60-2*a/3
    if a<0 or b<=1e-9: return -1
    r=(-7/180+5/3*a*s+21/4*a)/(2*b); return 7/320-4.5*(a*s+1.75*a)-2/3*a*s*s-b*r*r
best=max(((slack((a,s)),a,s) for a in np.linspace(0,.0249,250) for s in np.linspace(-6,6,481)))
m=minimize(lambda z:-slack(z),best[1:],method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-14)); print("semiclassical slack for pointwise c=0: %.6e at a=%.5f s=%.4f"%(-m.fun,*m.x))
