# LP with Lieb's bounds, without (mode none) and with (mode cm) first-order monotonicity R>=0: no gain. Mode cm2 adds the unproved conjecture S_0 and gives 6.02.
# Positivity is enforced for all kappa, including the coefficient at infinity.   python -B lp_first_order.py cm 1000
import sys, time, numpy as np
from scipy.optimize import linprog
from scipy.special import exp1
def U(x):                                       # e^x E1(x)
    x=np.asarray(x,float); small=np.exp(np.minimum(x,40))*exp1(np.minimum(x,40)); X=np.maximum(x,40.); s=0; t=1/X
    for n in range(12): s=s+t; t=-t*(n+1)/X
    return np.where(x<40,small,s)
phi_e=lambda a,k:1/k-a*U(a*k)                   # e^{ak} phi_a(k), Lieb's function
mode=sys.argv[1]; amax=float(sys.argv[2]); t0=time.time()
ks=np.concatenate([np.geomspace(1e-3,.2,25),np.linspace(.21,1,60),np.linspace(1.0000001,8,200),np.geomspace(8,300*amax,420)])
def L0(x): return np.where(x<1e-2,x*x*(.5-x/3+x*x/4-x**3/5+x**4/6),x-np.log1p(x))
T1=lambda x:np.where(x<1e-2,x*x*(.25-.5*x+.625*x*x-.7*x**3),x*x/(1+x)-1.5*L0(x))
T2=lambda x:np.where(x<1e-2,x*x*(.375-1.25*x+(2+3/16)*x*x),-x**3/(1+x)**2+.75*L0(x))
cols=[];cost=[];tag=[];inf=[]
als=np.geomspace(.05,amax,int(26*np.log10(amax/.05)))
for a in np.linspace(.05,1.2,47): cols.append(np.exp(-np.minimum(a*ks,700))*phi_e(a,ks)*(a*ks<700)); cost.append(np.sqrt(np.pi/a)); tag.append(('Lieb',a)); inf.append(0)
for al in als: cols.append(L0(al/ks)/al**1.5); cost.append(np.pi); tag.append(('E',al)); inf.append(.5*al**.5)
if mode in('cm','cm2'):
    for al in als: cols.append(-T1(al/ks)/al**1.5); cost.append(0); tag.append(('T1',al)); inf.append(-.25*al**.5)
if mode=='cm2':
    for al in als: cols.append(-T2(al/ks)/al**1.5); cost.append(0); tag.append(('T2',al)); inf.append(-.375*al**.5)
M=np.array(cols).T; M=np.vstack([M,np.array(inf)[None,:]]); rhs=np.concatenate([(ks<=1)*1.0,[0]])
rn=np.abs(M).max(1); cn=np.abs(M/rn[:,None]).max(0)
r=linprog(np.array(cost)/cn,A_ub=-(M/rn[:,None])/cn,b_ub=-rhs/rn,bounds=(0,None),method='highs',options=dict(time_limit=20))
print(f"{mode} alpha_max={amax:g}: status {r.status} value {r.fun}  ({time.time()-t0:.1f}s)")
if r.x is not None and len(sys.argv)>3:
    for t,x in zip(tag,r.x/cn):
        if x>1e-7: print('   ',t[0],float(t[1]),float(x))
