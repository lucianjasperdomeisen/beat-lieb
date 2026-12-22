# LP value of the CLR constant (units L_cl) if S_c were true.  c=0.5 is Theorem 2.   python -B lp_conjecture.py 0.5 0.25 0.1 0
import sys, numpy as np
from scipy.optimize import linprog
from scipy.special import exp1
def U(x):                                       # e^x E1(x)
    x=np.asarray(x,float); small=np.exp(np.minimum(x,40))*exp1(np.minimum(x,40)); X=np.maximum(x,40.); s=0; t=1/X
    for n in range(12): s=s+t; t=-t*(n+1)/X
    return np.where(x<40,small,s)
phi_e=lambda a,k:1/k-a*U(a*k)                   # e^{ak} phi_a(k), Lieb's function
amax=1000.
ks=np.concatenate([np.geomspace(1e-3,.2,25),np.linspace(.21,1,60),np.linspace(1.0000001,8,200),np.geomspace(8,300*amax,400)])
def L0(x): return np.where(x<1e-2,x*x*(.5-x/3+x*x/4-x**3/5+x**4/6),x-np.log1p(x))
T1=lambda x:np.where(x<1e-2,x*x*(.25-.5*x+.625*x*x-.7*x**3),x*x/(1+x)-1.5*L0(x))
T2=lambda x:np.where(x<1e-2,x*x*(.375-1.25*x+(2+3/16)*x*x),-x**3/(1+x)**2+.75*L0(x))
als=np.geomspace(.05,amax,120); out=[]
for c in [float(s) for s in sys.argv[1:]]:
    cols=[];cost=[];inf=[]
    for a in np.linspace(.05,1.2,93): cols.append(np.exp(-np.minimum(a*ks,700))*phi_e(a,ks)*(a*ks<700)); cost.append(np.sqrt(np.pi/a)); inf.append(0)
    for al in als: cols.append(L0(al/ks)/al**1.5); cost.append(np.pi); inf.append(.5*al**.5)
    for al in als: cols.append(-T1(al/ks)/al**1.5); cost.append(0); inf.append(-.25*al**.5)
    for al in als: cols.append(-(T2(al/ks)+c*T1(al/ks))/al**1.5); cost.append(0); inf.append(-(.375+c*.25)*al**.5)
    M=np.vstack([np.array(cols).T,np.array(inf)[None,:]]); rhs=np.concatenate([(ks<=1)*1.0,[0]]); rn=np.abs(M).max(1); cn=np.abs(M/rn[:,None]).max(0)
    r=linprog(np.array(cost)/cn,A_ub=-(M/rn[:,None])/cn,b_ub=-rhs/rn,bounds=(0,None),method='highs',options=dict(time_limit=8)); out.append((c,round(r.fun,5)))
print("c -> bound:",out)
