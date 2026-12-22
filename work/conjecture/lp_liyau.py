# LP from Theorem 2, without and with Li-Yau columns: they gain only 0.002 L_cl.   python -B lp_liyau.py 1000   and   python -B lp_liyau.py 1000 LY
import sys, numpy as np
from scipy.optimize import linprog
N=float(sys.argv[1]); al=np.unique(np.concatenate([np.geomspace(1.5,N,300),np.linspace(3.5,6,40),np.geomspace(40,120,60)])); 
ks=np.unique(np.concatenate([np.linspace(.02,1,40),np.linspace(1.001,60,900),np.geomspace(60,3000*N,900)]))
cols=[np.sqrt(N)/(ks+N)]+[np.sqrt(a)*(a-ks)/(ks+a)**2 for a in al]; cost=[1.5*np.pi]+[0]*len(al); inf=[np.sqrt(N)]+[-np.sqrt(a) for a in al]; tag=['A']+[('b',a) for a in al]
if len(sys.argv)>2:
    for A in np.linspace(.02,.8,40):
        for z in np.concatenate([np.linspace(.6,3,49),np.linspace(3.2,30,40)]): cols.append(ks*((5/3)*z-ks)*np.exp(-A*ks)); cost.append(2/3*z**2.5*8/np.sqrt(3)); inf.append(0.); tag.append(('LY',A,z))
M=np.array(cols).T*(1+ks)[:,None]; A_=np.vstack([M,inf]); b=np.concatenate([np.where(ks<=1,ks,0)*(1+ks),[0]]); s=np.abs(A_).max(1)
r=linprog(cost,A_ub=-A_/s[:,None],b_ub=-b/s,bounds=(0,None),method='highs'); print("N",N,"LY" if len(sys.argv)>2 else "  ","%.5f"%r.fun,[(t if t=='A' else (t[0],)+tuple(round(float(q),3) for q in t[1:]),round(float(x),4)) for t,x in zip(tag,r.x) if x>1e-6][:14])
