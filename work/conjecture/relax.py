# Search of ../search/solve.py with only the rows that contain at most NV letters V: the quadratic level already blocks small c.   python -B relax.py 0.4,0.2,0 2
import sys; c_list=[float(z) for z in sys.argv[1].split(',')]; nv=int(sys.argv[2]); sys.argv=['x','9']
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','search'))
import solve as Mm, numpy as np
S=Mm.S; keep=[n for w,n in S.rows.items() if sum(1 for t,_ in w if t[0]=='V')<=nv]
def mat(L): return S.mat(L)[keep]
Mi=mat(S.ids); Mi=Mi[:,np.abs(Mi).sum(0)>0]; U,s,_=np.linalg.svd(Mi,full_matrices=True); N=U[:,np.sum(s>1e-9*s[0]):]
S.Aq=N.T@mat(S.cols); S.b0=N.T@mat([S.S0])[:,0]; S.b1=N.T@mat([S.w1])[:,0]
_,s,Vt=np.linalg.svd(S.Aq); Nu=Vt[np.sum(s>1e-9*s[0]):].T; S.piv=np.linalg.pinv(S.Aq,rcond=1e-10); S.F=np.array([S.fullm(Nu[:,k]) for k in range(Nu.shape[1])])
for c in c_list:
    ta,X,Z,r,mu=Mm.solve(c,1e-9); print("rows with <=%d V's: %d, free %d, c=%g tau*=%.3e res %.0e"%(nv,len(keep),len(S.F),c,ta,r),flush=True)
