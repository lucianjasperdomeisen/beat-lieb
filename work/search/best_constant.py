# LP for the best constant obtainable from Theorem 2 of proof.tex:  python -B best_constant.py 10000
import sys, numpy as np, time
from scipy.optimize import linprog
N=float(sys.argv[1]); t0=time.time()
al=np.geomspace(1.5,N,220); ks=np.concatenate([np.linspace(.02,1,25),np.linspace(1.01,20,150),np.geomspace(20,3000*N,350)])
def solve(al,ks):
    M=np.array([1/(ks+N)*np.sqrt(N)]+[np.sqrt(a)*(a-ks)/(ks+a)**2 for a in al]).T*(1+ks)[:,None]; inf=np.array([np.sqrt(N)]+[-np.sqrt(a) for a in al])
    A=np.vstack([M,inf]); b=np.concatenate([np.where(ks<=1,ks,0)*(1+ks),[0]]); rn=np.abs(A).max(1)
    return linprog([1.5*np.pi]+[0]*len(al),A_ub=-A/rn[:,None],b_ub=-b/rn,bounds=(0,None),method='highs')
for it in range(7):
    r=solve(al,ks); x=r.x; act=[k for k in range(len(al)) if x[1+k]>1e-9]
    fine=np.concatenate([np.linspace(.001,1,400),np.geomspace(1.0001,3000*N,60000)])
    val=x[0]*np.sqrt(N)/(fine+N)+sum(x[1+k]*np.sqrt(al[k])*(al[k]-fine)/(fine+al[k])**2 for k in act)-np.where(fine<=1,fine,0)
    v=val*(1+fine); loc=[i for i in range(1,len(v)-1) if v[i]<=v[i-1] and v[i]<=v[i+1] and v[i]<1e-3]
    ks=np.unique(np.concatenate([ks,fine[loc]])); w=np.log(al[1]/al[0])/(4**it)
    al=np.unique(np.concatenate([al]+[al[k]*np.exp(np.linspace(-w,w,9)) for k in act])); al=al[al<=N*(1+1e-12)]
    if time.time()-t0>35: break
print("N=%g value %.7f  min violation %.1e"%(N,r.fun,v.min()),"A=%.6f"%x[0],[(round(float(al0),4),round(float(x0),5)) for al0,x0 in zip(np.array(al)[:0],[])] ,flush=True)
M=[(float(a),float(b)) for a,b in zip([*np.array(sorted(set())),*[]],[])]
al2=al; r=solve(al2,ks); print("   refined %.7f"%r.fun,"A=%.7f"%r.x[0],[(round(float(a),4),round(float(b),6)) for a,b in zip(al2,r.x[1:]) if b>1e-7],"contacts",[round(float(k),3) for k,s in zip(np.concatenate([ks,[np.inf]]),r.slack) if s<1e-11 and k>=1][:12],"%.1fs"%(time.time()-t0))
