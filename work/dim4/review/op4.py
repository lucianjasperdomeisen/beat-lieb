# Numerical test of the analysis in proof6 with real operators, d = 4 (floating point, not a proof).  Model: N plane waves p+D_a coupled by a positive N x N matrix V, traces are integrals over p.
# For each certificate: q(theta) R_4 from Steps 10-12 must be equal to the integral of the squares over ln E.  All parts of the proof enter: tau_E, gauge identities, Euler terms, limits, formula (c).
#    python3 op4.py WORKDIR 2 .5 .25 .25 22 11 6 0        (step in ln E, two steps in p, range of ln E, range in p, shift of the grid)
from oprun import *
R=sys.argv[1]; fs=[f"{R}/dim4/certs/ineq_4{k}.json" for k in (1,2,3,4)]; q=[dump(f,f"b4{i+1}.txt") for i,f in enumerate(fs)]; N=int(sys.argv[2])
if N==2: V=np.array([[1.1,.7],[.7,.9]])*3; D=np.array([[.5,0],[-.5,0]]); al,dl=1.3,.2; args=sys.argv[3:10] or ['.4','.2','.2','24','12','7','0']
else: V=np.array([[1.2,.5,-.4],[.5,.9,.3],[-.4,.3,1.0]])*2.5; D=np.array([[.6,.1],[-.5,.3],[.05,-.55]]); al,dl=1.2,.3; args=sys.argv[3:10]
print("V eigenvalues",np.linalg.eigvalsh(V)); open('model.txt','w').write(' '.join(map(str,[N,al,dl]+V.ravel().tolist()+D[:,0].tolist()+D[:,1].tolist())))
kw=dict(h=.1,amax=10.) if N==2 else dict(h=.25,amax=9.)
print("1/2 int F dE, formula of Steps 10-12: %.10f"%Rdel(al,V,D,dl,4,**kw).real,flush=True); L=lhs(q,al,V,D,dl,4,**kw)
for i in range(4):
    o=subprocess.run(['./op',f'b4{i+1}.txt','model.txt']+args,capture_output=True,text=True); a,b=map(float,o.stdout.split()); print("q%d(theta)R: formula %.8f   squares of the certificate %.8f   ratio-1 = %.1e    (1/2 int F dE direct %.10f)  %s"%(i+1,L[i],a,a/L[i]-1,b,o.stderr.strip()),flush=True)
