# Independent rigorous check of the inequalities of one variable with FLINT ball arithmetic.  y = 1/kappa.
# With u = 1/(1+x):  theta x = x,  theta ln(1+x) = 1-u,  theta u^k = -k u^k + k u^(k+1).  So q(theta) g = a x + b + sum c_k u^k + l ln(1+x) with exact fractions.
# Near x = 0 the power series sum a_j q(j) x^j is used, with a bound for the tail.  Ranges on intervals: Taylor polynomial of order 2 at the midpoint.
import json, sys, time
from fractions import Fraction as Fr
from flint import arb, arb_series, fmpq, ctx
ctx.prec=200; ctx.cap=3
R=sys.argv[1]; qf=lambda a:arb(fmpq(Fr(a).numerator,Fr(a).denominator)); qpol=lambda q,j:sum(Fr(c)*j**k for k,c in enumerate(q))
def theta(f):
    a,b,c,l=f; o=[Fr(0)]*(len(c)+1)
    for k,x in enumerate(c,1): o[k-1]-=k*x; o[k]+=k*x
    o[0]-=l; return a,l,o,Fr(0)
G=(Fr(1),Fr(1),[Fr(-1)],Fr(-2)); RHO=(Fr(-1,2),Fr(-1),[Fr(1)],Fr(3,2))      # g = 1+x-u-2 ln(1+x);  rho = x^2/(1+x)-3/2(x-ln(1+x)) = -x/2-1+u+3/2 ln(1+x)
class Term:
    def __init__(s,q,al,c,kind):
        s.q=[Fr(x) for x in q]; s.al,s.c,s.kind=Fr(al),Fr(c),kind; f=G if kind=='g' else RHO; A=B=L=Fr(0); C=[Fr(0)]*9
        for p in s.q:
            A+=p*f[0]; B+=p*f[1]; L+=p*f[3]
            for k,x in enumerate(f[2]): C[k]+=p*x
            f=theta(f)
        s.A,s.B,s.C,s.L=qf(A),qf(B),[qf(x) for x in C],qf(L); s.slope=s.c*s.al*A
    def direct(s,y):
        x=qf(s.al)*y; w=1+x; u=1/w; r=0*x
        for c in reversed(s.C): r=(r+c)*u
        return qf(s.c)*(s.A*x+s.B+r+s.L*w.log())
    def a(s,j): return (-1)**(j+1)*(1-Fr(2,j)) if s.kind=='g' else (-1)**j*(1-Fr(3,2*j))
    def series(s,y,m,J=50):                                        # c (q(theta)g)(al y)/y^m for al y <= 1/4
        x=qf(s.al)*y; top=.2600001; assert float(x[0].upper())<.26; r=0*x
        for j in range(J,m-1,-1): r=r*x+qf(s.a(j)*qpol(s.q,j))
        t=sum(abs(float(qpol(s.q,j)))*top**(j-m)*j**2 for j in range(J+1,J+150))*1.01+1e-60; e=arb(0,t); return qf(s.c)*qf(s.al)**m*(r+arb_series([e,e*qf(s.al)*4,e*qf(s.al)**2*16],3))
def enclose(f,a,b):
    m=(a+b)/2; h=arb(0,(qf((b-a)/2)*arb('1.0000001')+arb(2)**-190).upper()); M=qf(m); f0=f(arb_series([M,1],3)); f2=f(arb_series([M+h,1],3)); return f0[0]+f0[1]*h+f2[2]*h*h
def prove(f,a,b):
    st=[(Fr(a),Fr(b))]; k=0; mn=None
    while st:
        l,r=st.pop(); k+=1; assert k<400000,float(l)
        try: v=enclose(f,l,r)
        except ValueError: v=arb('nan')
        if v>0: q=float(v.lower()); mn=q if mn is None else min(mn,q); continue
        m=(l+r)/2; st+=[(m,r),(l,m)]
        if k%5000==0: assert not f(arb_series([qf(m),1],3))[0]<0,("NEGATIVE at",float(m))
    return k,mn
def run(name,ps,atoms,kind,target,extra=None):
    t0=time.time(); T=[Term(ps[i-1],al,c,kind) for i,al,c in atoms]; m=3 if kind=='g' else 2; sg=1 if kind=='g' else -1; y0=Fr(1,4)/max(t.al for t in T); z=lambda y:0*y
    ex=extra or (lambda y,sc:0*y); lo=lambda y:sum((t.series(y,m) for t in T),z(y))*sg+ex(y,True); full=lambda y:sum((t.direct(y) for t in T),z(y))*sg+ex(y,False); print(name,flush=True)
    k,mn=prove(lo,0,y0); print("   0 <= y <= %.2e: y^-%d F > 0 on %d intervals, minimum %.4g"%(float(y0),m,k,mn),flush=True)
    if target=='exp':
        s=Fr(2) if kind=='g' else Fr(3,2); assert float(s)/float(y0)>400 and mn>1e-6                      # so y^-m exp(s(1-1/y)) < 1e-100 on [0,y0]
        parts=[((y0,Fr(1,10)),None),((Fr(1,10),1),None),((1,16),None),((16,2**12),None),((2**12,2**40),None)]; f=lambda e:lambda y:(full(y)-(qf(s)*(1-1/y)).exp())/y**m; nm="exp(%s(1-1/y))"%s
    else: parts=[((y0,Fr(1,10)),0),((Fr(1,10),1),0),((1,16),1),((16,2**12),1),((2**12,2**40),1)]; f=lambda e:lambda y:(full(y)-e)/y**m; nm="target"
    for (a,b),e in parts: k,mn=prove(f(e),a,b); print("   %.3g <= y <= %.3g: F - %s > 0 on %d intervals (divided by y^%d: >= %.3g)"%(float(a),float(b),nm if e is None else e,k,m,mn),flush=True)
    # y >= Y = 2^40:  F >= S y - K - H ln(1+a y) with a = largest alpha, and the right side increases for y >= H/S.  The target is at most e^s
    S=sum(t.slope for t in T)*sg; Y=arb(2)**40; K=sum((abs(t.B)+sum(abs(x) for x in t.C))*qf(t.c) for t in T); H=sum(abs(t.L)*qf(t.c) for t in T); am=qf(max(t.al for t in T))
    assert S>0 and qf(S)*Y>H and qf(S)*Y-K-H*(1+am*Y).log()>arb(2).exp(); print("   y >= 2^40: F >= %.4f y - %.3g - %.3g ln(1+%s y) > e^2, increasing  (%.0f s)"%(float(S),float(K.mid()),float(H.mid()),max(t.al for t in T),time.time()-t0),flush=True)
load=lambda f:json.load(open(f"{R}/{f}")); q=[load(f'dim4/certs/ineq_4{k}.json')['p'] for k in (1,2,3,4)]
A=load('dim4/certs/onevar_d4.json')['atoms']; B=load('dim4/certs/onevar_d4_count.json')['atoms']; bet=lambda at,ps:sum(Fr(c)*Fr(al)**2*qpol(ps[i-1],2) for i,al,c in at)
print("beta4 =",bet(A,q[:2]),float(bet(A,q[:2]))); print("beta0 =",bet(B,q[2:]),float(bet(B,q[2:])),flush=True); assert bet(A,q[:2])==Fr(16500113199971,4*10**12) and bet(B,q[2:])==Fr(197649938375553,5*10**13)
run("d=4, no field: Phi0 >= 1 for y >= 1, >= 0 for y <= 1",q[2:],B,'g','count'); run("d=4, every field: Phi >= exp(2(1-1/y))",q[:2],A,'g','exp')
M=load('magnetic/certs/onevar_mag.json'); qm=[load(f'magnetic/certs/ineq_m{k}.json')['p'] for k in (1,2)]; n=M['n']; A0=Fr(M['A']); print("d=3: n, A0, s, atoms",n,A0,M['s'],M['atoms'],"  C = A0/(4 pi) =",A0/4,"/ pi"); assert A0/4==Fr(429,1600)
run("d=3, every field: Psi >= exp(3/2(1-1/y))",qm,M['atoms'],'rho','exp',lambda y,sc:(qf(A0*n)/(1+n*n*y) if sc else qf(A0*n)*y*y/(1+n*n*y)))
print("ALL PROVED")
