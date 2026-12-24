"""Writes the Lean data of the two inequalities of one variable with an exponential target:
Mag/OneD3.lean (d = 3, target exp(3/2 (1 - 1/mu)), proof5.tex) and Mag/OneD4.lean (d = 4, exp(2 (1 - 1/mu)), proof6.tex).

    python3 onex_data.py 3|4 [test]

Couplings and multipliers: work/magnetic/certs/onevar_mag.json and work/dim4/certs/onevar_d4.json.
The program looks for centres m, radii d in ln(mu) and bounds e of the exponential, such that the tests of Mag/Cell.lean
hold. Exact fractions, the formulas of V2/OneC.lean, D4/OneC.lean and Mag/Cell.lean. Python standard library only.
Nothing here has to be trusted: Lean checks every number again."""
import json, math, sys
from fractions import Fraction as F
D=int(sys.argv[1]); assert D in (3,4)
from paths import LEAN,WORK
DST=LEAN+'BeatLieb/Mag/'
if D==3:
    J=json.load(open(WORK+'magnetic/certs/onevar_mag.json')); sig=F(3,2)
    P={1:[1000000,-1303500,509200,136300,-66600,650,-66],2:[10000,-11142,27873,28072,-4540,18184,-835]}; SC={1:10**6,2:10**4}
    for i in (1,2):
        q=[F(x) for x in json.load(open(WORK+'magnetic/certs/ineq_m%d.json'%i))['p']]; assert [x*SC[i] for x in q]==P[i]
else:
    J=json.load(open(WORK+'dim4/certs/onevar_d4.json')); sig=F(2)
    P={1:[10000,4704,-34693,42252,-19419,3116],2:[-10000,13667,-12288,44536,-31486,5778]}; SC={1:10**4,2:10**4}
    for i in (1,2):
        q=[F(x) for x in json.load(open(WORK+'dim4/certs/ineq_4%d.json'%i))['p']]; assert [x*SC[i] for x in q]==P[i]
assert F(J['s'])==sig
at=[(k,F(a),F(c)) for k,a,c in J['atoms']]
def ad(l,m):
    if not l: return list(m)
    if not m: return list(l)
    return [l[0]+m[0]]+ad(l[1:],m[1:])
def dv(l): return [] if not l else ad(l[1:],[0]+dv(l[1:]))
def nx(l): d=dv(l); return ad(l,ad([0]+d,[0,0]+[-a for a in d]))
def ql(k):
    if k==0: return []
    q=[0,1,-2] if D==3 else [0,0,1]
    for _ in range(k-1): q=nx(q)
    return q
def LI(P,i):
    if not P: return []
    return ad([P[0]*x for x in ql(i)],LI(P[1:],i+1))
def dF(p,L): return ad([0,p,-2*p] if D==3 else [0,0,p],nx(L))
def trm(l):
    l=list(l)
    while l and l[-1]==0: l.pop()
    return l
def tower(p,L,N):
    T=[L,trm(dF(p,L))]
    for j in range(1,N): T.append(trm(dF(0,T[-1])))
    return T
def pv(l,t):
    r=F(0)
    for c in reversed(l): r=c+t*r
    return r
def av(l,t):
    r=F(0)
    for c in reversed(l): r=abs(c)+t*r
    return r
def shh(l):
    if not l: return []
    s=shh(l[1:]); return ad([l[0]*2**len(l)],ad(s,[0]+s))
def sh1(l):
    if not l: return []
    s=sh1(l[1:]); return ad([l[0]],ad(s,[0]+[-a for a in s]))
def cr(L): return av(shh(L[1:]),F(1))/2**len(L) if D==3 else av(shh(L[2:]),F(1))/2**len(L[2:])
N=8
T={k:tower(P[k][0],trm(LI(P[k],0)),N) for k in P}; p={k:P[k][0] for k in P}
X=[(k,(-c if D==3 else c)/SC[k],a) for k,a,c in at]
if D==3:
    A=F(J['A']); n=J['n']; T['w']=tower(0,[0,2],N); p['w']=0; X=[('w',A/n/n**2,F(n*n))]+X
C={k:F(math.ceil(cr(T[k][N]))) for k in T}
for k in T:
    assert all(L[0]==0 for L in T[k]) and (D==3 or all(L[1]==0 for L in T[k])); print(k,[len(L) for L in T[k]],float(cr(T[k][N])))
if D==4:
    beta=sum(c*a*a*sum(P[k][i]*2**i for i in range(len(P[k]))) for k,c,a in X); print('beta',beta,float(beta))
L2L,L2U=F(6931471803,10**10),F(6931471808,10**10)
def lg(x):
    k=int((1+x).numerator//(1+x).denominator).bit_length()-1
    z=(1+x)/2**k; t=(z-1)/(z+1); r=t*t; s=F(0); q=t
    for i in range(10): s+=q/(2*i+1); q*=r
    e=2*(abs(t)*r**10/(1-r)); return k*L2L+2*s-e,k*L2U+2*s+e
def wQ(x): return x*(x/(1+x)) if D==3 else x*(x/(1+x))**2
def v(x,j,m): k,c,a=x; y=a*m; r=c*(y*pv(T[k][j],y/(1+y))); return r/2 if D==3 else r
def lo(x,m):
    k,c,a=x; y=a*m; r=F(0)
    if p[k]!=0:
        l,u=lg(y); s=c*p[k]>=0
        r=c*p[k]*(wQ(y)-F(3,2)*(y-(l if s else u))) if D==3 else c*p[k]*(y+y/(1+y)-2*(u if s else l))
    return r+v(x,0,m)
# ---------- the exponential
TL=[[1]]
for j in range(N): TL.append([0]+ad(TL[-1],[-a for a in dv(TL[-1])]))
def exle(x,e): return e>0 and (x<=lg(e-1)[0] if e>=1 else x<=-lg(1/e-1)[1])
def exU(x): return (1/(1-x/4))**4
def up(x,b):
    """rational upper bound of exp(x) with b significant bits, tested with exle"""
    y=math.exp(float(x)); k=math.floor(math.log2(y)); q=F(2)**(k-b+1); e=F(math.ceil(F(y)/q))*q
    for _ in range(50):
        if exle(x,e): return e
        e+=q
    raise SystemExit("no bound for exp")
def cell(c0,K,l,m,d,g):
    if not(0<l and 0<m and 0<d<1 and m<=l*(1+d)): return False
    hs=lambda j0: sum(abs(g[j])*d**(j-j0) for j in range(j0,N))
    if m<=l: return 0<=c0 and d*hs(2)+K/d<=g[1]
    b=c0-d**3*hs(3)-K
    return b>=0 and ((g[2]>=0 and g[1]**2<=4*g[2]*b) or abs(g[1])*d+abs(g[2])*d*d<=b)
cache={}
def data(m):
    if m not in cache: cache[m]=(sum(lo(x,m) for x in X),[None]+[sum(v(x,j,m) for x in X)/math.factorial(j) for j in range(1,N)])
    return cache[m]
def Bd(m,d): return sum(abs(c)*C[k]*wQ(a*m/(1-d)) for k,c,a in X)
FN=math.factorial(N-1)
def cex(l,x):
    b,m,d,e=x; c0,g=data(m)
    if b:
        y=sig/m
        if not exle(sig-y,e) or not y*d<4: return False
        return cell(c0-e,(Bd(m,d)+e*(av(TL[N],y/(1-d))*exU(y*d)))*d**N/FN,l,m,d,[None]+[g[j]-e*pv(TL[j],y)/math.factorial(j) for j in range(1,N)])
    return exle(sig-sig/(m*(1+d)),e) and cell(c0-e,Bd(m,d)*d**N/FN,l,m,d,g)
def lowA(r):
    s=0
    for k,c,a in X:
        if D==3: l=T[k][1][1:]; E=ad(l,[0]+[-z for z in l]); s+=c*a*a*E[0]-abs(c)*a*a*(a*r*av(E[1:],a*r))
        else:
            m1=lambda l: ad(l,[0]+[-z for z in l]); E=m1(m1(T[k][1][2:])); s+=c*a**3*E[0]-abs(c)*a**3*(a*r*av(E[1:],a*r))
    return s if D==4 else s/2
def uppA(r):
    s=0
    for k,c,a in X:
        E=sh1(T[k][1]); u=1/(1+a*r); s+=c*a*E[0]-abs(c)*a*(u*av(E[1:],u))
    return s if D==4 else s/2
def rnd(x,b=8):   # below x, b significant bits
    e=math.floor(math.log2(x)); q=F(2)**(e-b+1); return F(math.floor(x/q))*q
def search(l,h,dmax=45,bits=26):
    out=[]
    while l<h:
        ok=False
        for k in range(dmax,0,-1):
            d=F(k,100); m=rnd(l*(1+d))
            if m<=l: continue
            # constant bound first: a power of two with room to spare
            top=float(sig-sig/(m*(1+d)))
            if top<-12:
                c0=data(m)[0]
                if c0>0:
                    e=F(2)**math.floor(math.log2(c0)-10)
                    if math.log(float(e))>top+1e-6 and cex(l,(False,m,d,e)): x=(False,m,d,e); ok=True; break
            if float(sig/m*d)<3.9:
                e=up(sig-sig/m,bits)
                if cex(l,(True,m,d,e)): x=(True,m,d,e); ok=True; break
        if not ok: raise SystemExit("fail at %s"%float(l))
        out.append((l,)+x); l=m*(1+d)
    return out
if __name__=='__main__':
    ES=F(9,2) if D==3 else F(37,5)       # >= e^sigma
    assert exle(sig,ES)
    k=2 if D==3 else 3
    lox=lambda r: ES*math.factorial(2*k)*k*r**k<=lowA(r)*sig**(2*k)
    upx=lambda r: sig*ES<=uppA(r)*r*r
    print("lowA(2^-21)",float(lowA(F(1,2**21))),"uppA(64)",float(uppA(F(64))))
    r0=F(1,2**30)
    assert lox(r0)
    while lox(2*r0): r0*=2
    r1=F(4)
    while not upx(r1): r1*=2; assert r1<2**20
    print("r0=2^%d r1=%s"%(math.log2(r0),r1),"slopes",float(lowA(r0)),float(uppA(r1)))
    f=lambda m: float(data(F(m))[0])-math.exp(float(sig-sig/F(m)))
    print("slack:",[("%.3g"%m,"%.3g"%f(F(m).limit_denominator(10**6))) for m in [.01,.03,.05,.1,.15,.2,.3,.4,.5,.6,.7,.8,.9,1,1.1,1.3,1.6,2,3,4,6,8,12,16,32]])
    import time; t0=time.time(); ch=search(r0,r1); print(len(ch),"cells",sum(x[1] for x in ch),"with the exponential, %.1f s"%(time.time()-t0))
    print([("%.3g"%float(l),b,float(d)) for l,b,m,d,e in ch if b])
    if len(sys.argv)>2: raise SystemExit
    q=lambda x: str(x.numerator) if x.denominator==1 else "%d/%d"%(x.numerator,x.denominator)
    def L(l): return "["+", ".join(map(str,l))+"]"
    out=[]
    names={'w':'tW',1:'tA',2:'tB'}
    doc={'w':"`2x²/(1+x)` and its derivatives",1:"`%s q₁` and its derivatives"%("10⁶" if D==3 else "10⁴"),2:"`10⁴ q₂` and its derivatives"}
    for kk in sorted(T,key=str,reverse=True):
        if kk=='w': continue
        out.append("/-- %s -/\ndef %s : List (List ℤ) := [\n  %s]\n"%(doc[kk],names[kk],",\n  ".join(L(l) for l in T[kk])))
    at_s=",\n  ".join("(⟨%s, %s, %d, %s⟩, %d)"%(q(c),q(a),p[kk],"V2.tW" if kk=='w' else names[kk],C[kk]) for kk,c,a in X)
    out.append("/-- the summands, with bounds for the eighth derivatives -/\ndef atX : List (At × ℚ) := [\n  %s]\n"%at_s)
    def cl(cs): return "[" + ", ".join("(%s, %s, %s, %s)"%("true" if b else "false",q(m),q(d),q(e)) for l,b,m,d,e in cs)+"]"
    per=8; ths=[]
    for i in range(0,len(ch),per):
        cs=ch[i:i+per]; ths.append((cs[0][0],ch[i+per][0] if i+per<len(ch) else r1,cs))
    for i,(l,h,cs) in enumerate(ths):
        out.append("theorem cv%d : chain (%s) %s (%s) = true := by\n  decide +kernel\n"%(i,q(l),cl(cs),q(h)))
    res=[]
    for line in "\n".join(out).split("\n"):
        while len(line)>98:
            c=line.rfind(", ",0,97)
            if c<0: break
            res.append(line[:c+1]); line="    "+line[c+2:]
        res.append(line)
    body="\n".join(res)
    st=[]
    for i,(l,h,cs) in enumerate(ths[:-1]):
        st.append("  rcases le_or_gt μ ((%s : ℚ) : ℝ) with h | h\n  · exact chain_sound cv%d h1 h"%(q(h),i)); st.append("  replace h1 := h")
    st.append("  exact chain_sound cv%d h1 h2"%(len(ths)-1))
    src=dict(D=D,imp="BeatLieb.Mag.One3" if D==3 else "BeatLieb.Mag.One4",
        paper="proof5.tex" if D==3 else "proof6.tex",js="work/magnetic/certs/onevar_mag.json" if D==3 else "work/dim4/certs/onevar_d4.json",
        sig="3/2" if D==3 else "2",body=body,r0=q(r0),r1=q(r1),es=q(ES),steps="\n".join(st),op="V2" if D==3 else "D4.One")
    txt='''module

public import %(imp)s

/-!
# The inequality of one variable with an exponential target, d = %(D)d: data

Couplings and multipliers of `%(paper)s` (`%(js)s`). The centres were found by
`tools/d4/onex_data.py`. Everything is checked by the kernel with rational arithmetic.
-/

@[expose] public section

namespace BeatLieb.Mag.D%(D)d

open BeatLieb.%(op)s

set_option Elab.async false

%(body)s
/-- a part of the chain -/
abbrev chain (l : ℚ) (cs : List (Bool × ℚ × ℚ × ℚ)) (h : ℚ) : Bool := covx (%(sig)s) atX 4 l cs h

theorem okX : atX.all (okC 8) = true := by
  decide +kernel

theorem lowX : lowx (%(sig)s) (%(es)s) atX (%(r0)s) = true := by
  decide +kernel

theorem uppX : uppx (%(sig)s) (%(es)s) atX %(r1)s = true := by
  decide +kernel

theorem atX_ok : ∀ x ∈ atX, okC 8 x = true := List.all_eq_true.mp okX

theorem chain_sound {l h : ℚ} {cs : List (Bool × ℚ × ℚ × ℚ)} (hc : chain l cs h = true) {μ : ℝ}
    (h1 : (l : ℝ) < μ) (h2 : μ ≤ h) : fs ((%(sig)s : ℚ) : ℝ) μ ≤ Hj (atX.map Prod.fst) 0 μ :=
  covx_sound (by norm_num) (n := 4) atX_ok hc h1 h2

theorem mid (μ : ℝ) (h1 : ((%(r0)s : ℚ) : ℝ) < μ) (h2 : μ ≤ ((%(r1)s : ℚ) : ℝ)) :
    fs ((%(sig)s : ℚ) : ℝ) μ ≤ Hj (atX.map Prod.fst) 0 μ := by
%(steps)s

/-- **the inequality of one variable** -/
theorem one_ineq (μ : ℝ) (hμ : 0 < μ) : fs ((%(sig)s : ℚ) : ℝ) μ ≤ Hj (atX.map Prod.fst) 0 μ :=
  onex (by norm_num) (n := 4) atX_ok lowX mid (by norm_num) uppX hμ

end BeatLieb.Mag.D%(D)d
'''%src
    # the definition of the chain has to come before the theorems
    i=txt.index("/-- a part of the chain -/"); j=txt.index("theorem okX"); ab=txt[i:j]; txt=txt[:i]+txt[j:]
    a=txt.index("theorem cv0"); txt=txt[:a]+ab+txt[a:]
    open(DST+"OneD%d.lean"%D,"w").write(txt); print("OneD%d"%D,len(txt)//1000,"kB")
