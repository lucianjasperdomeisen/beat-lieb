"""Writes the Lean data of the inequality of one variable: OneD.lean.

    python3 one_data.py [OUTPUT_FOLDER]        (default: ../../BeatLieb/V2, about 10 seconds)

Couplings and multipliers are those of ../../../round2/certs/onevar_b8.json. The program looks for centres
m and radii d in ln(mu), such that Taylor's formula of order 8 at m proves the inequality on
[m/(1+d), m(1+d)]. It uses exact fractions and the formulas of OneC.lean. Python standard library only.
Nothing here has to be trusted: Lean checks every number again."""
import json, math, os, sys
from fractions import Fraction as F
HERE=os.path.dirname(os.path.abspath(__file__))
DST=os.path.join(sys.argv[1] if len(sys.argv)>1 else os.path.join(HERE,"../../BeatLieb/V2"),"")
P1=[1000000,-1014520,-10860,455960,-191610,22960,-157]
P2=[-10000,-743,51667,23119,11307,-41,-542]
at=[('P1',F('1.278'),F('11.12211')),('P1',F('1.288'),F('9.922574')),('P1',F('1.290'),F('3.929599')),
    ('P2',F('6.60'),F('0.007810101')),('P2',F('32.0'),F('0.0004369510')),('P2',F(100),F('0.00001820364')),('P2',F(102),F('0.00001578897')),('P2',F(275),F('0.0000006436601'))]
D={'P1':10**6,'P2':10**4}; A=F('1.0551'); M=289
def ad(l,m):
    if not l: return list(m)
    if not m: return list(l)
    return [l[0]+m[0]]+ad(l[1:],m[1:])
def dv(l): return [] if not l else ad(l[1:],[0]+dv(l[1:]))
def nx(l): d=dv(l); return ad(l,ad([0]+d,[0,0]+[-a for a in d]))
def ql(k):
    if k==0: return []
    q=[0,1,-2]
    for _ in range(k-1): q=nx(q)
    return q
def LI(P,i):
    if not P: return []
    return ad([P[0]*x for x in ql(i)],LI(P[1:],i+1))
def dF(p,L): return ad([0,p,-2*p],nx(L))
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
def cr(L): return av(shh(L[1:]),F(1))/2**len(L)
N=8
T={'w':tower(0,[0,2],N),'P1':tower(P1[0],trm(LI(P1,0)),N),'P2':tower(P2[0],trm(LI(P2,0)),N)}
p={'w':0,'P1':P1[0],'P2':P2[0]}
C={k:F(math.ceil(cr(T[k][N]))) for k in T}
for k in T: assert all(L[0]==0 for L in T[k]); print(k,[len(L) for L in T[k]],float(cr(T[k][N])))
X=[('w',A/17/M,F(M))]+[(k,-c/D[k],a) for k,a,c in at]
L2L,L2U=F(6931471803,10**10),F(6931471808,10**10)
def lg(x):
    k=int((1+x).numerator//(1+x).denominator).bit_length()-1
    z=(1+x)/2**k; t=(z-1)/(z+1); r=t*t; s=F(0); q=t
    for i in range(10): s+=q/(2*i+1); q*=r
    e=2*(abs(t)*r**10/(1-r)); return k*L2L+2*s-e,k*L2U+2*s+e
def wQ(x): return x*x/(1+x)
def v(x,j,m): k,c,a=x; y=a*m; return c*(y*pv(T[k][j],y/(1+y))/2)
def lo(x,m):
    k,c,a=x; y=a*m; r=F(0)
    if p[k]!=0:
        l,u=lg(y); r=c*p[k]*(wQ(y)-F(3,2)*(y-(l if c*p[k]>=0 else u)))
    return r+v(x,0,m)
def cet(need,l,m,d,cache={}):
    if not(0<l and 0<m and 0<d<1 and m<=l*(1+d)): return False
    if m not in cache: cache[m]=(sum(lo(x,m) for x in X),[None]+[sum(v(x,j,m) for x in X)/math.factorial(j) for j in range(1,N)])
    c0,g=cache[m]
    K=sum(abs(c)*C[k]*wQ(a*m/(1-d)) for k,c,a in X)*d**N/math.factorial(N-1)
    hs=lambda j0: sum(abs(g[j])*d**(j-j0) for j in range(j0,N))
    if m<=l: return need<=c0 and d*hs(2)+K/d<=g[1]
    b=c0-need-d**3*hs(3)-K
    return b>=0 and ((g[2]>=0 and g[1]**2<=4*g[2]*b) or abs(g[1])*d+abs(g[2])*d*d<=b)
def lowE(r):
    s=0
    for k,c,a in X:
        l=T[k][1][1:]; E=ad(l,[0]+[-z for z in l]); s+=c*a*a*E[0]-abs(c)*a*a*(a*r*av(E[1:],a*r))
    return s
def uppE(r):
    s=0
    for k,c,a in X:
        E=sh1(T[k][1]); u=1/(1+a*r); s+=c*a*E[0]-abs(c)*a*(u*av(E[1:],u))
    return s
def rnd(x,b=8):   # below x, b significant bits
    e=math.floor(math.log2(x)); q=F(2)**(e-b+1); return F(math.floor(x/q))*q
def search(need,l,h,dmax=45):
    out=[]
    while l<h:
        for k in range(dmax,0,-1):
            d=F(k,100)
            if need==1 and l==1: m=F(1)
            else:
                m=rnd(l*(1+d))
                if m<=l: continue
            if cet(need,l,m,d): break
        else: raise SystemExit("fail at %s"%float(l))
        out.append((l,m,d)); l=m*(1+d)
    return out
r0=F(1,2**21); r1=F(64)
print("low",float(lowE(r0)),"upp",float(uppE(r1)))
while lowE(r0)>0: r0*=2
r0/=2
while uppE(r1)>0: r1/=2
r1*=2
print("r0=2^%d r1=%s"%(math.log2(r0),r1))
c0=search(0,r0,F(1)); c1=search(1,F(1),r1)
print(len(c0),len(c1))
q=lambda x: str(x.numerator) if x.denominator==1 else "%d/%d"%(x.numerator,x.denominator)
def L(l): return "["+", ".join(map(str,l))+"]"
out=[]
names={'w':'tW','P1':'tA','P2':'tB'}
doc={'w':"`2x²/(1+x)` and its derivatives",'P1':"the first polynomial",'P2':"the second polynomial"}
for k in T:
    body=",\n  ".join(L(l) for l in T[k])
    out.append("/-- %s -/\ndef %s : List (List ℤ) := [\n  %s]\n"%(doc[k],names[k],body))
at_s=",\n  ".join("(⟨%s, %s, %d, %s⟩, %d)"%(q(c),q(a),p[k],names[k],C[k]) for k,c,a in X)
out.append("/-- the summands, with bounds for the eighth derivatives -/\ndef atX : List (At × ℚ) := [\n  %s]\n"%at_s)
def cl(cs): return "[" + ", ".join("(%s, %s)"%(q(m),q(d)) for l,m,d in cs)+"]"
ch=[c0[i:i+8] for i in range(0,len(c0),8)]
ths=[]
for i,cs in enumerate(ch):
    l=cs[0][0]; h=ch[i+1][0][0] if i+1<len(ch) else F(1)
    ths.append((0,l,h,cs))
for i in range(0,len(c1),5): ths.append((1,c1[i][0],c1[i+5][0] if i+5<len(c1) else r1,c1[i:i+5]))
th=[[a,str(l),str(h),len(cs)] for a,l,h,cs in ths]
for i,(nd,l,h,cs) in enumerate(ths):
    out.append("theorem cv%d : cov atX 4 %d (%s) %s (%s) = true := by\n  decide +kernel\n"%(i,nd,q(l),cl(cs),q(h)))
txt="\n".join(out)
# wrap long lines at commas
res=[]
for line in txt.split("\n"):
    while len(line)>98:
        c=line.rfind(", ",0,97)
        if c<0: break
        res.append(line[:c+1]); line="    "+line[c+2:]
    res.append(line)
body="\n".join(res)
print("r0",r0,"r1",r1,"chunks",[len(x[3]) for x in ths])
i0=[i for i,t in enumerate(th) if t[0]==0]; i1=[i for i,t in enumerate(th) if t[0]==1]
def step(idx):
    out=[]
    for i in idx[:-1]:
        out.append("  rcases le_or_gt μ ((%s : ℚ) : ℝ) with h | h\n  · exact_mod_cast cov_sound (n := 4) atX_ok cv%d h1 h"%(th[i][2],i))
        out.append("  replace h1 := h")
    out.append("  exact_mod_cast cov_sound (n := 4) atX_ok cv%d h1 (by exact_mod_cast h2)"%idx[-1])
    return "\n".join(out)
txt='''module

public import BeatLieb.V2.OneE
public import BeatLieb.V2.DatI

/-!
# The inequality of one variable: data

Couplings and multipliers of `proof3.tex`, Step 2 (`certs/onevar_b8.json`). The centres were found by
`tools/v2/one_data.py`. Everything is checked by the kernel with rational arithmetic.
-/

@[expose] public section

namespace BeatLieb.V2

set_option Elab.async false

'''+body+'''
theorem okX : atX.all (okC 8) = true := by
  decide +kernel

theorem lowX : lowE (atX.map Prod.fst) (%s) = true := by
  decide +kernel

theorem uppX : uppE (atX.map Prod.fst) %s = true := by
  decide +kernel

theorem atX_ok : ∀ x ∈ atX, okC 8 x = true := List.all_eq_true.mp okX

theorem one_low (μ : ℝ) (h1 : ((%s : ℚ) : ℝ) < μ) (h2 : μ ≤ 1) :
    0 ≤ Hj (atX.map Prod.fst) 0 μ := by
%s

theorem one_upp (μ : ℝ) (h1 : 1 < μ) (h2 : μ ≤ ((%s : ℚ) : ℝ)) :
    1 ≤ Hj (atX.map Prod.fst) 0 μ := by
  replace h1 : ((1 : ℚ) : ℝ) < μ := by exact_mod_cast h1
%s

/-- **the inequality of one variable** -/
theorem one_ineq (μ : ℝ) (hμ : 0 < μ) :
    (if 1 < μ then (1 : ℝ) else 0) ≤ Hj (atX.map Prod.fst) 0 μ :=
  one_var (N := 8) (by norm_num) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact okC_ok (atX_ok y hy)) lowX one_low one_upp (by norm_num) uppX μ hμ

end BeatLieb.V2
'''%(th[0][1],th[i1[-1]][2],th[0][1],step(i0),th[i1[-1]][2],step(i1))
open(DST+"OneD.lean","w").write(txt)
