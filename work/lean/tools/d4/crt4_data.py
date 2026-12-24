"""Writes the Lean data of the certificates in four dimensions: D4/DatT, DatU, DatB (table, blocks) and for each
pair of polynomials DatP?, DatC?*, DatI?, Crt? (? = X for q3, q4 without a field, ? = Y for q1, q2 with a field).

    python3 crt4_data.py [OUTPUT_FOLDER]        (about half a minute)

Input: work/dim4/certs/ineq_41.json, ..., ineq_44.json and the functions of work/dim4/verify6.py.
Python standard library only. Nothing here has to be trusted: Lean checks every number again.
Same steps as tools/v2/crt_data.py:
1. The exact linear system behind the certificates: words x unknowns (matrix entries and multipliers).
2. Elimination. The free unknowns are rounded to multiples of 2^-BITS and the others are solved exactly.
3. Keys, classes and symmetries of all words that occur, integer Cholesky pivots, pieces of at most LIM words.
4. The packed value of every piece, a check that they add up to zero, and the Lean files.
"""
import json,math,os,sys
from collections import Counter,defaultdict
from fractions import Fraction as Fr
from functools import reduce
from math import gcd
sys.dont_write_bytecode=True
from paths import LEAN,WORK
DIM4=WORK+"dim4/"
DST=os.path.join(sys.argv[1] if len(sys.argv)>1 else LEAN+"BeatLieb/D4","")
sys.path.insert(0,DIM4)
import verify6                       # changes gauge identity and tensor kernels in verify3 to d = 4
import verify3 as v
BITS=56; LIM=3500; W=100
PAIR=[('X',(0,1),('PA','PB')),('Y',(2,3),('PC','PD'))]     # suffix, numbers in FILES, names of the integer polynomials
FILES=[3,4,1,2]
KS=range(4)

# ---------- 1. the linear system
J=[json.load(open(DIM4+'certs/ineq_4%d.json'%i)) for i in FILES]
PP=[[int(Fr(x)*10**4) for x in Jj['p']] for Jj in J]
assert all(Fr(x)*10**4==y for Jj,P in zip(J,PP) for x,y in zip(Jj['p'],P))
NK=len(PP[0]); assert all(len(P)==NK for P in PP)
shape=lambda Jj:([(B['form'],B['type'],B['l'],B['r'],B['monomials'],B['rows']) for B in Jj['blocks']],[r[:4] for r in Jj['identities']])
assert all(shape(Jj)==shape(J[0]) for Jj in J)
blocks=[]; cols=[]      # cols: list of (name, dict word->int)
for bi,B in enumerate(J[0]['blocks']):
    form,kind,l,r=B['form'],B['type'],B['l'],B['r']
    mons=[(t,tuple(f),tuple(map(tuple,e))) for t,f,e in B['monomials']]
    rows=[sorted((int(i),Fr(x)) for i,x in row.items()) for row in B['rows']]
    blocks.append((form,kind,l,r,mons,rows))
    cache={}
    def g(i,j):
        if (i,j) not in cache:
            o=v.gram(form,l,r,kind,mons[i],mons[j]); cache[i,j]=cache[j,i]=o
        return cache[i,j]
    n=len(rows)
    for a in range(n):
        for b in range(a,n):
            o=defaultdict(Fr)
            for i,x in rows[a]:
                for j,y in rows[b]:
                    for w,c in g(i,j).items(): o[w]+=x*y*c*(1 if a==b else 2)
            cols.append((('Z',bi,a,b),{w:c for w,c in o.items() if c}))
for ri,rec in enumerate(J[0]['identities']):
    cols.append((('L',ri),v.identity(rec[:4]+[None])))
rhs=[]
for Jj in J:
    p=[Fr(x) for x in Jj['p']]; r={}; v.add(r,v.canon(2,[(0,1)]),Fr(1)); v.add(r,v.canon(2,[(0,0)]),Fr(-1)); tot={}
    for c in p:
        for w,x in r.items(): v.add(tot,w,c*x)
        r=v.theta(r)
    rhs.append(tot)
sol=[]
for Jj in J:
    s={}
    for bi,B in enumerate(Jj['blocks']):
        for a in range(len(B['rows'])):
            for b in range(a,len(B['rows'])): s['Z',bi,a,b]=Fr(B['Z'][b][a])
    for ri,rec in enumerate(Jj['identities']): s['L',ri]=Fr(rec[4])
    sol.append(s)
words=sorted({w for _,c in cols for w in c}|{w for t in rhs for w in t})
# the published certificates solve the system
for k in KS:
    tot=dict(rhs[k])
    for name,c in cols:
        x=sol[k][name]
        if x:
            for w,y in c.items(): v.add(tot,w,-x*y)
    assert not tot
S=dict(blocks=blocks,cols=cols,rhs=rhs,sol=sol,words=words,ids=[r[:4] for r in J[0]['identities']])
print("%d unknowns, %d equations"%(len(cols),len(words)))

# ---------- 2. elimination and rounding
KC={'0':1,'1':1,'S2':4,'A2':2}
lcm=lambda a,b:a*b//gcd(a,b)
WI={w:i for i,w in enumerate(S['words'])}; nW=len(WI)
rowden=[[reduce(lcm,[x.denominator for _,x in r],1) for r in B[5]] for B in S['blocks']]
lcols=[]; unit=[]                     # unit[j]: Lean column = unit[j]*original column (without the factor 2 for a<b)
for name,c in S['cols']:
    u=Fr(1)
    if name[0]=='Z': _,bi,a,b=name; u=Fr(KC[S['blocks'][bi][1]]*rowden[bi][a]*rowden[bi][b])
    cc={WI[w]:x*u for w,x in c.items()}; assert all(x.denominator==1 for x in cc.values()),name
    lcols.append({i:int(x) for i,x in cc.items()}); unit.append(u)
cont=[reduce(gcd,c.values(),0) or 1 for c in lcols]
rows=[{} for _ in range(nW)]
for j,c in enumerate(lcols):
    for i,x in c.items(): rows[i][j]=x//cont[j]
R=[[Fr(S['rhs'][k].get(w,0)) for k in KS] for w in S['words']]
colrows=[set(c) for c in lcols]; active=set(range(nW)); piv=[]
def best():
    b=None
    for i in active:
        r=rows[i]; n=len(r)-1
        for j,x in r.items():
            if x==1 or x==-1:
                c=(len(colrows[j])-1)*n*cont[j]
                if b is None or c<b[0]: b=(c,i,j)
                if c==0: return b
    return b
while active:
    for i in list(active):
        if not rows[i]:
            assert not any(R[i]),"inconsistent"; active.discard(i)
    if not active: break
    b=best()
    if b is None:
        ch=False
        for i in active:
            g=reduce(gcd,rows[i].values(),0)
            if g>1: rows[i]={k:x//g for k,x in rows[i].items()}; R[i]=[x/g for x in R[i]]; ch=True
        b=best() if ch else None
    if b is None: b=min(((abs(x),(len(colrows[j])-1)*(len(rows[i])-1),i,j) for i in active for j,x in rows[i].items()))[1:]
    p,j=b[1:]; rp=rows[p]; x=rp[j]
    for i in list(colrows[j]):
        if i==p or i not in active: continue
        ri=rows[i]; f=ri[j]; g=gcd(f,x); mu,nu=x//g,f//g
        if mu<0: mu,nu=-mu,-nu
        if mu==1:
            for k,y in rp.items():
                z=ri.get(k,0)-nu*y
                if z:
                    if k not in ri: colrows[k].add(i)
                    ri[k]=z
                else: del ri[k]; colrows[k].discard(i)
        else:
            new={}
            for k in set(ri)|set(rp):
                z=ri.get(k,0)*mu-rp.get(k,0)*nu
                if z: new[k]=z
            for k in ri:
                if k not in new: colrows[k].discard(i)
            for k in new:
                if k not in ri: colrows[k].add(i)
            rows[i]=new
        R[i]=[R[i][k]*mu-R[p][k]*nu for k in KS]
    active.discard(p); piv.append((p,j))
    for k in rp: colrows[k].discard(p)
pv=[(j,rows[p],R[p]) for p,j in piv]; names=[n for n,_ in S['cols']]; pj={j for j,_,_ in pv}; D=[]; X=[]
for k in KS:                      # x[j] multiplies the integer column lcols[j]
    tgt=[S['sol'][k][n]/unit[j] for j,n in enumerate(names)]
    x=[Fr(round(t*2**BITS),2**BITS) if j not in pj else None for j,t in enumerate(tgt)]
    y=[None if a is None else a*cont[j] for j,a in enumerate(x)]
    for j,row,rr in reversed(pv):
        y[j]=(rr[k]-sum((c*y[i] for i,c in row.items() if i!=j),Fr(0)))/row[j]; x[j]=y[j]/cont[j]
    d=reduce(lcm,[a.denominator for a in x],10**4); D.append(d); X.append([int(a*d) for a in x])
    print("polynomial q%d: common denominator %d bits, largest change of a matrix entry %.1e"%(FILES[k],d.bit_length(),max(abs(float((x[j]-tgt[j])*unit[j])) for j,n in enumerate(names) if n[0]=='Z')))

# ---------- 3. words, classes, pivots, pieces
KER={'0':[(1,[])],'1':[(1,[(0,1)])],'S2':[(2,[(0,2),(1,3)]),(2,[(0,3),(1,2)]),(-1,[(0,1),(2,3)])],'A2':[(1,[(0,2),(1,3)]),(-1,[(0,3),(1,2)])]}
KN={'0':0,'1':1,'S2':2,'A2':2}
def grw(form,l,r,kind,X,Y):
    """list of (coefficient, m, pairs) of gr, same formula as Gram.lean"""
    tx,fx,ex=X; ty,fy,ey=Y; n=KN[kind]; o=[]
    mid=[(1,r,False)] if form=='uXu' else [(1,1,False),(-1,2,False),(1,2,True)]; ll=l if form=='uXu' else 0
    for c0,q,lp in mid:
        m=tx+q+ty+ll; c=tx+q+ty
        sl=list(fx)+[c-g for g in fy]
        base=list(ex)+[(c-a,c-b) for a,b in ey]+([(tx+1,tx+1)] if lp else [])
        for c1,ps in KER[kind]: o.append(((-1)**n*c0*c1,m,[(a%m,b%m) for a,b in base+[(sl[i],sl[j]) for i,j in ps]]))
    return o
idx={n:i for i,n in enumerate(names)}
def irows(bi): return [[(int(x*rowden[bi][a]),blocks[bi][4][i]) for i,x in r] for a,r in enumerate(blocks[bi][5])]
def Zi(k,bi):
    n=len(blocks[bi][5]); return [[X[k][idx['Z',bi,a,b]] for b in range(a,n)] for a in range(n)]
# ---------- words, same formulas as in the Lean files
def cod(ps): return sum(16**(8*max(a,b)+min(a,b)) for a,b in ps)
def kk(m,ps): return 16*cod(ps)+m
def af(g,a): return a+1 if g<a else a
def aps(g,ps): return [(af(g,a),af(g,b)) for a,b in ps]
def gpl(ps):
    if not ps: return []
    a,b=ps[0]; r=ps[1:]; return [[(0,a)]+r,[(0,b)]+r]+[[(a,b)]+q for q in gpl(r)]
def gaw(m,ps): return [(4,m,ps)]+[(1,m,q) for q in gpl(ps)]+[(2,m+1,[(0,g+1)]+aps(g,ps)) for g in range(m)]
def omw(m,ps): return [(m-len(ps),m,ps)]+[(-1,m+1,aps(g,ps)) for g in range(m)]
def thw(m,ps): return [(-len(ps),m,ps)]+[(-1,m+1,[(g+1,g+1)]+aps(g,ps)) for g in range(m)]
NB=len(blocks); ROWS=[irows(b) for b in range(NB)]; ZZ=[[Zi(k,b) for b in range(NB)] for k in KS]
# ---------- order of the rows: shape, then first monomial
rk=[]
for b in range(NB):
    pos={m:i for i,m in enumerate(blocks[b][4])}
    key_=[((row[0][1][0],len(row[0][1][1])+2*len(row[0][1][2])),min(pos[m] for _,m in row)) for row in ROWS[b]]
    o=sorted(range(len(key_)),key=lambda a:key_[a])
    n=len(o)
    for k in KS:
        Z=ZZ[k][b]; full=lambda a,c: Z[min(a,c)][abs(a-c)]
        ZZ[k][b]=[[full(o[i],o[j]) for j in range(i,n)] for i in range(n)]
    ROWS[b]=[ROWS[b][a] for a in o]; rk.append([key_[a] for a in o])
gc={}
def gw(b,x,y):
    form,kind,l,r=blocks[b][:4]; q=(form,kind,l,r,x,y)
    if q not in gc: gc[q]=grw(form,l,r,kind,x,y)
    return gc[q]
# ---------- identities
recs=S['ids']; G0=[];G1=[];GE=[]
for ri,rec in enumerate(recs):
    t,m,E,E0=rec; E=[tuple(e) for e in E]; E0=None if E0 is None else [tuple(e) for e in E0]
    lam=[X[k][idx['L',ri]] for k in KS]
    if t=='G' and E0 is None: G0.append(((m,E,[]),[-x for x in lam]))
    elif t=='G': G1.append(((m,E,E0),[-x for x in lam]))
    else: GE.append(((m,E,E0),lam))
def idw(e,w):
    m,p,q=w
    if e==0: return gaw(m,p)
    f=gaw if e==1 else omw
    return f(m,p)+[(-c,a,b) for c,a,b in f(m,q)]
IG=[]
def groups(e,L,lim):
    cur=[];n=0
    for w,c in L:
        k=len(idw(e,w))
        if cur and n+k>lim: IG.append((e,cur)); cur=[];n=0
        cur.append((w,c)); n+=k
    if cur: IG.append((e,cur))
# ---------- theta chain
r={}; v.add(r,v.canon(2,[(0,1)]),1); v.add(r,v.canon(2,[(0,0)]),-1); RS=[]
for k in range(NK):
    RS.append([(int(c),m,[tuple(p) for p in E]) for (m,E),c in r.items()] if k else [(1,2,[(0,1)]),(-1,2,[(0,0)])]); r=v.theta(r)
DD=[d//10**4 for d in D]; assert all(d%10**4==0 for d in D)
# ---------- ids
use=Counter(); raw={}
def see(m,ps,n=1):
    k=kk(m,ps)
    if k not in raw: raw[k]=(m,v.canon(m,ps))
    use[raw[k][1]]+=n
seen=set()
for b in range(NB):
    R=ROWS[b]; form,kind,l,r_=blocks[b][:4]
    for i in range(len(R)):
        for j in range(i,len(R)):
            for _,x in R[i]:
                for _,y in R[j]:
                    q=(form,kind,l,r_,x,y)
                    if q in seen: continue
                    seen.add(q)
                    for c,m,ps in gw(b,x,y): see(m,ps)
for e,L in ((0,G0),(1,G1),(2,GE)):
    for w,_ in L:
        for c,m,ps in idw(e,w): see(m,ps)
for L in RS:
    for c,m,ps in L: see(m,ps)
for L in RS[:-1]:
    for c,m,ps in L:
        for _,a,q in thw(m,ps): see(a,q)
ids={w:i for i,(w,_) in enumerate(use.most_common())}; NI_=len(ids); assert NI_<4096
def val(terms): # packed value of a list (coef,m,ps)
    s=0
    for c,m,ps in terms: s+=c<<(W*ids[raw[kk(m,ps)][1]])
    return s
def hint(m,ps,w):
    tgt=kk(m,w[1])
    for h in range(2*m):
        q=ps if h%2==0 else [((m-a)%m,(m-b)%m) for a,b in ps]
        if kk(m,[((a+h//2)%m,(b+h//2)%m) for a,b in q])==tgt: return h
    raise SystemExit("no symmetry")
def dec(k):
    c=k//16; o=[]
    while c: p=(c.bit_length()-1)//4; o.append((p%8,p//8)); c-=16**p
    return o
KD={'0':'.k0','1':'.k1','S2':'.S2','A2':'.A2'}
NW=[len(KER[b[1]])*(3 if b[0]=='V' else 1) for b in blocks]
# ---------- pivots, same algorithm as chol
def pivots(Z):
    Z=[list(z) for z in Z]; ds=[]
    while Z:
        z=Z[0]; n=len(z); d=math.isqrt(max(z[0],0))
        if d==0: return None
        while d>0 and d*d+sum(x%d for x in z[1:])>z[0]: d-=max(1,(d*d+sum(x%d for x in z[1:])-z[0])//(2*d)+1)
        if d<=0: return None
        l=[x//d for x in z[1:]]; r=[x%d for x in z[1:]]; ds.append(d)
        Z=[[y-l[i]*l[i+j]-(r[i] if j==0 else 0) for j,y in enumerate(row)] for i,row in enumerate(Z[1:])]
    return ds
PIV=[[pivots(ZZ[k][b]) for b in range(NB)] for k in KS]
assert all(p is not None for q in PIV for p in q),"a rounded matrix is not positive"
# ---------- pieces
grp=[]
for b in range(NB):
    if grp and blocks[grp[-1][0]][:4]==blocks[b][:4]: grp[-1].append(b)
    else: grp.append([b])
chunks=[]; cur=[]; curw=0; cuts=[[] for _ in range(NB)]
def flush():
    global cur,curw
    if cur: chunks.append((cur,curw)); cur=[]; curw=0
for g in grp:
    keys=sorted({q for b in g for q in rk[b]}); st={b:0 for b in g}; i=0
    while i<len(keys):
        seen=set(); j=i
        while j<len(keys):
            new=set()
            for b in g:
                for a in range(len(ROWS[b])):
                    if rk[b][a]==keys[j]:
                        for c in range(a,len(ROWS[b])):
                            for _,x in ROWS[b][a]:
                                for _,y in ROWS[b][c]:
                                    if (x,y) not in seen: new.add((x,y))
            if j>i and (len(seen)+len(new))*NW[g[0]]+ (curw if i==0 else 0)>LIM: break
            seen|=new; j+=1
        w=len(seen)*NW[g[0]]
        if cur and curw+w>LIM: flush()
        for b in g:
            n=sum(1 for q in rk[b] if keys[i]<=q<=keys[j-1])
            if n==0: continue
            cur.append((b,st[b],n)); st[b]+=n
        curw+=w
        if j<len(keys): flush()
        i=j
flush()
# last piece of each block takes everything; cuts are the sizes of the others
allp=[p for c,_ in chunks for p in c]
for b in range(NB):
    ps=sorted(p for p in allp if p[0]==b); assert sum(n for _,_,n in ps)==len(ROWS[b]); cuts[b]=[n for _,_,n in ps[:-1]]
last={b:max(i for c,i,n in allp if c==b) for b in range(NB)}
CH=[[(b,i,1000 if i==last[b] else n) for b,i,n in c] for c,_ in chunks]
print("%d words in %d classes, %d pieces with %d words"%(len(raw),NI_,len(CH),sum(w for _,w in chunks)))
groups(0,G0,2500); groups(1,G1,2500); groups(2,GE,2500)
def pv_(k,b,i,n):
    s=0
    for a in range(i,min(i+n,len(ROWS[b]))):
        for j,z in enumerate(ZZ[k][b][a]):
            f=z*(2 if j else 1); u=0
            for x,mx in ROWS[b][a]:
                for y,my in ROWS[b][a+j]: u+=x*y*val(gw(b,mx,my))
            s+=f*u
    return s

# ---------- 4. packed values and Lean files
NC=[[sum(pv_(k,*p) for p in c) for c in CH] for k in KS]
NI=[[sum(c[k]*val(idw(e,w)) for w,c in L) for e,L in IG] for k in KS]
NL=[DD[k]*sum(p*val(L) for p,L in zip(PP[k],RS)) for k in KS]
for k in KS: assert NL[k]==sum(NC[k])+sum(NI[k])
def num(x):
    if -10**7<x<10**7: return str(x)
    return hex(x) if x>0 else "-"+hex(-x)
def lst(l,f=str): return "["+", ".join(f(x) for x in l)+"]"
def prs(ps): return lst(ps,lambda p:"(%d, %d)"%p)
def mo(x): return "⟨%d, %s, %s⟩"%(x[0],lst(x[1]),prs(x[2]))
def fm(b): form,kind,l,r=b[:4]; return ".V" if form=='V' else "(.u %d %d)"%(r,l)
def wrap(txt,w=98):
    out=[]
    for line in txt.split("\n"):
        ind="    "
        while len(line)>w:
            c=line.rfind(", ",0,w)
            if c<len(ind)+1: break
            out.append(line[:c+1]); line=ind+line[c+2:]
        out.append(line)
    return "\n".join(out)
def head(imp,doc):
    return "module\n\n"+"".join("public import BeatLieb.D4.%s\n"%i for i in imp)+"\n/-!\n%s\n-/\n\n@[expose] public section\n\nnamespace BeatLieb.D4.Dat\n\nopen BeatLieb.V2 (Wq pcs chol qZ linZ chn look key cod)\n\n"%doc+"set_option Elab.async false\n\n"
END="\nend BeatLieb.D4.Dat\n"
def write(name,s): open(DST+name+".lean","w").write(s); print(name,len(s)//1000,"kB",s.count("\n"),"lines")
GEN="Written by `tools/d4/crt4_data.py` from `work/dim4/certs/ineq_41.json`, …, `ineq_44.json`."
# ---------- table
nodes=sorted((k,ids[w[1]],hint(w[0],dec(k),w[1]),dec(k)) for k,w in raw.items())
rep=sorted((i,kk(w[0],list(w[1]))) for w,i in ids.items())
def tree(it,f):
    if not it: return ".lf"
    m=len(it)//2; return "(.nd %s %s %s)"%(tree(it[:m],f),f(it[m]),tree(it[m+1:],f))
def tw(s,w=240):      # long lines, so that DatT.lean stays below 10000 lines
    out=[];line=""
    for tok in s.split(" "):
        if len(line)+len(tok)+1>w: out.append(line); line="  "+tok
        else: line=(line+" "+tok) if line else tok
    out.append(line); return "\n".join(out)
fk=lambda n:"%s %d %d %s"%(num(n[0]),n[1],n[2],prs(n[3]))
parts=[]; tops=[]
def top(it,d):
    """returns (term, proof)"""
    if d==0:
        j=len(parts); parts.append(it); return "tb%d"%j,"tb%d_ok"%j
    m=len(it)//2; a,pa=top(it[:m],d-1); q=len(tops); tops.append(it[m]); b,pb=top(it[m+1:],d-1)
    return "(.nd %s %s %s)"%(a,fk(it[m]),b),"(V2.cht_of tn%d %s %s)"%(q,pa,pb)
tt,tp=top(nodes,4)
s=head(["Asm"],"# The table of words in four dimensions\n\n%d words (keys) in %d classes. "%(len(nodes),len(rep))+GEN).replace("public import BeatLieb.D4.Asm","public import BeatLieb.D4.Asm\npublic import BeatLieb.V2.DatT")
s+="/-- keys of the representatives -/\nnoncomputable def rpt : V2.Tr :=\n"+tw("  "+tree(rep,lambda n:"%d %s 0 []"%(n[0],num(n[1]))))+"\n"
for j,it in enumerate(parts): s+="\n/-- part %d of the table -/\nnoncomputable def tb%d : V2.Tr :=\n"%(j,j)+tw("  "+tree(it,fk))+"\n"
s+="\n/-- the table: key, class, symmetry -/\nnoncomputable def tab : V2.Tr :=\n"+tw("  "+tt)+"\n"
s+=END; write("DatT",s)
s=head(["DatT"],"# The table is correct")
for j in range(len(parts)): s+="theorem tb%d_ok : V2.cht rpt tb%d = true := by decide +kernel\n"%(j,j)
for q,n in enumerate(tops): s+=wrap("theorem tn%d : chn rpt %s = true := by decide +kernel"%(q,fk(n)))+"\n"
s+="\n/-- **the table is correct** -/\ntheorem tab_ok : V2.cht rpt tab = true :=\n"+tw("  "+tp)+"\n"+END; write("DatU",s)
# ---------- blocks
s=head(["Asm"],"# The blocks\n\nRows are integer combinations of monomials.\n"+GEN)
for b in range(NB):
    sm=max(sum(abs(x) for x,_ in row) for row in ROWS[b])
    s+=wrap("noncomputable def bl%d : Bk := ⟨%s, %s, %d, [\n  %s]⟩"%(b,KD[blocks[b][1]],fm(blocks[b]),sm,",\n  ".join(lst(row,lambda x:"(%d, %s)"%(x[0],mo(x[1]))) for row in ROWS[b])))+"\n\n"
s+=wrap("/-- the blocks -/\nnoncomputable def BL : List Bk := "+lst(range(NB),lambda b:"bl%d"%b))+"\n\n"
s+="theorem BL_ok : BL.all Bk.ok = true := by decide +kernel\n\n"
s+="noncomputable def cuts : List (List ℕ) := "+lst(cuts,lst)+"\n"
for j in range(len(CH)): s+="noncomputable def cc%d : List (ℕ × ℕ × ℕ) := %s\n"%(j,lst(CH[j],lambda p:"(%d, %d, %d)"%p))
s+=wrap("noncomputable def pcl : List (List (ℕ × ℕ × ℕ)) := "+lst(range(len(CH)),lambda j:"cc%d"%j))+"\n\n"
s+="theorem pcl_perm : pcl.flatten.Perm ((List.range BL.length).flatMap fun b => pcs b 0 (cuts.getD b [])) := by\n  decide +kernel\n\n"
s+=wrap("/-- `Θ^k r`, `k = 0, …, %d` -/\nnoncomputable def RS : List Cb := [\n  %s]"%(NK-1,",\n  ".join(lst(L,lambda x:"(%d, %d, %s)"%(x[0],x[1],prs(x[2]))) for L in RS)))+"\n\n"
wq=lambda w:"(%d, %s, %s)"%(w[0],prs(w[1]),prs(w[2]))
for j,(e,L) in enumerate(IG): s+=wrap("/-- identities of kind %d -/\nnoncomputable def wI%d : List Wq := [\n  %s]"%(e,j,", ".join(wq(w) for w,_ in L)))+"\n"
s+=END; write("DatB",s)
AL=max(sum(abs(x[0]) for x in L) for L in RS)
for suf,sel,PN in PAIR:
    lt=PN[0][1]+PN[1][1]            # letters, e.g. AB
    # ---------- matrices
    s=head(["DatB","DatU"],"# The matrices of `q%d` and `q%d` are positive\n\n"%tuple(FILES[k] for k in sel)+GEN)
    for k,c in zip(sel,lt):
        s+="/-- `10⁴ q%d` -/\ndef P%s : List ℤ := %s\n\n"%(FILES[k],c,lst(PP[k]))
        for b in range(NB): s+=wrap("noncomputable def m%s%d : List (List ℤ) := [\n  %s]"%(c,b,",\n  ".join(lst(z) for z in ZZ[k][b])))+"\n\n"
        s+=wrap("/-- the matrices of `q%d` -/\nnoncomputable def M%s : List (List (List ℤ)) := "%(FILES[k],c)+lst(range(NB),lambda b:"m%s%d"%(c,b)))+"\n"
        s+="\n"+wrap("/-- pivots -/\nnoncomputable def ds%s : List (List ℕ) := [\n  %s]"%(c,",\n  ".join(lst(d) for d in PIV[k])))+"\n\n"
        for b in range(NB): s+="theorem p%s%d : (chol (ds%s.getD %d []) (M%s.getD %d []) &&\n    Nat.ble (M%s.getD %d []).length 1000) = true := by decide +kernel\n"%(c,b,c,b,c,b,c,b)
        s+="\n/-- positivity of all matrices -/\ntheorem ps%s : ((List.range BL.length).all fun b =>\n    chol (ds%s.getD b []) (M%s.getD b []) && Nat.ble (M%s.getD b []).length 1000) = true := by\n"%(c,c,c,c)
        s+=wrap("  have e : List.range BL.length = %s := by decide +kernel"%lst(range(NB)))+"\n  rw [e]\n"
        s+=wrap("  simp only [List.all_cons, List.all_nil, Bool.and_true, %s]"%", ".join("p%s%d"%(c,b) for b in range(NB)))+"\n\n"
    s+=END.lstrip("\n"); write("DatP"+suf,s)
    # ---------- pieces
    FC=[]; per=4
    for f in range(0,len(CH),per):
        nm="DatC%s%d"%(suf,f//per); FC.append(nm)
        s=head(["DatT","DatP"+suf] if f==0 else [FC[-2]],"# Packed values of the squares for `q%d` and `q%d`, part %d\n\nEach value is the sum of `Z_ab β(X_a, X_b)` over some rows of some blocks, at the packed class values."%(FILES[sel[0]],FILES[sel[1]],f//per))
        for j in range(f,min(f+per,len(CH))):
            for k,c in zip(sel,lt): s+="noncomputable def n%s%d : ℤ := %s\n"%(c,j,num(NC[k][j]))
            s+="theorem v%s%d : chZ tab BL M%s cc%d = n%s%d ∧ chZ tab BL M%s cc%d = n%s%d := by decide +kernel\n\n"%(suf,j,lt[0],j,lt[0],j,lt[1],j,lt[1],j)
        s+=END.lstrip("\n"); write(nm,s)
    # ---------- identities
    s=head([FC[-1]],"# Packed values of the identities for `q%d` and `q%d`\n\nGauge identities (kind 0 and 1) and derivatives in `σ` (kind 2). "%tuple(FILES[k] for k in sel)+GEN)
    for j,(e,L) in enumerate(IG):
        for k,c in zip(sel,lt): s+=wrap("noncomputable def c%s%d : List ℤ := [\n  %s]"%(c,j,", ".join(str(x[k]) for _,x in L)))+"\nnoncomputable def i%s%d : ℤ := %s\n"%(c,j,num(NI[k][j]))
        s+="theorem w%s%d : linZ (idZ tab %d) c%s%d wI%d = i%s%d ∧\n    linZ (idZ tab %d) c%s%d wI%d = i%s%d := by decide +kernel\n\n"%(suf,j,e,lt[0],j,j,lt[0],j,e,lt[1],j,j,lt[1],j)
    s+=END.lstrip("\n"); write("DatI"+suf,s)
    # ---------- certificates
    s=head(["DatI"+suf],"# The certificates for `q%d` and `q%d`"%tuple(FILES[k] for k in sel))
    for k,c in zip(sel,lt):
        s+=wrap("noncomputable def ig%s : List Ig := "%c+lst(range(len(IG)),lambda j:"(%d, c%s%d, wI%d)"%(IG[j][0],c,j,j)))+"\n"
        s+="noncomputable def nl%s : ℤ := %s\n"%(c,num(NL[k]))
    s+="\n"
    for q,(k,c) in enumerate(zip(sel,lt)):
        P="P"+c
        pc="".join(".cons v%s%d.%d ("%(suf,j,q+1) if j<len(CH)-1 else ".cons v%s%d.%d .nil"%(suf,j,q+1) for j in range(len(CH)))+")"*(len(CH)-1)
        pi="".join(".cons w%s%d.%d ("%(suf,j,q+1) if j<len(IG)-1 else ".cons w%s%d.%d .nil"%(suf,j,q+1) for j in range(len(IG)))+")"*(len(IG)-1)
        s+="theorem hL%s : linZ (evz tab) (%s.map fun x => %d * x) RS = nl%s := by decide +kernel\n"%(c,P,DD[k],c)
        s+=wrap("theorem h0%s : nl%s = (%s : List ℤ).sum\n    + (%s : List ℤ).sum := by decide +kernel"%(c,c,lst(range(len(CH)),lambda j:"n%s%d"%(c,j)),lst(range(len(IG)),lambda j:"i%s%d"%(c,j))))+"\n"
        s+=wrap("theorem hc%s : List.Forall₂ (fun c N => chZ tab BL M%s c = N) pcl\n    %s :="%(c,c,lst(range(len(CH)),lambda j:"n%s%d"%(c,j))))+"\n"+tw(pc,94).replace("\n","\n  ").join(["  ","\n\n"])
        s+=wrap("theorem hi%s : List.Forall₂ (fun g N => linZ (idZ tab g.1) g.2.1 g.2.2 = N) ig%s\n    %s :="%(c,c,lst(range(len(IG)),lambda j:"i%s%d"%(c,j))))+"\n"+tw(pi,94).replace("\n","\n  ").join(["  ","\n\n"])
        s+="/-- **the certificate for `q%d`** -/\nnoncomputable def crt%s : Crt %s :=\n  crt_of tab_ok (RS := RS) (by decide) (by decide +kernel) (by decide +kernel) BL_ok pcl_perm\n    (D := %d) (by decide) (by decide) ps%s (ig := ig%s) (by decide +kernel) hL%s hc%s hi%s\n    h0%s (AL := %d) (by decide +kernel) (by decide +kernel)\n\n"%(FILES[k],c,P,DD[k],c,c,c,c,c,c,AL)
    s+=END.lstrip("\n"); write("Crt"+suf,s)
