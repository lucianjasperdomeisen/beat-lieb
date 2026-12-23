"""Exact verification of certificates for inequalities p(theta) R >= 0 and of the constant that follows.  Python standard library only.

    python3 verify3.py INEQUALITY.json [INEQUALITY.json ...] ONEVARIABLE.json

Written independently of the programs that found the certificates.  Every number is an integer or a Fraction.

WORDS.  u = E G and P_j = E^(-1/2) d_j.  A word is a cyclic product with m factors u and e pairs of letters P_j...P_j summed over j=1,2,3.
The gaps between neighbouring u's are numbered 0..m-1, gap g sits in front of u number g.  Letters in the same gap commute, so a word is
(m, list of pairs of gaps).  Rotations and reflections of the cyclic product do not change the trace; canon() picks one representative.
A combination of words is a dict  word -> Fraction."""
import sys, json, time, itertools
from fractions import Fraction as Fr

SYM = {}
def symmetries(m):                                                # the 2m rotations and reflections of the gaps, as tables (a,b) -> ordered pair of images
    if m not in SYM:
        SYM[m] = []
        for s in (1, -1):
            for r in range(m):
                im = [(s*a+r) % m for a in range(m)]; SYM[m].append({(a, b): (min(im[a], im[b]), max(im[a], im[b])) for a in range(m) for b in range(m)})
    return SYM[m]
CANON = {}
def canon(m, pairs):
    key = (m, tuple(sorted(pairs)))
    if key not in CANON: CANON[key] = (m, min(tuple(sorted([t[p] for p in key[1]])) for t in symmetries(m)))
    return CANON[key]

def add(f, word, c):
    if c:
        v = f.get(word, 0)+c
        if v: f[word] = v
        else: del f[word]

def admissible(word): return word[0] >= len(word[1])+1            # m >= e+1: the word minus its value at V=0 is trace class

# ---------- insertion of a new gap behind u number g: gap numbers > g move up by one, the new gap is g+1
def after(g, pairs): return [(a+(a > g), b+(b > g)) for a, b in pairs]

def theta(f):                                                     # alpha d/d alpha modulo Euler terms:  w -> -e w - sum_g w(u_g -> u P_a P_a u)
    o = {}
    for (m, E), c in f.items():
        add(o, (m, E), -len(E)*c)
        for g in range(m): add(o, canon(m+1, after(g, E)+[(g+1, g+1)]), -c)
    return o

def gauge(m, E):                                                  # sum_j tr [sqrt(E) x_j, W_j] ,  W_j = word with pairs E and one free letter P_j in gap 0
    o = {}; add(o, canon(m, E), Fr(-3))                           # [x_j,P_i] = -delta_ij  on the free letter
    for g in range(m): add(o, canon(m+1, after(g, E)+[(0, g+1)]), Fr(-2))      # [x_j,u] = -2 u P_j u   (gap 0 stays gap 0)
    for n, (a, b) in enumerate(E):                                # [x_j,.] on either letter of a pair: the other letter is paired with the free one
        rest = list(E[:n])+list(E[n+1:]); add(o, canon(m, rest+[(0, a)]), Fr(-1)); add(o, canon(m, rest+[(0, b)]), Fr(-1))
    return o

def euler(m, E):                                                  # E d/dE:  u -> u-u^2, P -> -P/2
    o = {}; add(o, canon(m, E), Fr(m-len(E)))
    for g in range(m): add(o, canon(m+1, after(g, E)), Fr(-1))
    return o

def minus(f, g):
    o = dict(f)
    for w, c in g.items(): add(o, w, -c)
    return o

def identity(rec):
    t, m, E, E0, _ = rec; E = [tuple(e) for e in E]; E0 = None if E0 is None else [tuple(e) for e in E0]
    assert isinstance(m, int) and m >= 1 and all(0 <= a < m and 0 <= b < m for a, b in E+(E0 or []))
    if t == 'G':                                                  # allowed alone if m >= e_W+2, for m = e_W+1 only differences of two words with the same (m,e_W)
        if E0 is None: assert m >= len(E)+2; return gauge(m, E)
        assert m == len(E)+1 and len(E0) == len(E); return minus(gauge(m, E), gauge(m, E0))
    assert t == 'E' and m >= len(E)+1 and len(E0) == len(E); return minus(euler(m, E), euler(m, E0))

# ---------- tensor types.  Kernel of a positive semidefinite isotropic form on n free indices: list of (coefficient, pairing of the 2n slots), slots 0..n-1 belong to X, n..2n-1 to Y
def kernels():
    K = {'0': (0, [(Fr(1), ())]), '1': (1, [(Fr(1), ((0, 1),))])}
    s2 = [(Fr(1, 2), ((0, 2), (1, 3))), (Fr(1, 2), ((0, 3), (1, 2)))]
    K['S2'] = (2, s2+[(Fr(-1, 3), ((0, 1), (2, 3)))]); K['A2'] = (2, [s2[0], (Fr(-1, 2), s2[1][1])])
    sg = lambda p: (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3)); perm = list(itertools.permutations(range(3)))
    pr = ((0, 1), (0, 2), (1, 2)); rest = lambda q: ({0, 1, 2}-set(q)).pop()
    K['S3'] = (3, [(Fr(1, 6), tuple((i, 3+p[i]) for i in range(3))) for p in perm]+[(Fr(-1, 15), (a, (rest(a), 3+rest(b)), (3+b[0], 3+b[1]))) for a in pr for b in pr])
    K['A3'] = (3, [(Fr(sg(p), 6), tuple((i, 3+p[i]) for i in range(3))) for p in perm])
    M = [(Fr(1, 4), ((0, 3), (1, 4), (2, 5))), (Fr(-1, 4), ((0, 3), (1, 5), (2, 4)))]
    M += [(Fr(s, 8), (a, (rest(a), 3+rest(b)), (3+b[0], 3+b[1]))) for a, b, s in ((pr[0], pr[0], -1), (pr[1], pr[0], 1), (pr[0], pr[1], 1), (pr[1], pr[1], -1))]
    K['M3'] = (3, M+[(Fr(-sg(p), 12), tuple((i, 3+p[i]) for i in range(3))) for p in perm]); return K
KER = kernels()
def check_kernels():
    """each kernel is c times an orthogonal projection (c>0), and the types A2, A3, M3 kill symmetric tensors"""
    for name, (n, terms) in KER.items():
        idx = list(itertools.product(range(3), repeat=n)); N = len(idx)
        M = [[sum((c for c, pairs in terms if all((i+j)[a] == (i+j)[b] for a, b in pairs)), Fr(0)) for j in idx] for i in idx]
        assert all(M[i][j] == M[j][i] for i in range(N) for j in range(N))
        M2 = [[sum(M[i][k]*M[k][j] for k in range(N) if M[i][k]) for j in range(N)] for i in range(N)]
        c = next(M2[i][i]/M[i][i] for i in range(N) if M[i][i]); assert c > 0 and all(M2[i][j] == c*M[i][j] for i in range(N) for j in range(N))
        if name in ('A2', 'A3', 'M3'):
            pos = {i: k for k, i in enumerate(idx)}
            for i in range(N):
                for j in idx: assert sum(M[i][pos[q]] for q in itertools.permutations(j)) == 0

# ---------- squares.  A monomial X = [t, free, pairs]: P's in gaps 0..t separated by t factors u; free[i] = gap of the i-th free letter.
def gram(form, l, r, kind, X, Y):
    """words of  sum_I tr u^l X_I u^r Y_I^*   (form uXu)   or   sum_I tr u^l X_I (u - u^2 + u P_a P_a u) Y_I^*   (form V),  X_I,Y_I projected with the kernel"""
    tx, fx, ex = X; ty, fy, ey = Y; n, terms = KER[kind]; assert len(fx) == len(fy) == n
    o = {}; sign = (-1)**(len(fy)+2*len(ey))                      # Y^* = (-1)^(number of letters) * reversed product
    middle = [(r, None, Fr(1))] if form == 'uXu' else [(1, None, Fr(1)), (2, None, Fr(-1)), (2, 1, Fr(1))]
    for q, loop, c0 in middle:                                    # q factors u between X and Y^*, possibly P_a P_a between them
        m = tx+q+ty+l; gx = lambda g: g % m; gy = lambda g: (tx+q+ty-g) % m
        base = [(gx(a), gx(b)) for a, b in ex]+[(gy(a), gy(b)) for a, b in ey]+([(tx+1, tx+1)] if loop else [])
        slot = [gx(g) for g in fx]+[gy(g) for g in fy]
        for c, pairs in terms: add(o, canon(m, base+[(slot[a], slot[b]) for a, b in pairs]), sign*c0*c)
    return o

def positive_definite(Z):
    """Z symmetric (Fractions).  Scale rows and columns by powers of 2 so that the diagonal is between 1 and 4.  Compare with a dyadic matrix D: if every row sum of |Z-D| is <= eps and D-eps
    is positive definite, so is Z.  D-eps is checked by integer Gaussian elimination (Bareiss): all leading principal minors are positive."""
    n = len(Z); s = []
    for i in range(n):
        if Z[i][i] <= 0: return False
        k = 0
        while Z[i][i]*Fr(4)**k < 1: k += 1
        while Z[i][i]*Fr(4)**k >= 4: k -= 1
        s.append(Fr(2)**k)
    q = 2**70; Y = [[Z[i][j]*s[i]*s[j]*q for j in range(n)] for i in range(n)]; D = [[y.__round__() for y in row] for row in Y]
    eps = max(sum(abs(Y[i][j]-D[i][j]) for j in range(n)) for i in range(n)); eps = -((-eps.numerator)//eps.denominator)
    for i in range(n): D[i][i] -= eps
    prev = 1
    for k in range(n):
        if D[k][k] <= 0: return False                             # leading principal minors
        for i in range(k+1, n):
            for j in range(k+1, i+1): D[i][j] = (D[i][j]*D[k][k]-D[i][k]*D[j][k])//prev
            for j in range(k+1, i+1): D[j][i] = D[i][j]
        prev = D[k][k]
    return True

def check_inequality(fn):
    """p(theta) R >= 0 for p(theta) = sum p_k theta^k:   sum_k p_k theta^k r  =  sum of squares  +  gauge and Euler identities"""
    t0 = time.time(); J = json.load(open(fn)); p = [Fr(x) for x in J['p']]
    r = {}; add(r, canon(2, [(0, 1)]), Fr(1)); add(r, canon(2, [(0, 0)]), Fr(-1))         # r = (1/2) tr [P_j,u][P_j,u]
    total = {}
    for c in p:
        for w, x in r.items(): add(total, w, c*x)
        r = theta(r)
    sizes = []; words = set(total)
    for B in J['blocks']:
        form, kind, l, rr = B['form'], B['type'], B['l'], B['r']; assert (form == 'uXu' and l in (0, 1) and rr in (0, 1)) or (form == 'V' and l == 0)
        mons = [(t, tuple(f), tuple(map(tuple, e))) for t, f, e in B['monomials']]; assert all(0 <= g <= t for t, f, e in mons for g in list(f)+[x for y in e for x in y])
        rows = [{int(i): Fr(x) for i, x in row.items()} for row in B['rows']]; Z = [[Fr(x) for x in z] for z in B['Z']]; n = len(rows); assert len(Z) == n
        for t, f, e in mons: k = len(f)+2*len(e); assert (2*t+l+rr >= k+1 if form == 'uXu' else 2*t >= k)      # Step 15: every square is trace class
        Z = [[Z[max(i, j)][min(i, j)] for j in range(n)] for i in range(n)]
        if kind in ('0', '1', 'S2', 'S3'):                        # every row vanishes for constant V: coefficient sum 0 for each number of u's and each number of letters
            for row in rows:
                s = {}
                for i, x in row.items(): key = (mons[i][0], len(mons[i][1])+2*len(mons[i][2])); s[key] = s.get(key, 0)+x
                assert not any(s.values())
        assert positive_definite(Z); N = len(mons)
        ZK = [{} for _ in range(n)]                               # W = K^T Z K, entry by entry
        for a in range(n):
            tmp = ZK[a]
            for b in range(n):
                z = Z[a][b]
                if z:
                    for j, y in rows[b].items(): tmp[j] = tmp.get(j, 0)+z*y
        col = {}
        for a in range(n):
            for i, x in rows[a].items(): col.setdefault(i, []).append((a, x))
        for i in range(N):
            for j in range(i, N):
                x = sum((y*ZK[a].get(j, 0) for a, y in col.get(i, ())), Fr(0))
                if x:
                    for w, c in gram(form, l, rr, kind, mons[i], mons[j]).items(): assert admissible(w); words.add(w); add(total, w, -c*x*(1 if i == j else 2))
        sizes.append(n)
    for rec in J['identities']:
        c = Fr(rec[4])
        for w, x in identity(rec).items(): assert admissible(w); words.add(w); add(total, w, -c*x)
    assert not total, "identity fails: %d words left" % len(total)
    print("  %s: p(theta) R >= 0 verified for p = (%s) (coefficients of 1, theta, theta^2, ...); %d blocks (largest %d, sum %d), %d identities, %d words with up to %d u's and %d pairs, %.0f s" % (fn, ', '.join(J['p']), len(sizes), max(sizes), sum(sizes), len(J['identities']), len(words), max(m for m, E in words), max(len(E) for m, E in words), time.time()-t0), flush=True)
    return p

# ---------- one-variable inequality with rational interval arithmetic (outward rounding to multiples of 2^-PREC)
PREC = 110; ONE = 1 << PREC
def fl(x): return Fr((x.numerator*ONE)//x.denominator, ONE)
def ce(x): return Fr(-((-x.numerator*ONE)//x.denominator), ONE)
class Iv:
    __slots__ = ('a', 'b')
    def __init__(s, a, b=None): b = a if b is None else b; s.a = fl(Fr(a)); s.b = ce(Fr(b))
    def __add__(s, o): o = o if isinstance(o, Iv) else Iv(o); return Iv(s.a+o.a, s.b+o.b)
    __radd__ = __add__
    def __neg__(s): return Iv(-s.b, -s.a)
    def __sub__(s, o): o = o if isinstance(o, Iv) else Iv(o); return Iv(s.a-o.b, s.b-o.a)
    def __rsub__(s, o): return Iv(o)-s
    def __mul__(s, o): o = o if isinstance(o, Iv) else Iv(o); p = (s.a*o.a, s.a*o.b, s.b*o.a, s.b*o.b); return Iv(min(p), max(p))
    __rmul__ = __mul__
    def hull(s, o): return Iv(min(s.a, o.a), max(s.b, o.b))
LOG2 = None
def log(x):                                                       # enclosure of ln x, x > 0 rational:  x = 2^k z, 2/3 <= z <= 4/3, ln z = 2 artanh((z-1)/(z+1))
    global LOG2
    def small(z):
        t = (z-1)/(z+1); t2 = Iv(t*t); p = Iv(t); s = Iv(0); k = 0
        while True:
            s = s+p*Fr(1, 2*k+1); p = p*t2; k += 1; mx = max(abs(p.a), abs(p.b))
            if mx < Fr(1, 1 << 95): e = 2*mx; return 2*(s+Iv(-e, e))       # tail < mx/(1-t^2) < 2 mx since |t| <= 1/3
    if LOG2 is None: LOG2 = -small(Fr(3, 4))-small(Fr(2, 3))       # ln 2 = -(ln 3/4 + ln 2/3)
    k = 0
    while x > Fr(4, 3): x /= 2; k += 1
    while x < Fr(2, 3): x *= 2; k -= 1
    return small(Fr(x))+LOG2*k
def m0(x):                                                        # (x - ln(1+x))/x^2 at a rational point x >= 0
    if x == 0: return Iv(Fr(1, 2))
    if x < Fr(1, 1 << 12): return Iv(Fr(1, 2)-x/3, Fr(1, 2)-x/3+x*x/4)
    return (x-log(1+x))*Iv(1/(x*x))
def m1(x):                                                        # its derivative 1/(x(1+x)) - 2 m0/x
    if x == 0: return Iv(Fr(-1, 3))
    if x < Fr(1, 1 << 12): return Iv(Fr(-1, 3)+x/2-3*x*x/5, Fr(-1, 3)+x/2)
    return Iv(1/(x*(1+x)))-2*m0(x)*Iv(1/x)
cache = {}
def ends(f, x):
    if (f, x) not in cache: cache[f, x] = f(x)
    return cache[f, x]
def tail(p):
    """polynomial Q with  p(theta) rho = p_0 rho + x Q(t),  t = x/(1+x):  theta rho = x (t/2 - t^2),  theta (x q(t)) = x (q + t(1-t) q')"""
    q = [Fr(0), Fr(1, 2), Fr(-1)]; Q = [Fr(0)]*(len(p)+2)
    for c in p[1:]:
        for i, x in enumerate(q): Q[i] += c*x
        n = [Fr(0)]*(len(q)+1)
        for i, x in enumerate(q): n[i] += x+i*x; n[i+1] -= i*x
        q = n
    assert Q[0] == 0; return Q
def poly(Q, T):                                                   # range of the polynomial on the interval T: mean value form
    mid = (T.a+T.b)/2; v = Fr(0)
    for c in reversed(Q): v = v*mid+c
    d = Iv(0)
    for i in range(len(Q)-1, 0, -1): d = d*T+i*Q[i]
    return Iv(v)+d*Iv(T.a-mid, T.b-mid)
def deriv(Q): return [i*Q[i] for i in range(1, len(Q))]
def h2(lo, hi, p0, Q1, D1):                                       # range of p(theta)rho/x^2 and of its derivative on [lo,hi]:  p_0 (u - 3/2 m0) + u Q1(t),  u = 1/(1+x), t = x u, Q1(t) = Q(t)/t;  m0 is decreasing, m1 increasing, since m0 = int_0^1 s/(1+xs) ds
    u = Iv(1/(1+hi), 1/(1+lo)); u2 = Iv(u.a**2, u.b**2); T = Iv(lo/(1+lo), hi/(1+hi)); M = ends(m0, lo).hull(ends(m0, hi)); M1 = ends(m1, lo).hull(ends(m1, hi)); q = poly(Q1, T); h = Fr(3, 2)
    return p0*(u-h*M)+u*q, p0*(-u2-h*M1)+u2*(u*poly(D1, T)-q)
def check_onevar(fn, ps):
    """Phi(k) = A n/(k(k+n^2)) - sum_i c_i (p_i(theta) rho)(al_i/k)  satisfies  Phi >= 1 on (0,1],  Phi >= 0 on [1,oo)"""
    t0 = time.time(); J = json.load(open(fn)); n = J['n']; A = Fr(J['A']); at = []
    for i, al, c in J['atoms']:                                   # i = number of the inequality on the command line, from 1
        assert isinstance(i, int) and 1 <= i <= len(ps); p = ps[i-1]; Q = tail(p); Q1 = Q[1:]; al, c = Fr(al), Fr(c); assert al > 0 and c > 0; at.append((p[0], Q, Q1, deriv(Q1), al, c))
    assert isinstance(n, int) and n > 0
    def g(lo, hi, sub):                                           # y=1/k:  k^2 Phi = A n/(1+n^2 y) - sum c al^2 h(al y);  minus 1/y^2 if sub
        z = Iv(1/(1+n*n*hi), 1/(1+n*n*lo)); f = A*n*z; d = -(A*n**3)*Iv(z.a**2, z.b**2)
        for p0, Q, Q1, D1, al, c in at: v, w = h2(al*lo, al*hi, p0, Q1, D1); f = f-c*al*al*v; d = d-c*al**3*w
        if sub: f = f-Iv(1/hi**2, 1/lo**2); d = d+Iv(2/hi**3, 2/lo**3)
        return f, d
    def small(lo, hi):                                            # k Phi - k on [lo,hi] in (0,1]:  k (p(theta)rho)(al/k) = p_0 (al t - 3/2 (al - L)) + al Q(t),  t = al/(k+al),  L = k ln(1+al/k), increasing in k, 0 at k = 0
        f = Iv(A*n/(hi+n*n), A*n/(lo+n*n))-Iv(lo, hi)
        for p0, Q, Q1, D1, al, c in at:
            t = Iv(al/(hi+al), al/(lo+al)); L = Iv(0 if lo == 0 else (lo*log(1+al/lo)).a, (hi*log(1+al/hi)).b)
            f = f-c*(p0*(al*t-Fr(3, 2)*(al-L))+al*poly(Q, t))
        return f
    def prove(lo, hi, test):
        st = [(Fr(lo), Fr(hi))]; k = 0
        while st:
            l, r = st.pop(); k += 1; assert k < 10**5, "no proof found near %s" % float(l)
            if not test(l, r): mid = (l+r)/2; st += [(l, mid), (mid, r)]
        return k
    def mean(sub):
        def test(l, r):
            mid = (l+r)/2; v = g(mid, mid, sub)[0]; d = g(l, r, sub)[1]; return (v+d*Iv(l-mid, r-mid)).a > 0
        return test
    k1 = prove(0, 1, mean(False)); k2 = prove(1, 16, mean(True)); k3 = prove(0, Fr(1, 16), lambda l, r: small(l, r).a > 0)
    print("  %s: Phi >= 0 on [1,oo) (%d intervals), Phi >= 1 on [1/16,1] (%d) and on (0,1/16] (%d), %.1f s" % (fn, k1, k2, k3, time.time()-t0)); return A

if __name__ == "__main__":
    if sys.argv[1] == '-i':                                       # only the inequalities
        check_kernels(); [check_inequality(f) for f in sys.argv[2:]]; sys.exit()
    check_kernels(); print("  tensor kernels: positive multiples of orthogonal projections"); ps = [check_inequality(f) for f in sys.argv[1:-1]]; A = check_onevar(sys.argv[-1], ps)
    lo, hi = Fr(31415926535897932, 10**16), Fr(31415926535897933, 10**16)      # pi
    print("ALL CHECKS PASSED.  N(V) <= C int V^(3/2) with C = %s/(4 pi) in [%.10f, %.10f];  in units of 1/(6 pi^2): %.6f" % (A, float(A/4/hi)-1e-11, float(A/4/lo)+1e-11, float(A*3*lo/2)))
