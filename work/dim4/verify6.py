"""Exact verification for the bound in four dimensions.  Python standard library only (and ../round2/verify3.py).

    python3 verify6.py

(1) q(theta) R4 >= 0 for q = q1, q2, q3, q4:  the certificates are checked by check_inequality of verify3.py.  Three things are different in dimension 4:
    the gauge identity has -4 instead of -3, the symmetric traceless tensors have trace part 1/4 instead of 1/3, and only the types 0, 1, S2, A2 are allowed.
(2) Phi(k) = sum_i c_i (q_i(theta) g)(al_i/k) >= exp(2(1-k)) for all k > 0,  g(x) = 1+x - 1/(1+x) - 2 ln(1+x),  with rational intervals.
    Result: beta4 = sum_i c_i q_i(2) al_i^2, and N_A(V) <= beta4/(32 pi^2) int V^2 for every magnetic field.
(3) The same with q3, q4 and Phi0(k) >= 1 for k <= 1, Phi0(k) >= 0 for k >= 1.  Result: N(V) <= beta0/(32 pi^2) int V^2 without a field."""
import sys, os, json, time, itertools
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'round2'))
import verify3 as V
from verify3 import Iv, log, poly, deriv

# ---------- (1) changes for d = 4
gauge3 = V.gauge
def gauge4(m, E): o = gauge3(m, E); V.add(o, V.canon(m, E), Fr(-1)); return o
V.gauge = gauge4                                                  # [x_j,P_j] summed over j gives -4
K3 = V.KER
V.KER = {'0': K3['0'], '1': K3['1'], 'A2': K3['A2'], 'S2': (2, [(Fr(1, 2), ((0, 2), (1, 3))), (Fr(1, 2), ((0, 3), (1, 2))), (Fr(-1, 4), ((0, 1), (2, 3)))])}
def check_kernels(d=4):
    for name, (n, terms) in V.KER.items():
        idx = list(itertools.product(range(d), repeat=n)); N = range(len(idx))
        M = [[sum((c for c, pairs in terms if all((i+j)[a] == (i+j)[b] for a, b in pairs)), Fr(0)) for j in idx] for i in idx]
        assert all(M[i][j] == M[j][i] and sum(M[i][k]*M[k][j] for k in N) == M[i][j] for i in N for j in N), name       # orthogonal projection
        if name == 'A2': assert all(M[i][idx.index(j)]+M[i][idx.index(j[::-1])] == 0 for i in N for j in idx)            # kills symmetric tensors

# ---------- (2) one variable
def Qpoly(p):
    """p(theta) g = p_0 g + x Q(t), t = x/(1+x):  theta g = x t^2,  theta (x q(t)) = x (q + t(1-t) q')"""
    q = [Fr(0), Fr(0), Fr(1)]; Q = [Fr(0)]*(len(p)+2)
    for c in p[1:]:
        for i, x in enumerate(q): Q[i] += c*x
        n = [Fr(0)]*(len(q)+1)
        for i, x in enumerate(q): n[i] += x+i*x; n[i+1] -= i*x
        q = n
    assert Q[0] == Q[1] == 0; return Q
def m0(x):                                                        # g(x)/x^3 = int_0^1 r^2/(1+xr)^2 dr, decreasing and convex in x
    if x < Fr(1, 1 << 12): return Iv(Fr(1, 3)-x/2, Fr(1, 3)-x/2+Fr(3, 5)*x*x)
    return (x+x/(1+x)-2*log(1+x))*Iv(1/x**3)
def m1(x):                                                        # its derivative 1/(x(1+x)^2) - 3 m0/x
    if x < Fr(1, 1 << 12): return Iv(Fr(-1, 2)+Fr(6, 5)*x-2*x*x, Fr(-1, 2)+Fr(6, 5)*x)
    return Iv(1/(x*(1+x)**2))-3*m0(x)*Iv(1/x)
cache = {}
def at(f, x):
    if (f, x) not in cache: cache[f, x] = f(x)
    return cache[f, x]
def exp_up(z):                                                    # upper bound of exp(z), z rational
    if z < 0: return 1/exp_low(-z)
    n = 1
    while z/n > Fr(1, 2): n *= 2
    w = z/n; s = Fr(1); t = Fr(1)
    for k in range(1, 14): t = t*w/k; s += t
    s = V.ce(s+2*t*w/14)
    while n > 1: s = V.ce(s*s); n //= 2
    return s
def exp_low(z):
    n = 1
    while z/n > Fr(1, 2): n *= 2
    w = z/n; s = Fr(1); t = Fr(1)
    for k in range(1, 14): t = t*w/k; s += t
    s = V.fl(s)
    while n > 1: s = V.fl(s*s); n //= 2
    return s
def check_onevar(fn, ps, count=False):
    """count=False: Phi(k) >= exp(2(1-k)) for all k > 0.   count=True: Phi(k) >= 1 for 0 < k <= 1 and Phi(k) >= 0 for k >= 1"""
    J = json.load(open(fn)); atoms = []; beta = Fr(0)
    for i, al, c in J['atoms']:
        p = ps[i-1]; al, c = Fr(al), Fr(c); assert al > 0 and c > 0; Q = Qpoly(p); atoms.append((p[0], Q, Q[2:], deriv(Q[2:]), al, c)); beta += c*al*al*sum(x*2**k for k, x in enumerate(p))
    def h(lo, hi):                                                # range over y in [lo,hi] of F(y) = y^-3 sum c (p(theta)g)(al y) and of F'
        f = Iv(0); d = Iv(0)
        for p0, Q, q, dq, al, c in atoms:
            a, b = al*lo, al*hi; u = Iv(1/(1+b), 1/(1+a)); u2 = Iv(u.a**2, u.b**2); u3 = Iv(u.a**3, u.b**3); u4 = Iv(u.a**4, u.b**4); T = Iv(a/(1+a), b/(1+b))
            M = at(m0, a).hull(at(m0, b)); M1 = at(m1, a).hull(at(m1, b)); r = poly(q, T)
            f = f+c*al**3*(p0*M+u2*r); d = d+c*al**4*(p0*M1-2*u3*r+u4*poly(dq, T))          # x Q(t)/x^3 = u^2 q(t),  u' = -u^2, t' = u^2
        return f, d
    def E(lo, hi):                                                # upper bound of y^-3 exp(2-2/y) on [lo,hi]: increasing up to y = 2/3, then decreasing
        y = min(max(Fr(2, 3), lo), hi)
        return Fr(0) if y == 0 else exp_up(2-2/y)/y**3 if y >= Fr(1, 64) else Fr(1, 1 << 100)    # e^2 2^18 e^-128 < 2^-100
    def big(lo, hi):
        mid = (lo+hi)/2; v = h(mid, mid)[0]; d = h(lo, hi)[1]
        if not count: return (v+d*Iv(lo-mid, hi-mid)).a > E(lo, hi)
        if hi <= 1: return (v+d*Iv(lo-mid, hi-mid)).a >= 0          # k >= 1
        assert lo >= 1; v = v-Iv(1/mid**3); d = d+Iv(3/hi**4, 3/lo**4); return (v+d*Iv(lo-mid, hi-mid)).a >= 0      # F(y) - y^-3
    e2 = exp_up(Fr(2))
    def small(lo, hi):                                            # k in [lo,hi]: k Phi(k) - k e^2 > 0;  k g(al/k) = al + k t - 2 L, L = k ln(1+al/k) increasing in k
        f = -Iv(lo, hi)*Iv(e2)
        for p0, Q, q, dq, al, c in atoms:
            t = Iv(al/(hi+al), al/(lo+al)); L = Iv(0 if lo == 0 else (lo*log(1+al/lo)).a, (hi*log(1+al/hi)).b); f = f+c*(p0*(Iv(al)+Iv(lo, hi)*t-2*L)+al*poly(Q, t))
        return f.a > 0
    def prove(lo, hi, test):
        st = [(Fr(lo), Fr(hi))]; k = 0
        while st:
            l, r = st.pop(); k += 1; assert k < 10**5, "no proof found near %s" % float(l)
            if not test(l, r): mid = (l+r)/2; st += [(l, mid), (mid, r)]
        return k
    n1 = prove(0, 1, big)+prove(1, 16, big); n2 = prove(0, Fr(1, 16), small); return beta, n1, n2

if __name__ == "__main__":
    t0 = time.time(); check_kernels(); c = os.path.join(HERE, 'certs'); ps = []; ps0 = []
    for f, L in (('ineq_41.json', ps), ('ineq_42.json', ps), ('ineq_43.json', ps0), ('ineq_44.json', ps0)):
        J = json.load(open(os.path.join(c, f))); assert J['d'] == 4 and all(B['type'] in V.KER for B in J['blocks'])
        L.append(V.check_inequality(os.path.join(c, f)))
    beta, n1, n2 = check_onevar(os.path.join(c, 'onevar_d4.json'), ps)
    print("  Phi(k) >= exp(2(1-k)) for all k > 0: proved on %d + %d intervals" % (n1, n2))
    print("with a field:    beta4 = %s = %.8f,  C = beta4/(32 pi^2) = %.10f" % (beta, float(beta), float(beta)/(32*3.141592653589793**2))); assert beta < Fr(41251, 10000)
    beta0, n1, n2 = check_onevar(os.path.join(c, 'onevar_d4_count.json'), ps0, True)
    print("  Phi0(k) >= 1 for k <= 1 and >= 0 for k >= 1: proved on %d + %d intervals" % (n1, n2))
    print("without a field: beta0 = %s = %.8f,  C = %.10f" % (beta0, float(beta0), float(beta0)/(32*3.141592653589793**2))); assert beta0 < beta
    print("ALL CHECKS PASSED   (%.0f s)" % (time.time()-t0))
