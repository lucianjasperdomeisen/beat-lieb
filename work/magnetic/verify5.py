"""Exact verification of the computer part of proof5.tex (magnetic fields).  Python standard library only.

    python3 -B verify5.py            uses certs/ineq_m1.json, certs/ineq_m2.json, certs/onevar_mag.json and ../round2/verify3.py

1. The two inequalities q_1(theta) R >= 0 and q_2(theta) R >= 0: exact identities, checked by check_inequality of verify3.py (the program of the second paper, unchanged).
2. The function of one variable:  Psi(k) = A n/(k(k+n^2)) - sum_i c_i (q_(i)(theta) rho)(al_i/k)  satisfies  Psi(k) >= exp(s(1-k))  for all k > 0.
Every number is an integer, a Fraction, or an interval with rational end points."""
import sys, os, json, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'round2'))
import verify3 as S
from verify3 import Iv

def exp(x):                                                       # enclosure of e^x, x rational:  e^x = (e^(x/2^k))^(2^k) with |x/2^k| <= 1/4
    x = Fr(x)
    if x < -300: return Iv(0, Fr(1, 1 << 400))                    # e^-300 < 2^-400, because e^3 > 2^4
    k = 0; z = x
    while abs(z) > Fr(1, 4): z /= 2; k += 1
    p = Iv(1); s = Iv(0); Z = Iv(z)
    for j in range(40): s = s+p; p = p*Z*Fr(1, j+1)
    e = 2*max(abs(p.a), abs(p.b)); s = s+Iv(-e, e)                # remainder of the series: at most |z^40/40!|/(1-|z|/41) < 2 |z^40/40!|
    for _ in range(k): assert s.a >= 0; s = Iv(s.a*s.a, s.b*s.b)
    return s

def point(t):                                                     # y^(-q) e^(s(1-1/y)) at a rational point y >= 0
    y, q, s = t; return Iv(0) if y == 0 else exp(s*(1-1/y))*Iv(1/y**q)
def bump(q, s, lo, hi):                                           # its range on [lo,hi]:  increasing for y <= s/q, then decreasing
    r = S.ends(point, (lo, q, s)).hull(S.ends(point, (hi, q, s))); top = Fr(s, q)
    return r.hull(S.ends(point, (top, q, s))) if lo < top < hi else r

def check_onevar(fn, ps):
    t0 = time.time(); J = json.load(open(fn)); n = J['n']; A = Fr(J['A']); s = Fr(J['s']); at = []
    for i, al, c in J['atoms']:                                   # i = number of the inequality, from 1
        assert isinstance(i, int) and 1 <= i <= len(ps); p = ps[i-1]; Q = S.tail(p); Q1 = Q[1:]; al, c = Fr(al), Fr(c); assert al > 0 and c > 0; at.append((p[0], Q, Q1, S.deriv(Q1), al, c))
    assert isinstance(n, int) and n > 0 and s > 0
    def g(lo, hi):                                                # y = 1/k:  k^2 (Psi - e^(s(1-k))) = A n/(1+n^2 y) - sum c al^2 h(al y) - y^-2 e^(s(1-1/y))  and its derivative;  h = q(theta)rho/x^2 as in verify3.py
        z = Iv(1/(1+n*n*hi), 1/(1+n*n*lo)); f = A*n*z; d = -(A*n**3)*Iv(z.a**2, z.b**2)
        for p0, Q, Q1, D1, al, c in at: v, w = S.h2(al*lo, al*hi, p0, Q1, D1); f = f-c*al*al*v; d = d-c*al**3*w
        return f-bump(2, s, lo, hi), d-bump(4, s, lo, hi)*Iv(s-2*hi, s-2*lo)      # d/dy [y^-2 e^(s(1-1/y))] = y^-4 e^(s(1-1/y)) (s - 2y)
    es = exp(s)
    def small(lo, hi):                                            # k Psi - k e^s on [lo,hi] in [0,1]:  k (q(theta)rho)(al/k) = q_0 (al t - 3/2 (al - L)) + al Q(t),  t = al/(k+al),  L = k ln(1+al/k), increasing in k, 0 at k = 0
        f = Iv(A*n/(hi+n*n), A*n/(lo+n*n))-Iv(lo, hi)*es
        for p0, Q, Q1, D1, al, c in at:
            t = Iv(al/(hi+al), al/(lo+al)); L = Iv(0 if lo == 0 else (lo*S.log(1+al/lo)).a, (hi*S.log(1+al/hi)).b)
            f = f-c*(p0*(al*t-Fr(3, 2)*(al-L))+al*S.poly(Q, t))
        return f
    def prove(lo, hi, test):
        st = [(Fr(lo), Fr(hi))]; k = 0
        while st:
            l, r = st.pop(); k += 1; assert k < 10**5, "no proof found near %s" % float(l)
            if not test(l, r): mid = (l+r)/2; st += [(l, mid), (mid, r)]
        return k
    def mean(l, r): mid = (l+r)/2; v = g(mid, mid)[0]; d = g(l, r)[1]; return (v+d*Iv(l-mid, r-mid)).a > 0
    k1 = prove(0, 16, mean); k2 = prove(0, Fr(1, 16), lambda l, r: small(l, r).a > 0)
    print("  %s: Psi(k) >= exp(%s(1-k)) for k >= 1/16 (%d intervals) and for 0 < k <= 1/16 (%d), %.1f s" % (os.path.basename(fn), s, k1, k2, time.time()-t0)); return A

if __name__ == "__main__":
    C = lambda f: os.path.join(HERE, 'certs', f); S.check_kernels(); ps = [S.check_inequality(C('ineq_m1.json')), S.check_inequality(C('ineq_m2.json'))]; A = check_onevar(C('onevar_mag.json'), ps)
    lo, hi = Fr(31415926535897932, 10**16), Fr(31415926535897933, 10**16)      # pi
    print("ALL CHECKS PASSED.  C_mag = %s/(4 pi) in [%.10f, %.10f];  in units of 1/(6 pi^2): %.6f" % (A, float(A/4/hi)-1e-11, float(A/4/lo)+1e-11, float(A*3*lo/2)))
