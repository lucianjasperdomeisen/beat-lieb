"""Checks for proof.tex.   python -B verify.py          (under a minute)

exact    : both certificates of the CLR constant, Steps 5 and 25 (the long one twice: positive coefficients, Sturm sequences);
           the algebra of Lemma 3, Steps 19 and 20, with the dimension d as a symbol
numerical: Lemma 3 (commutator identity), Lemma 2 (R = 1/2 int F dE) and Theorem 2 (P nondecreasing, below I/4pi)
           for V = exp(-|x|^2), without perturbation theory, by partial waves; the closed form of P for the sphere potential.
           The numerical part is a sanity check, not part of the proof.
"""
import numpy as np
import sympy as sp
from numpy.polynomial import legendre as Lg

Q = sp.Rational
k = sp.symbols("kappa", positive=True)
LIEB = 0.1156219174140979          # Lieb's constant, recomputed: (1/(6 pi^2)) * min_a sqrt(pi/a) / (e^-a - a E_1(a))


# ---------------------------------------------------------------- exact part
def hand_certificate():
    c = Q(34225, 729)
    psi = c * (k - 28) ** 2 / (k * (k + 4) ** 2 * (k + 36) ** 2)
    Pp = lambda a: (k - a) / (2 * sp.sqrt(a) * k * (k + a) ** 2)          # summand of P'(a)
    Ps = lambda a: sp.sqrt(a) / (k * (k + a))                            # summand of P(a)
    rhs = c / 8 * (Q(13, 54) * Ps(Q(36)) - Q(16, 3) * Pp(Q(36)) - 4 * Pp(Q(4)))
    assert sp.simplify(psi - rhs) == 0 and psi.subs(k, 1) == 1
    C = c / 8 * Q(13, 54) / (4 * sp.pi)
    assert C == Q(444925, 1259712) / sp.pi
    print("hand certificate:  C = %s = %.7f = %.6f L_cl" % (C, C.evalf(), (C * 6 * sp.pi**2).evalf()))
    assert C.evalf(30) < LIEB
    return C


SHARP = dict(rootN=100, B=Q(1397290889, 10**7), atoms=[
    (Q(219, 50), Q(12658559, 2 * 10**6)), (Q(76), Q(133732819, 10**7)), (Q(515), Q(267644257, 10**7)),
    (Q(2300), Q(216947997, 5 * 10**6)), (Q(6500), Q(422107787, 10**7)), (Q(10**4), Q(76596867, 10**7))])


def sharp_certificate():
    """k*Psi = B/(k+N) + sum b (a-k)/(k+a)^2 ;  needs k*Psi > k on (0,1], k*Psi > 0 on [1,oo)."""
    B, rN, atoms = SHARP["B"], SHARP["rootN"], SHARP["atoms"]
    assert all(b > 0 for _, b in atoms)
    g = B / (k + rN**2) + sum(b * (a - k) / (k + a) ** 2 for a, b in atoms)

    def positive(h, lo, hi):
        n, d = sp.fraction(sp.together(h))
        n, d = sp.Poly(sp.expand(n), k), sp.Poly(sp.expand(d), k)
        assert all(c > 0 for c in d.all_coeffs())                          # denominator > 0 for k >= 0
        return n.count_roots(lo, hi) == 0 and n.eval(lo + Q(1, 3)) > 0     # no zero in [lo,hi], positive inside
    assert positive(g - k, Q(0), Q(1)) and positive(g, Q(1), None)
    # the same without Sturm: numerator Q(X/Y) in homogeneous form, all coefficients positive on each piece of [0,oo)
    t, a, b = sp.symbols("tau"), [x for x, _ in atoms], [x for _, x in atoms]

    def coeffs(X, Y):
        q = [X + z * Y for z in a]
        e = B * q[5] * sp.prod([z**2 for z in q[:5]]) + sum(b[i] * (a[i] * Y - X) * sp.prod([q[j] ** 2 for j in range(6) if j != i]) for i in range(6))
        return sp.Poly(sp.expand(e), t).all_coeffs()
    pts = [Q(z) for z in ("0", "24.171", "215.83", "1259", "7700", "108000")]
    pieces = [coeffs(l + h * t, 1 + t) for l, h in zip(pts, pts[1:])] + [coeffs(pts[-1] + t, sp.Integer(1))]
    assert a[5] == rN**2 and all(len(c) == 12 and min(c) > 0 for c in pieces) and g.subs(k, 1) > 1 and min(a) > 1
    C = B / rN / (4 * sp.pi)
    print("sharp certificate: C = %.7f = %.6f L_cl   (Lieb %.7f = 6.846856 L_cl)" % (C.evalf(), (C * 6 * sp.pi**2).evalf(), LIEB))
    assert C.evalf(30) < Q(1112, 10**4)


def lemma3_exact():
    """Cyclic words in G and d_i: a word with m G's is a multigraph on m cyclic slots, one edge per contracted pair of d's."""
    d = sp.symbols("d")

    def tr(op):
        out = {}
        for w, c in op:
            n = w.index("G"); slot, pos = -1, {}
            for x in w[n:] + w[:n]:
                if x == "G": slot += 1
                else: pos.setdefault(x, []).append(slot)
            m = slot + 1; assert all(len(q) == 2 for q in pos.values())
            key = min(tuple(sorted(tuple(sorted((f * u + r) % m for u in q)) for q in pos.values())) for r in range(m) for f in (1, -1))
            out[m, key] = out.get((m, key), 0) + c
        return out

    def mul(*ops):
        r = [((), 1)]
        for o in ops: r = [(a + b, x * y) for a, x in r for b, y in o]
        return r
    G, D, C = [(("G",), 1)], (lambda i: [((i,), 1)]), (lambda i: [((i, "G"), 1), (("G", i), -1)])
    neg = lambda o: [(w, -c) for w, c in o]

    def x_commutator(op, j):                                                # sum_j [x_j, W_j]: G -> -2 G d_j G,  d_i -> -delta_ij
        out = []
        for w, c in op:
            for n, x in enumerate(w):
                rest = w[:n] + w[n + 1:]
                if x == "G": out.append((w[:n] + ("G", j, "G") + w[n + 1:], -2 * c))
                elif x == j: out.append((rest, -d * c))
                else: out.append((tuple(j if y == x else y for y in rest), -c))
        return out
    lam_derivative = lambda op: [t for w, c in op for n, x in enumerate(w) if x == "G" for t in ((w, -c), (w[:n] + ("G", "k", "k", "G") + w[n + 1:], -c))]
    ff = mul(C("i"), C("i")); f, a = tr(ff), tr(mul(C("i"), C("i"), D("j"), D("j"), G)); s = tr(mul(C("i"), D("i"), G, D("j"), C("j")))
    H = mul(D("i"), C("j")) + neg(mul(D("j"), C("i")))
    comb = lambda *z: {k_: v for k_ in set().union(*(q for _, q in z)) if (v := sp.expand(sum(c * q.get(k_, 0) for c, q in z))) != 0}
    assert comb((1, tr(x_commutator(mul(C("i"), H), "j"))), (1 - d, f), (8, s), (-8, a)) == {}      # tr[x_j,C_i H_ij] = (d-1) f - 8(s-a)
    assert comb((1, tr(lam_derivative(ff))), (2, f), (4, a)) == {}                                    # lam f' = -2f - 4a
    print("Lemma 3, exact:    tr[x_j, C_i H_ij] = (d-1) f - 8(s-a)  and  lam f' = -2f - 4a")


# ------------------------------------------------------------ numerical part
def gll(n):
    c = np.zeros(n + 1); c[n] = 1
    x = np.concatenate([[-1], np.sort(Lg.legroots(Lg.legder(c)).real), [1]]); p = Lg.legval(x, c)
    D = np.array([[0 if i == j else p[i] / (p[j] * (x[i] - x[j])) for j in range(n + 1)] for i in range(n + 1)])
    D[0, 0], D[n, n] = -n * (n + 1) / 4, n * (n + 1) / 4
    return x, 2 / (n * (n + 1) * p**2), D


def mesh(br, n):
    """spectral elements for u = r psi on (0,R]; returns r, weights, -d^2/dr^2 and d/dr in the orthonormal nodal basis"""
    x, w, D = gll(n); N = n * (len(br) - 1) + 1; r, m, K, W = np.zeros(N), np.zeros(N), np.zeros((N, N)), np.zeros((N, N))
    for e in range(len(br) - 1):
        h = (br[e + 1] - br[e]) / 2; s = slice(e * n, e * n + n + 1)
        r[s] = br[e] + h * (x + 1); m[s] += h * w; K[s, s] += (D.T * w) @ D / h; W[s, s] += w[:, None] * D
    q = 1 / np.sqrt(m[1:])
    return r[1:], m[1:], q[:, None] * K[1:, 1:] * q, q[:, None] * W[1:, 1:] * q


def sphere():
    """V = 4/(1+|x|^2)^2: kappa = n^2 - 1/4 with multiplicity n^2"""
    n = np.arange(1, 4 * 10**6, dtype=float); q = n * n - .25
    for al in (0.5, 4.0, 36.0):
        r = np.sqrt(al - .25); series = np.sum(n * n * np.sqrt(al) / (q * (q + al))) + np.sqrt(al) / n[-1]      # tail of the series ~ 1/n
        assert abs(series - np.pi * r / (2 * np.sqrt(al)) / np.tanh(np.pi * r)) < 1e-6 and series < np.pi / 2
    print("sphere potential:  closed form of P agrees with the series")


def lemma3(al=12.0, E=0.5, lmax=40):
    r, m, K, D = (z[:-1] if z.ndim == 1 else z[:-1, :-1] for z in mesh([0, .5, 1, 1.5, 2, 2.5, 3, 4, 5.5, 8, 12, 16, 20], 10))
    V, dV = np.exp(-r * r), -2 * r * np.exp(-r * r)

    def fy(lam, want_y=False):
        G = [np.linalg.inv(K + np.diag(l * (l + 1) / r**2 + lam * (al * V + E))) for l in range(lmax + 2)]; dU = (lam * al * dV)[:, None]; f = y = 0
        for l in range(lmax + 1):
            f += 2 * (l + 1) * np.sum((G[l] @ (dU * G[l + 1])) ** 2)
            if want_y:
                X = (l + 1) / (2 * l + 1) * G[l + 1] @ (D - np.diag((l + 1) / r))
                if l: X = X + l / (2 * l + 1) * G[l - 1] @ (D + np.diag(l / r))
                Y = G[l] @ (dU * X); y += (2 * l + 1) * np.sum((Y @ G[l]) * Y)
        return f, y
    h = 2e-3; g = lambda s: fy(s)[0] * s
    lhs = (8 * (g(1 + h) - g(1 - h)) - (g(1 + 2 * h) - g(1 - 2 * h))) / (12 * h); rhs = 4 * fy(1.0, True)[1]
    print("Lemma 3, numeric:  (lam f)' = %.8f   4|Y G^(1/2)|^2 = %.8f   rel. diff %.1e" % (lhs, rhs, lhs / rhs - 1)); assert abs(lhs / rhs - 1) < 1e-5


def beta(l, E, R):
    """-u'/u at R for the decaying solution outside the support, u = r k_l(sqrt(E) r)"""
    s = np.sqrt(E + 0j); p = 1 + 1 / (s * R)
    for j in range(1, l + 1): p = (2 * j + 1) / (s * R) + 1 / p
    return s * p - (l + 1) / R


def lemma2_and_theorem2(al=6.0):
    r, m, K, _ = mesh(list(np.arange(0, 3.01, .25)) + [3.5, 4.2, 5, 6], 8); R = r[-1]; V, dV = np.exp(-r * r), -2 * r * np.exp(-r * r); sv = np.sqrt(V)
    lam = []
    for l in range(41):                                                   # eigenvalues of K_V, exact boundary condition at R
        H = K + np.diag(l * (l + 1) / r**2); H[-1, -1] += l / R / m[-1]
        ev = np.linalg.eigvalsh(sv[:, None] * np.linalg.inv(H) * sv); lam.append((2 * l + 1, ev[ev > 1e-14]))
    S = lambda g: sum(M * np.sum(g(t)) for M, t in lam); trK2 = np.pi / 16   # exact value for the Gaussian
    Th = lambda t: t * t / (1 + t) - 1.5 * (t - np.log1p(t)) - t * t / 4
    Rspec = al**2 / 4 * trK2 + S(lambda t: Th(al * t))

    def G2(l, E):
        H = K + np.diag(l * (l + 1) / r**2 + al * V + E); H[-1, -1] += beta(l, E, R).real / m[-1]; G = np.linalg.inv(H)
        return G @ G + beta(l, E * (1 + 1e-20j), R).imag / (1e-20 * E) / m[-1] * np.outer(G[:, -1], G[-1])
    x, w = Lg.leggauss(20); u = (1 + x) / 2; s = u / (1 - u); half = 0
    for e, we in zip(s * s, w * s / (1 - u) ** 2):
        g = [G2(l, e) for l in range(18)]; half += .5 * we * al**2 * sum(2 * (l + 1) * np.sum((g[l] * dV) * (g[l + 1] * dV).T) for l in range(17))
    print("Lemma 2, numeric:  R from eigenvalues = %.6f   (1/2) int F dE = %.6f" % (Rspec, half)); assert abs(Rspec / half - 1) < 1e-3
    bound = (np.pi / 1.5) ** 1.5 / (4 * np.pi); a = np.geomspace(.05, 300, 400)
    P = np.array([np.sqrt(b) * (trK2 - S(lambda t: b * t**3 / (1 + b * t))) for b in a]) / bound
    print("Theorem 2, numeric: P(alpha)/(I/4pi) at alpha = .05 ... 300:", np.round(P[::57], 4)); assert np.all(np.diff(P) > 0) and P.max() < 1


if __name__ == "__main__":
    hand_certificate(); sharp_certificate(); lemma3_exact(); lemma3(); lemma2_and_theorem2(); sphere(); print("all checks passed")
