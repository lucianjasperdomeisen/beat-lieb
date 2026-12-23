"""Numerical test (floating point, NOT a proof) of the trace identities in Steps 14, 19 and 23 of proof4.tex for non-commuting V.

Expand a trace such as tr Z or tau_E(w) in powers of alpha.  In momentum space the term of order 4 is
    sum over  tr V^(k1) V^(k2) V^(k3) V^(k4) * K(k1,k2,k3,k4),   K = integral over the loop momentum q in R^3.
For scalar V only the sum of K over all orders of k1..k4 matters.  For matrix-valued V the identities have to hold for every cyclic order separately.
Order 4 is the first order where this is a stronger statement (up to order 3 all cyclic orders are related by a reflection).  Here K is computed for
random k1..k4 and one fixed order.  delta = 0, E = 1.

States: loop momenta p_L = q + a_(L mod 4), L = 0..7.  V moves L to L+1, so an operator is an upper triangular 8x8 matrix, its entry (L,L+n) is the
term of order n, and the term of order 4 in the trace is the sum of the entries (L,L+4), L = 0..3.  d_j = i p_j.  Run time: 15 seconds, one thread, little memory.
Errors are quadrature errors.  They are given relative to the size of a single word.  In 19(b) both sides vanish separately at this order."""
import itertools, sys
import numpy as np
from numpy.polynomial.legendre import leggauss

def grid(nr, nt, nf):
    x, w = leggauss(nr); s = (x+1)/2; r = s/(1-s); wr = w/2/(1-s)**2*r*r; c, wc = leggauss(nt); f = 2*np.pi*np.arange(nf)/nf; sn = np.sqrt(1-c*c)
    om = np.stack([np.outer(sn, np.cos(f)), np.outer(sn, np.sin(f)), np.outer(c, np.ones(nf))], -1).reshape(-1, 3); wo = np.repeat(wc*2*np.pi/nf, nf)
    return (r[:, None, None]*om).reshape(-1, 3), np.outer(wr, wo).ravel()
class Loop:
    def __init__(self, a, E, g):
        q, self.w = g; self.E = E; self.p = np.stack([q+a[L % 4] for L in range(8)], 1); D = (self.p**2).sum(-1)+E; self.G = np.zeros((len(q), 8, 8), dtype=D.dtype)
        for L in range(8):
            t = 1/D[:, L]
            for n in range(8-L):
                self.G[:, L, L+n] = t
                if L+n < 7: t = -t/D[:, L+n+1]
    def tr4(self, A): return (self.w*sum(A[:, L, L+4] for L in range(4))).sum()
    def comm(self, j): return (self.p[:, :, None, j]-self.p[:, None, :, j])*self.G                             # [p_j,G]
    def trZ(self): return self.tr4(self.G)
    def F(self): return -sum(self.tr4(self.comm(j)@self.comm(j)) for j in range(3))                          # sum_j tr [d_j,G]^2
    def M(self):                                                                                              # || sum_i C_i d_i G^(1/2) ||^2
        A = sum(self.comm(i)*self.p[:, None, :, i] for i in range(3)); B = sum(self.p[:, :, None, j]*self.comm(j) for j in range(3)); return -self.tr4(A@self.G@B)
    def word(self, m, pairs):                                                                                 # (m; pairs):  p_0 u p_1 u ... p_(m-1) u
        tot = 0
        for idx in itertools.product(range(3), repeat=len(pairs)):
            A = None
            for g in range(m):
                f = np.ones(self.p.shape[:2])
                for j, e in zip(idx, pairs):
                    for h in e:
                        if h == g: f = f*self.p[:, :, j]
                X = f[:, :, None]*self.G; A = X if A is None else A@X
            tot += self.tr4(A)
        return tot*(-1/self.E)**len(pairs)*self.E**m
    def gauge(self, m, Ep):                                                                                   # the combination G(m;Ep), formula (7.3)
        s = lambda g, h: h if h <= g else h+1
        t = -3*self.word(m, Ep)-2*sum(self.word(m+1, [(s(g, a), s(g, b)) for a, b in Ep]+[(0, g+1)]) for g in range(m))
        for i, (a, b) in enumerate(Ep): rest = Ep[:i]+Ep[i+1:]; t -= self.word(m, rest+[(0, a)])+self.word(m, rest+[(0, b)])
        return t
def check(name, a, b, size=0): print("  %-56s %+.10f  %+.10f   difference %.1e" % (name, a, b, abs(a-b))); return abs(a-b)/max(abs(a), abs(b), abs(size))
if __name__ == '__main__':
    rnd = np.random.default_rng(4); worst = 0
    for case in range(2):
        a = rnd.normal(size=(4, 3)); a -= a.mean(0); g = grid(44, 18, 36); h = 1e-20
        L = Loop(a, 1., g); Lc = Loop(a, 1+1j*h, g); d = lambda f: f(Lc).imag/h                               # E d/dE at E = 1, complex step
        F, Z = L.F(), L.trZ(); print("loop %d" % (case+1))
        worst = max(worst, check("Step 14: F = (-1 + 2 a d_a + 2 E d_E) tr Z", F, 7*Z+2*d(Loop.trZ)))
        worst = max(worst, check("Step 23: (1 + a d_a + E d_E) F/2 = 2 |..|^2", (5*F+d(Loop.F))/2, 2*L.M()))
        r = L.word(2, [(0, 1)])-L.word(2, [(0, 0)]); worst = max(worst, check("Step 21: tau(r) = (E/2) F", r, F/2))
        for m, Ep in ((2, []), (3, []), (3, [(0, 1)]), (3, [(1, 2)]), (4, [(1, 3)])):
            x = L.gauge(m, Ep); y = L.word(m, Ep); print("  %-56s %+.10f   (single word %+.7f)" % ("Step 19(a): G(%d;%s) = 0" % (m, Ep), x, y)); worst = max(worst, abs(x/y))
        for m, Ep, Eq in ((2, [(0, 1)], [(1, 1)]), (3, [(0, 1), (1, 2)], [(0, 0), (2, 2)])):
            worst = max(worst, check("Step 19(b): G(%d;%s) = G(%d;%s)" % (m, Ep, m, Eq), L.gauge(m, Ep), L.gauge(m, Eq), L.word(m, Ep)))
        # the cyclic order matters: another order of the same k1..k4 gives another kernel
        k = [a[(i+1) % 4]-a[i] for i in range(4)]; b = np.cumsum([np.zeros(3), k[0], k[2], k[1]], 0); b -= b.mean(0); print("  tr Z for the order k1 k3 k2 k4: %+.10f instead of %+.10f" % (Loop(b, 1., g).trZ(), Z))
    print("largest relative error %.1e" % worst); sys.exit(int(worst > 1e-4))
