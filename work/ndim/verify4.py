"""Exact checks for proof4.tex.  Python standard library only, one thread, less than a minute.

    python3 -B verify4.py          everything
    python3 -B verify4.py -s       without part 3 (a fraction of a second)

1. The constants in Theorems 1 and 2 and in Steps 3, 5 and 24.
2. Step 23: the identity (8.1) for Theta r.  The four lines printed in the paper are compared with what the program
   multiplies out, and the identity is tested once more on integer matrices, without the code for words.
3. Steps 5 and 25: the certificates of the second paper (../round2), checked with its program verify3.py.

Every number is an integer or a Fraction.  Neither V nor the size nu of the matrices occurs anywhere."""
import sys; sys.dont_write_bytecode = True                        # leave no files in ../round2
import importlib.util, os, random
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__)); R2 = os.path.join(HERE, '..', 'round2')
spec = importlib.util.spec_from_file_location('verify3', os.path.join(R2, 'verify3.py')); v = importlib.util.module_from_spec(spec); spec.loader.exec_module(v)

def comb(*terms):                                                 # combination of words from (coefficient, m, pairs)
    o = {}
    for c, m, E in terms: v.add(o, v.canon(m, E), F(c))
    return o
def plus(*terms):                                                 # linear combination of combinations
    o = {}
    for c, f in terms:
        for w, x in f.items(): v.add(o, w, F(c)*x)
    return o

# ---------- 1. constants
def constants():
    A = F(10551, 10000); C_pi = F(10551, 40000); beta_over_pi = F(31653, 20000)      # C = C_pi/pi, beta = beta_over_pi * pi
    assert A/4 == C_pi                                            # Step 5:  C = A/(4 pi)
    assert 6*C_pi == beta_over_pi                                 # C = beta L_cl(3),  L_cl(3) = 1/(6 pi^2)
    assert F(3, 2)*F(1, 6) == F(1, 4)                             # Step 24: (3/2) * 1/(6 pi) = 1/(4 pi)
    assert F(1, 8)*F(4, 3) == F(1, 6)                             # Step 17: 1/(8 pi^(3/2)) * 4 sqrt(pi)/3 = 1/(6 pi)
    lo, hi = F(31415926535897932, 10**16), F(31415926535897933, 10**16)              # pi
    assert F(497204, 10**5) < beta_over_pi*lo and beta_over_pi*hi < F(497205, 10**5)
    assert F(8396, 10**5) < C_pi/hi and C_pi/lo < F(8397, 10**5)
    print("1. constants: C = 10551/(40000 pi), beta = 31653 pi/20000, 4.97204 < beta < 4.97205")

# ---------- 2. Step 23
def step23():
    r = comb((1, 2, [(0, 1)]), (-1, 2, [(0, 0)]))
    a, b = (1, (), ((0, 1),)), (1, (), ((1, 1),))                 # P_i u P_i  and  u P_i P_i
    square = plus(*[(x*y, v.gram('uXu', 0, 1, '0', X, Y)) for X, x in ((a, 1), (b, -1)) for Y, y in ((a, 1), (b, -1))])
    theta_r, g01, g11 = v.theta(r), v.gauge(2, [(0, 1)]), v.gauge(2, [(1, 1)])
    printed = {
        'Theta r': (theta_r, comb((-1, 2, [(0, 1)]), (1, 2, [(0, 0)]), (-2, 3, [(0, 1), (2, 2)]), (2, 3, [(0, 0), (1, 1)]))),
        'X u X*': (square, comb((1, 3, [(0, 1), (0, 2)]), (-2, 3, [(0, 1), (2, 2)]), (1, 3, [(0, 0), (1, 1)]))),
        'G(2;{0,1})': (g01, comb((-4, 2, [(0, 1)]), (-1, 2, [(0, 0)]), (-4, 3, [(0, 1), (0, 2)]))),
        'G(2;{1,1})': (g11, comb((-2, 2, [(0, 1)]), (-3, 2, [(0, 0)]), (-4, 3, [(0, 1), (2, 2)])))}
    for name, (computed, text) in printed.items(): assert computed == text, name
    right = plus((2, square), (F(1, 2), g01), (F(-1, 2), g11))
    assert theta_r == right and len(theta_r) == 4 and all(v.admissible(w) for f in (theta_r, square, g01, g11) for w in f)

    # the same identity for traces of integer matrices: P_1, P_2, P_3 antisymmetric and commuting, u symmetric
    rnd = random.Random(1); n = 8; I = range(n)
    def mul(M, *Ms):
        for N in Ms: cols = list(zip(*N)); M = [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in M]
        return M
    lin = lambda *ts: [[sum(c*M[i][j] for c, M in ts) for j in I] for i in I]
    tr = lambda M: sum(M[i][i] for i in I)
    P = []
    for _ in range(3):
        M = [[0]*n for _ in I]
        for i in range(0, n, 2): M[i][i+1] = rnd.randint(-9, 9); M[i+1][i] = -M[i][i+1]
        P.append(M)
    s = [[rnd.randint(-9, 9) for _ in I] for _ in I]; u = [[s[i][j]+s[j][i] for j in I] for i in I]
    def trace(f):                                                 # word -> trace of the matrix product, summed over the indices 1,2,3
        t = F(0)
        for (m, E), c in f.items():
            for idx in v.itertools.product(range(3), repeat=len(E)):
                Ms = []
                for g in range(m): Ms += [P[j] for j, e in zip(idx, E) for h in e if h == g]+[u]
                t += c*tr(mul(*Ms))
        return t
    X = lin(*[(1, mul(p, u, p)) for p in P]+[(-1, mul(u, p, p)) for p in P]); Xt = [list(c) for c in zip(*X)]
    lap = lin(*[(1, mul(u, p, p, u)) for p in P])                 # sum_a u P_a P_a u
    dr = -tr(lin(*[(1, mul(p, u, p, u)) for p in P]))+tr(lin(*[(1, mul(p, p, u, u)) for p in P]))
    dr -= sum(tr(mul(p, lap, p, u))+tr(mul(p, u, p, lap)) for p in P)-sum(tr(mul(p, p, lap, u))+tr(mul(p, p, u, lap)) for p in P)
    assert dr == trace(theta_r) != 0 and tr(mul(X, u, Xt)) == trace(square) != 0
    assert dr == 2*tr(mul(X, u, Xt))+F(1, 2)*(trace(g01)-trace(g11))
    print("2. Step 23: the four expansions and Theta r = 2 X u X* + (1/2)[G(2;{0,1}) - G(2;{1,1})] hold")

# ---------- 3. Steps 5 and 25
def certificates():
    c = lambda f: os.path.join(R2, 'certs', f)
    p1 = ['1', '-1.01452', '-0.01086', '0.45596', '-0.19161', '0.02296', '-0.000157']; p2 = ['-1', '-0.0743', '5.1667', '2.3119', '1.1307', '-0.0041', '-0.0542']
    print("3. certificates of the second paper:")
    v.check_kernels(); ps = [v.check_inequality(c('ineq_b8_1.json')), v.check_inequality(c('ineq_b8_2.json'))]
    assert ps == [[F(x) for x in p] for p in (p1, p2)]            # the polynomials printed in Theorem 3(c)
    J = v.json.load(open(c('onevar_b8.json'))); assert J['n'] == 17 and len(J['atoms']) == 8
    assert v.check_onevar(c('onevar_b8.json'), ps) == F(10551, 10000)

constants(); step23()
if '-s' in sys.argv: print("PARTS 1 AND 2 PASSED"); sys.exit()
certificates(); print("ALL CHECKS PASSED")
