# Toward a smaller constant

Nothing in this folder is used by the proof. Unless marked **proved**, statements here are conjectures or numerical observations.

**Conjecture S_c.** With L = Σ[α/κ_j − ln(1+α/κ_j)] and R = αL′ − (3/2)L: αR′ ≥ (½−c)R. The case c = ½ is Theorem 2 of `proof.pdf`. A smaller c would give a smaller constant (LP values in units of L_cl, `lp_conjecture.py`):

| c | ½ (proved) | 0.25 | 0.1 | 0 |
|---|---|---|---|---|
| constant | 6.584 | 6.37 | 6.18 | 6.02 |

## Reformulation at fixed E (proved, exact check in `pqr.py`)

Notation of Section 6 of `proof.pdf` at λ = 1. Let Y = C_j∂_j, J = [∂_j, C_j] (self-adjoint) and A = (Y−Y*)/2 (skew), so Y = A − J/2. Put

- p = −tr A²G = ‖AG^{1/2}‖² ≥ 0
- q = tr J²G = ‖JG^{1/2}‖² ≥ 0
- r = tr JGA

Then f = 8p + 4r and n := ‖YG^{1/2}‖² = p + q/4 + r. Since αR′ = 2∫n dE and R = ½∫f dE, S_c follows if for every E, with ρ = ½−c,

    4n ≥ ρf,   that is   (1−2ρ)p + q/4 + (1−ρ)r ≥ 0.

Cauchy–Schwarz, |r| ≤ √(pq), gives this only for ρ = 0, which is Theorem 2 again. So any progress needs information on r beyond Cauchy–Schwarz.

## Numerical evidence

| Observation | Script |
|---|---|
| No counterexample to S_0 in 780 radial potentials. Smallest αR′/R found: 0.7586 (needed: 0.5) | `stress.py` |
| At fixed E, S_0 is probably slightly false: 4n/f = 0.491 occurs (needed: 0.5, accuracy about 0.01). So the integral over E matters for the best c | `pointwise.py`, `semicl.py` |
| With S = αR′, αS′ ≥ βS would give S_c with c = ½−β. β ≈ 0.45 looks true: smallest value 0.4766 for the sphere potential, 0.457 at fixed E on radial potentials | `eta.py`, `nonpert.py` |

## What did not work

| Attempt | Result | Script |
|---|---|---|
| Sums of squares with the words in `../search/words.py` | only c ≥ 0.4742 | `../search/solve.py` |
| Same, keeping only the terms with at most two V's | already blocks c = 0.2 and c = 0, so more words are needed | `relax.py` |
| Terms of second order in V alone, one Fourier mode at a time | low-degree certificates nearly reach the exact ratio, so the difficulty seems to be one certificate for all modes at once | `quadlevel.py` |
| Words in G and ∂ only, up to 5 resolvents | no gain over c = ½ | `../search/graph_search.py` |
| The route αS′ ≥ βS with the same words | best β is negative | `third_order.py` |
| First-order monotonicity R ≥ 0 in the LP | no gain over Lieb (6.8470 with and without) | `lp_first_order.py` |
| Li–Yau bound added to the LP of Theorem 2 | gains 0.002 | `lp_liyau.py` |

For rapidly oscillating V the extra words are much larger than f, so something non-polynomial is probably needed, for example two couplings or two heat-kernel times.
