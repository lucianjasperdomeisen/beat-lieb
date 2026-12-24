"""The lifting of `Nd/Lift.lean` with a general base dimension m instead of 3 → D4/Nd/LiftG.lean"""
import pathlib
from paths import LEAN
B = pathlib.Path(LEAN) / 'BeatLieb'
s = (B / 'Nd/Lift.lean').read_text()
i = s.index('/-- **The lifting for a family of sums of products.** -/')
body = s[i:s.index('end\n\nend BeatLieb.V2.Nd')]
body = body.replace('end fam\n\n', '')
for a, b in [('Eu 3', 'Eu m'), ('3 + k', 'm + k'), ('TS 3', 'TS m'), ('BdG 3 κ', 'BdG m κ'), ('(3 / 2 : ℝ)', '(m / 2 : ℝ)'),
             ('((3 : ℕ) : ℝ)', '(m : ℝ)'), ('lift_fam', 'lift_famg'), ('theorem lift ', 'theorem liftg '), ('LWi k L', 'LWg m k L'),
             ('  rw [tp_rt]; norm_num\n', '  rw [tp_rt]\n'),
             ('the bound in three dimensions', 'the bound in `m` dimensions'),
             ('in three dimensions', 'in `m` dimensions'), ('dimensions `m + k`', 'dimensions `m + k`')]:
    assert a in body or a in ('dimensions `m + k`',), a
    body = body.replace(a, b)
body = body.replace('{κ L : ℝ} (hκ : 0 ≤ κ)', '{κ L : ℝ} (hm : 0 < m) (hκ : 0 ≤ κ)').replace('lift_famg hκ', 'lift_famg hm hκ')
head = '''module

public import BeatLieb.Nd.Lift

/-!
# Lifting from `ℝ^m` to `ℝ^(m+k)`

The argument of `Nd/Lift.lean` for every base dimension `m ≥ 1` instead of `3`. The Lieb–Thirring inequality in
the variable `z ∈ ℝ^k` is needed for the exponent `m/2`. (Made from `Nd/Lift.lean` by `tools/d4/liftg.py`.)
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

noncomputable section

variable {m k ν n N : ℕ}

/-- the Lieb–Thirring inequality with exponent `m/2` for finite families, `L` is the constant -/
def LWg (m k : ℕ) (L : ℝ) : Prop :=
  ∀ (ν N : ℕ) (S : Eu k → Mt ν), (∀ a b, TF fun z => S z a b) → (∀ z, (S z).IsHermitian) →
    ∀ φ : Fin N → Fin ν → Eu k → ℝ, (∀ l a, TF (φ l a)) →
    (∀ l l', ∑ a, ∫ z, φ l a z * φ l' a z = if l = l' then 1 else 0) →
    trF (fun t => max t 0 ^ (m / 2 : ℝ)) (AA S φ) ≤ L * ∫ z, tp ((m + k : ℕ) : ℝ) (S z)

'''
(B / 'D4/Nd/LiftG.lean').write_text(head + body + 'end\n\nend BeatLieb.V2.Nd\n')
