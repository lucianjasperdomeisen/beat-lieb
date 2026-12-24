"""`lwi` of `Nd/LW.lean` for the exponent m/2 instead of 3/2 → D4/Nd/LWG.lean (definitions in D4/Nd/StatG.lean, by hand)"""
import pathlib
from paths import LEAN
B = pathlib.Path(LEAN) / 'BeatLieb'
s = (B / 'Nd/LW.lean').read_text()
i = s.index('/-- **The inequality of Laptev and Weidl in the form used in `Lift.lean`.** -/')
body = s[i:s.index('end\n\nend BeatLieb.V2.Nd')]
for a, b in [('`Lift.lean`', '`LiftG.lean`'),
             ('theorem lwi (h : LaptevWeidl k) : LWi k (Lcl (3 / 2) k)',
              'theorem lwg {m : ℕ} (hm : 0 < m) (h : LaptevWeidlAt (m / 2) k) : LWg m k (Lcl (m / 2) k)'),
             ('(3 / 2 : ℝ)', '(m / 2 : ℝ)'), ('((3 + k) / 2 : ℝ)', '(m / 2 + k / 2 : ℝ)'),
             ('zero_rpow (by norm_num)', 'zero_rpow hm2.ne\''),
             ('  intro ν N S hS hs φ hφ ho\n', '  intro ν N S hS hs φ hφ ho\n  have hm2 : (0 : ℝ) < m / 2 := by positivity\n')]:
    assert a in body, a
    body = body.replace(a, b)
head = '''module

public import BeatLieb.Nd.LW
public import BeatLieb.D4.Nd.LiftG
public import BeatLieb.D4.Nd.StatG

/-!
# The inequality of Laptev and Weidl with exponent `m/2` in the form used for the lifting

(Made from `Nd/LW.lean` by `tools/d4/lwg.py`.)
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology Set Real
open scoped ContDiff ENNReal Gradient InnerProductSpace

noncomputable section

variable {k : ℕ}

'''
(B / 'D4/Nd/LWG.lean').write_text(head + body + 'end\n\nend BeatLieb.V2.Nd\n')
