module

public import BeatLieb.D4.Idx

/-!
# The kinds of squares

`u r l` stands for `tr A u^r A* u^l` and `V` for `tr A (u - u² + u P_a P_a u) A*`.
-/

@[expose] public section

namespace BeatLieb.D4

noncomputable section

/-- the forms: `tr A u^r A* u^l`, and `tr A (u - u² + u P_a P_a u) A*` -/
inductive Fm | u (r l : ℕ) | V

/-- the order of the operators on which the form is defined -/
def Fm.s : Fm → ℤ
  | .u r l => r + l - 1
  | .V => 0

/-- allowed forms -/
def Fm.ok : Fm → Bool
  | .u r l => (r == 0 && l == 0) || (r == 1 && l == 0) || (r == 1 && l == 1)
  | .V => true

theorem od_rep (r : ℕ) : od (List.replicate r none) = -2 * r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ, od_none, ih]; push_cast; ring

theorem od_loop (a : Fin 4) : 2 * (0 : ℤ) + od [none, some a, some a, none] + od [] ≤ -2 := by
  simp only [od, nn, gl]; simp

end

end BeatLieb.D4
