module

public import BeatLieb.V2.DatB
public import BeatLieb.V2.DatU

/-!
# The matrices are positive
-/

@[expose] public section

namespace BeatLieb.V2

set_option Elab.async false

theorem pA0 : (chol (dsA.getD 0 []) (MA.getD 0 []) &&
    Nat.ble (MA.getD 0 []).length 1000) = true := by decide +kernel
theorem pA1 : (chol (dsA.getD 1 []) (MA.getD 1 []) &&
    Nat.ble (MA.getD 1 []).length 1000) = true := by decide +kernel
theorem pA2 : (chol (dsA.getD 2 []) (MA.getD 2 []) &&
    Nat.ble (MA.getD 2 []).length 1000) = true := by decide +kernel
theorem pA3 : (chol (dsA.getD 3 []) (MA.getD 3 []) &&
    Nat.ble (MA.getD 3 []).length 1000) = true := by decide +kernel
theorem pA4 : (chol (dsA.getD 4 []) (MA.getD 4 []) &&
    Nat.ble (MA.getD 4 []).length 1000) = true := by decide +kernel
theorem pA5 : (chol (dsA.getD 5 []) (MA.getD 5 []) &&
    Nat.ble (MA.getD 5 []).length 1000) = true := by decide +kernel
theorem pA6 : (chol (dsA.getD 6 []) (MA.getD 6 []) &&
    Nat.ble (MA.getD 6 []).length 1000) = true := by decide +kernel
theorem pA7 : (chol (dsA.getD 7 []) (MA.getD 7 []) &&
    Nat.ble (MA.getD 7 []).length 1000) = true := by decide +kernel
theorem pA8 : (chol (dsA.getD 8 []) (MA.getD 8 []) &&
    Nat.ble (MA.getD 8 []).length 1000) = true := by decide +kernel
theorem pA9 : (chol (dsA.getD 9 []) (MA.getD 9 []) &&
    Nat.ble (MA.getD 9 []).length 1000) = true := by decide +kernel
theorem pA10 : (chol (dsA.getD 10 []) (MA.getD 10 []) &&
    Nat.ble (MA.getD 10 []).length 1000) = true := by decide +kernel
theorem pA11 : (chol (dsA.getD 11 []) (MA.getD 11 []) &&
    Nat.ble (MA.getD 11 []).length 1000) = true := by decide +kernel
theorem pA12 : (chol (dsA.getD 12 []) (MA.getD 12 []) &&
    Nat.ble (MA.getD 12 []).length 1000) = true := by decide +kernel
theorem pA13 : (chol (dsA.getD 13 []) (MA.getD 13 []) &&
    Nat.ble (MA.getD 13 []).length 1000) = true := by decide +kernel
theorem pA14 : (chol (dsA.getD 14 []) (MA.getD 14 []) &&
    Nat.ble (MA.getD 14 []).length 1000) = true := by decide +kernel
theorem pA15 : (chol (dsA.getD 15 []) (MA.getD 15 []) &&
    Nat.ble (MA.getD 15 []).length 1000) = true := by decide +kernel
theorem pA16 : (chol (dsA.getD 16 []) (MA.getD 16 []) &&
    Nat.ble (MA.getD 16 []).length 1000) = true := by decide +kernel
theorem pA17 : (chol (dsA.getD 17 []) (MA.getD 17 []) &&
    Nat.ble (MA.getD 17 []).length 1000) = true := by decide +kernel
theorem pA18 : (chol (dsA.getD 18 []) (MA.getD 18 []) &&
    Nat.ble (MA.getD 18 []).length 1000) = true := by decide +kernel
theorem pA19 : (chol (dsA.getD 19 []) (MA.getD 19 []) &&
    Nat.ble (MA.getD 19 []).length 1000) = true := by decide +kernel
theorem pA20 : (chol (dsA.getD 20 []) (MA.getD 20 []) &&
    Nat.ble (MA.getD 20 []).length 1000) = true := by decide +kernel
theorem pA21 : (chol (dsA.getD 21 []) (MA.getD 21 []) &&
    Nat.ble (MA.getD 21 []).length 1000) = true := by decide +kernel
theorem pA22 : (chol (dsA.getD 22 []) (MA.getD 22 []) &&
    Nat.ble (MA.getD 22 []).length 1000) = true := by decide +kernel
theorem pA23 : (chol (dsA.getD 23 []) (MA.getD 23 []) &&
    Nat.ble (MA.getD 23 []).length 1000) = true := by decide +kernel
theorem pA24 : (chol (dsA.getD 24 []) (MA.getD 24 []) &&
    Nat.ble (MA.getD 24 []).length 1000) = true := by decide +kernel
theorem pA25 : (chol (dsA.getD 25 []) (MA.getD 25 []) &&
    Nat.ble (MA.getD 25 []).length 1000) = true := by decide +kernel
theorem pA26 : (chol (dsA.getD 26 []) (MA.getD 26 []) &&
    Nat.ble (MA.getD 26 []).length 1000) = true := by decide +kernel
theorem pA27 : (chol (dsA.getD 27 []) (MA.getD 27 []) &&
    Nat.ble (MA.getD 27 []).length 1000) = true := by decide +kernel
theorem pA28 : (chol (dsA.getD 28 []) (MA.getD 28 []) &&
    Nat.ble (MA.getD 28 []).length 1000) = true := by decide +kernel
theorem pA29 : (chol (dsA.getD 29 []) (MA.getD 29 []) &&
    Nat.ble (MA.getD 29 []).length 1000) = true := by decide +kernel
theorem pA30 : (chol (dsA.getD 30 []) (MA.getD 30 []) &&
    Nat.ble (MA.getD 30 []).length 1000) = true := by decide +kernel
theorem pA31 : (chol (dsA.getD 31 []) (MA.getD 31 []) &&
    Nat.ble (MA.getD 31 []).length 1000) = true := by decide +kernel
theorem pA32 : (chol (dsA.getD 32 []) (MA.getD 32 []) &&
    Nat.ble (MA.getD 32 []).length 1000) = true := by decide +kernel
theorem pA33 : (chol (dsA.getD 33 []) (MA.getD 33 []) &&
    Nat.ble (MA.getD 33 []).length 1000) = true := by decide +kernel
theorem pA34 : (chol (dsA.getD 34 []) (MA.getD 34 []) &&
    Nat.ble (MA.getD 34 []).length 1000) = true := by decide +kernel
theorem pA35 : (chol (dsA.getD 35 []) (MA.getD 35 []) &&
    Nat.ble (MA.getD 35 []).length 1000) = true := by decide +kernel

/-- positivity of all matrices -/
theorem psA : ((List.range BL.length).all fun b =>
    chol (dsA.getD b []) (MA.getD b []) && Nat.ble (MA.getD b []).length 1000) = true := by
  have e : List.range BL.length = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] := by decide +kernel
  rw [e]
  simp only [List.all_cons, List.all_nil, Bool.and_true, pA0, pA1, pA2, pA3, pA4, pA5, pA6, pA7,
    pA8, pA9, pA10, pA11, pA12, pA13, pA14, pA15, pA16, pA17, pA18, pA19, pA20, pA21, pA22, pA23,
    pA24, pA25, pA26, pA27, pA28, pA29, pA30, pA31, pA32, pA33, pA34, pA35]

theorem pB0 : (chol (dsB.getD 0 []) (MB.getD 0 []) &&
    Nat.ble (MB.getD 0 []).length 1000) = true := by decide +kernel
theorem pB1 : (chol (dsB.getD 1 []) (MB.getD 1 []) &&
    Nat.ble (MB.getD 1 []).length 1000) = true := by decide +kernel
theorem pB2 : (chol (dsB.getD 2 []) (MB.getD 2 []) &&
    Nat.ble (MB.getD 2 []).length 1000) = true := by decide +kernel
theorem pB3 : (chol (dsB.getD 3 []) (MB.getD 3 []) &&
    Nat.ble (MB.getD 3 []).length 1000) = true := by decide +kernel
theorem pB4 : (chol (dsB.getD 4 []) (MB.getD 4 []) &&
    Nat.ble (MB.getD 4 []).length 1000) = true := by decide +kernel
theorem pB5 : (chol (dsB.getD 5 []) (MB.getD 5 []) &&
    Nat.ble (MB.getD 5 []).length 1000) = true := by decide +kernel
theorem pB6 : (chol (dsB.getD 6 []) (MB.getD 6 []) &&
    Nat.ble (MB.getD 6 []).length 1000) = true := by decide +kernel
theorem pB7 : (chol (dsB.getD 7 []) (MB.getD 7 []) &&
    Nat.ble (MB.getD 7 []).length 1000) = true := by decide +kernel
theorem pB8 : (chol (dsB.getD 8 []) (MB.getD 8 []) &&
    Nat.ble (MB.getD 8 []).length 1000) = true := by decide +kernel
theorem pB9 : (chol (dsB.getD 9 []) (MB.getD 9 []) &&
    Nat.ble (MB.getD 9 []).length 1000) = true := by decide +kernel
theorem pB10 : (chol (dsB.getD 10 []) (MB.getD 10 []) &&
    Nat.ble (MB.getD 10 []).length 1000) = true := by decide +kernel
theorem pB11 : (chol (dsB.getD 11 []) (MB.getD 11 []) &&
    Nat.ble (MB.getD 11 []).length 1000) = true := by decide +kernel
theorem pB12 : (chol (dsB.getD 12 []) (MB.getD 12 []) &&
    Nat.ble (MB.getD 12 []).length 1000) = true := by decide +kernel
theorem pB13 : (chol (dsB.getD 13 []) (MB.getD 13 []) &&
    Nat.ble (MB.getD 13 []).length 1000) = true := by decide +kernel
theorem pB14 : (chol (dsB.getD 14 []) (MB.getD 14 []) &&
    Nat.ble (MB.getD 14 []).length 1000) = true := by decide +kernel
theorem pB15 : (chol (dsB.getD 15 []) (MB.getD 15 []) &&
    Nat.ble (MB.getD 15 []).length 1000) = true := by decide +kernel
theorem pB16 : (chol (dsB.getD 16 []) (MB.getD 16 []) &&
    Nat.ble (MB.getD 16 []).length 1000) = true := by decide +kernel
theorem pB17 : (chol (dsB.getD 17 []) (MB.getD 17 []) &&
    Nat.ble (MB.getD 17 []).length 1000) = true := by decide +kernel
theorem pB18 : (chol (dsB.getD 18 []) (MB.getD 18 []) &&
    Nat.ble (MB.getD 18 []).length 1000) = true := by decide +kernel
theorem pB19 : (chol (dsB.getD 19 []) (MB.getD 19 []) &&
    Nat.ble (MB.getD 19 []).length 1000) = true := by decide +kernel
theorem pB20 : (chol (dsB.getD 20 []) (MB.getD 20 []) &&
    Nat.ble (MB.getD 20 []).length 1000) = true := by decide +kernel
theorem pB21 : (chol (dsB.getD 21 []) (MB.getD 21 []) &&
    Nat.ble (MB.getD 21 []).length 1000) = true := by decide +kernel
theorem pB22 : (chol (dsB.getD 22 []) (MB.getD 22 []) &&
    Nat.ble (MB.getD 22 []).length 1000) = true := by decide +kernel
theorem pB23 : (chol (dsB.getD 23 []) (MB.getD 23 []) &&
    Nat.ble (MB.getD 23 []).length 1000) = true := by decide +kernel
theorem pB24 : (chol (dsB.getD 24 []) (MB.getD 24 []) &&
    Nat.ble (MB.getD 24 []).length 1000) = true := by decide +kernel
theorem pB25 : (chol (dsB.getD 25 []) (MB.getD 25 []) &&
    Nat.ble (MB.getD 25 []).length 1000) = true := by decide +kernel
theorem pB26 : (chol (dsB.getD 26 []) (MB.getD 26 []) &&
    Nat.ble (MB.getD 26 []).length 1000) = true := by decide +kernel
theorem pB27 : (chol (dsB.getD 27 []) (MB.getD 27 []) &&
    Nat.ble (MB.getD 27 []).length 1000) = true := by decide +kernel
theorem pB28 : (chol (dsB.getD 28 []) (MB.getD 28 []) &&
    Nat.ble (MB.getD 28 []).length 1000) = true := by decide +kernel
theorem pB29 : (chol (dsB.getD 29 []) (MB.getD 29 []) &&
    Nat.ble (MB.getD 29 []).length 1000) = true := by decide +kernel
theorem pB30 : (chol (dsB.getD 30 []) (MB.getD 30 []) &&
    Nat.ble (MB.getD 30 []).length 1000) = true := by decide +kernel
theorem pB31 : (chol (dsB.getD 31 []) (MB.getD 31 []) &&
    Nat.ble (MB.getD 31 []).length 1000) = true := by decide +kernel
theorem pB32 : (chol (dsB.getD 32 []) (MB.getD 32 []) &&
    Nat.ble (MB.getD 32 []).length 1000) = true := by decide +kernel
theorem pB33 : (chol (dsB.getD 33 []) (MB.getD 33 []) &&
    Nat.ble (MB.getD 33 []).length 1000) = true := by decide +kernel
theorem pB34 : (chol (dsB.getD 34 []) (MB.getD 34 []) &&
    Nat.ble (MB.getD 34 []).length 1000) = true := by decide +kernel
theorem pB35 : (chol (dsB.getD 35 []) (MB.getD 35 []) &&
    Nat.ble (MB.getD 35 []).length 1000) = true := by decide +kernel

/-- positivity of all matrices -/
theorem psB : ((List.range BL.length).all fun b =>
    chol (dsB.getD b []) (MB.getD b []) && Nat.ble (MB.getD b []).length 1000) = true := by
  have e : List.range BL.length = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] := by decide +kernel
  rw [e]
  simp only [List.all_cons, List.all_nil, Bool.and_true, pB0, pB1, pB2, pB3, pB4, pB5, pB6, pB7,
    pB8, pB9, pB10, pB11, pB12, pB13, pB14, pB15, pB16, pB17, pB18, pB19, pB20, pB21, pB22, pB23,
    pB24, pB25, pB26, pB27, pB28, pB29, pB30, pB31, pB32, pB33, pB34, pB35]

end BeatLieb.V2
