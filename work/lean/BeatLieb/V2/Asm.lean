module

public import BeatLieb.V2.Idn

/-!
# From the kernel computations to a certificate

`crt_of` collects everything that has to be computed: the table of words, the blocks, the Cholesky
tests, the packed values of all pieces and that they add up to zero.
-/

@[expose] public section

namespace BeatLieb.V2

/-- words `m; ps; qs` of an identity -/
abbrev Wq := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- a block: tensor type, form, bound for the rows, rows -/
structure Bk where
  k : Kd
  F : Fm
  s : ℕ
  R : List (List (ℤ × Mo))

/-- test of a block -/
def Bk.ok (B : Bk) : Bool := B.F.ok && B.R.all (rob B.k B.F B.s)

/-- the empty block -/
def Bk.nil : Bk := ⟨.k0, .V, 0, []⟩

/-! ### Pieces of the squares -/

/-- packed value of the rows `i, …, i+n-1` of a block with matrix `Z` -/
noncomputable def pcZ (t : Tr) (B : Bk) (Z : List (List ℤ)) (i n : ℕ) : ℤ :=
  Bk.rec (motive := fun _ => ℤ) (fun k F _ R => qZ (btr t k F) ((Z.drop i).take n) (R.drop i)) B

/-- the real value -/
noncomputable def pcR (T : ℕ → List (ℕ × ℕ) → ℝ) (B : Bk) (Z : List (List ℤ)) (i n : ℕ) : ℝ :=
  qR (btR T B.k B.F) ((Z.drop i).take n) (B.R.drop i)

/-- bound for the coefficients -/
def pcA (B : Bk) (Z : List (List ℤ)) (i n : ℕ) : ℕ :=
  2 * (((Z.drop i).take n).map nsm).sum * (B.s * B.s * kap' B.k B.F)

/-- packed value of a list of pieces `(block, first row, number of rows)` -/
noncomputable def chZ (t : Tr) (BL : List Bk) (M : List (List (List ℤ))) (c : List (ℕ × ℕ × ℕ)) : ℤ :=
  sm1 (fun p => pcZ t (BL.getD p.1 .nil) (M.getD p.1 []) p.2.1 p.2.2) c

/-- the pieces of block `b` from row `i` on, cut at the given sizes -/
def pcs (b : ℕ) : ℕ → List ℕ → List (ℕ × ℕ × ℕ)
  | i, [] => [(b, i, 1000)]
  | i, n :: ns => (b, i, n) :: pcs b (i + n) ns

/-! ### Identities -/

/-- packed value of an identity: gauge identity, difference of two, or `∂_σ` of a difference -/
noncomputable def idZ (t : Tr) (e : ℕ) (w : Wq) : ℤ :=
  match e with
  | 0 => gaz t w.1 w.2.1
  | 1 => Int.sub (gaz t w.1 w.2.1) (gaz t w.1 w.2.2)
  | _ => Int.sub (omz t w.1 w.2.1) (omz t w.1 w.2.2)

/-- the real value -/
noncomputable def idR (T : ℕ → List (ℕ × ℕ) → ℝ) (e : ℕ) (w : Wq) : ℝ :=
  match e with
  | 0 => gaT T w.1 w.2.1
  | 1 => gaT T w.1 w.2.1 - gaT T w.1 w.2.2
  | _ => omT T w.1 w.2.1 - omT T w.1 w.2.2

/-- validity of an identity -/
def idv (e : ℕ) (w : Wq) : Bool :=
  vk7 w.1 w.2.1 && match e with
  | 0 => Nat.ble (w.2.1.length + 2) w.1
  | _ => vk7 w.1 w.2.2 && Nat.beq w.2.1.length w.2.2.length

/-! ### Linking -/

variable {rp t : Tr} {T : ℕ → List (ℕ × ℕ) → ℝ}

theorem Rp.piece (h : cht rp t = true) (hT : TF T) {B : Bk} (hB : B.ok = true) (Z : List (List ℤ))
    (i n : ℕ) : Rp (tv T t) (pcA B Z i n) (pcR T B Z i n) (pcZ t B Z i n) := by
  simp only [Bk.ok, Bool.and_eq_true, List.all_eq_true] at hB
  exact Rp.q (fun v hv w hw => Rp.bt h hT (hB.2 v (List.mem_of_mem_drop hv))
    (hB.2 w (List.mem_of_mem_drop hw))) _

theorem Bk.nil_ok : Bk.nil.ok = true := rfl

theorem getD_ok {BL : List Bk} (h : BL.all Bk.ok = true) (b : ℕ) : (BL.getD b .nil).ok = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hb : BL[b]? with
  | none => exact Bk.nil_ok
  | some B => exact List.all_eq_true.mp h B (List.mem_of_getElem? hb)

theorem Rp.idt (h : cht rp t = true) (hT : TF T) {e : ℕ} {w : Wq} (hw : idv e w = true) :
    Rp (tv T t) 80 (idR T e w) (idZ t e w) := by
  match e with
  | 0 =>
    simp only [idv, Bool.and_eq_true] at hw
    exact (Rp.gaT h hT hw.1).mono (by norm_num)
  | 1 =>
    simp only [idv, Bool.and_eq_true] at hw
    exact (Rp.gaT h hT hw.1).sub (Rp.gaT h hT hw.2.1)
  | e + 2 =>
    simp only [idv, Bool.and_eq_true] at hw
    exact (Rp.omT h hT hw.1).sub (Rp.omT h hT hw.2.1)

theorem pcs_sum (T : ℕ → List (ℕ × ℕ) → ℝ) (BL : List Bk) (M : List (List (List ℤ))) (b : ℕ)
    (hM : (M.getD b []).length ≤ 1000) (i : ℕ) (ns : List ℕ) :
    ((pcs b i ns).map fun p => pcR T (BL.getD p.1 .nil) (M.getD p.1 []) p.2.1 p.2.2).sum
      = qR (btR T (BL.getD b .nil).k (BL.getD b .nil).F) ((M.getD b []).drop i)
        ((BL.getD b .nil).R.drop i) := by
  induction ns generalizing i with
  | nil =>
    simp only [pcs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pcR]
    rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
  | cons n ns ih =>
    rw [pcs, List.map_cons, List.sum_cons, ih, qR_split _ n ((M.getD b []).drop i), List.drop_drop,
      List.drop_drop, pcR]

theorem linR_mul {V : Type} (f : V → ℝ) (a : ℤ) (z : List ℤ) (vs : List V) :
    linR f (z.map fun x => a * x) vs = a * linR f z vs := by
  induction z generalizing vs with
  | nil => simp
  | cons b z ih =>
    cases vs with
    | nil => simp
    | cons v vs => simp only [List.map_cons, linR, ih]; push_cast; ring

theorem linR_range (f : Cb → ℝ) (P : List ℤ) (RS : List Cb) (h : P.length = RS.length) :
    linR f P RS = ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * f (RS.getD k []) := by
  induction P generalizing RS with
  | nil => simp
  | cons a P ih =>
    cases RS with
    | nil => simp at h
    | cons L RS =>
      rw [linR, ih RS (by simpa using h), List.length_cons, Finset.sum_range_succ', add_comm]
      simp

/-- multipliers of the identities `∂_σ(…)` -/
def hcl (D : ℤ) : List ℤ → List Wq → List (ℚ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))
  | a :: c, w :: ws => ((a : ℚ) / D, w) :: hcl D c ws
  | [], _ => []
  | _ :: _, [] => []

theorem hcl_sum (T : ℕ → List (ℕ × ℕ) → ℝ) {D : ℤ} (hD : D ≠ 0) (c : List ℤ) (ws : List Wq) :
    ((hcl D c ws).map fun x => (x.1 : ℝ) * (omT T x.2.1 x.2.2.1 - omT T x.2.1 x.2.2.2)).sum
      = linR (idR T 2) c ws / D := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  induction c generalizing ws with
  | nil => simp [hcl]
  | cons a c ih =>
    cases ws with
    | nil => simp [hcl]
    | cons w ws =>
      rw [hcl, List.map_cons, List.sum_cons, ih, linR]
      simp only [idR]
      push_cast
      field_simp

theorem hcl_mem {D : ℤ} {c : List ℤ} {ws : List Wq} : ∀ x ∈ hcl D c ws, x.2 ∈ ws := by
  induction c generalizing ws with
  | nil => simp [hcl]
  | cons a c ih =>
    cases ws with
    | nil => simp [hcl]
    | cons w ws =>
      intro x hx
      rw [hcl] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (ih x hx)

theorem linR_zero {V : Type} {f : V → ℝ} {vs : List V} (h : ∀ v ∈ vs, f v = 0) (z : List ℤ) :
    linR f z vs = 0 := by
  induction z generalizing vs with
  | nil => simp
  | cons a z ih =>
    cases vs with
    | nil => simp
    | cons v vs => rw [linR, h v (by simp), ih fun w hw => h w (by simp [hw])]; simp

theorem sum_flat {α : Type} (f : α → ℝ) (L : List (List α)) :
    (L.map fun c => (c.map f).sum).sum = (L.flatten.map f).sum := by
  induction L with
  | nil => simp
  | cons c L ih => simp [ih]

theorem sum_flatMap {α β : Type} (f : α → ℝ) (g : β → List α) (l : List β) :
    ((l.flatMap g).map f).sum = (l.map fun b => ((g b).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem getD_mem {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (d : α) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem _

/-- a group of identities: kind, multipliers, words -/
abbrev Ig := ℕ × List ℤ × List Wq

/-- the gauge identities vanish, the others are the multipliers of the certificate -/
theorem ig_sum (hT : TF T) {D : ℤ} (hD : D ≠ 0) {ig : List Ig}
    (hi : (ig.all fun g => g.2.2.all (idv g.1)) = true) :
    (((ig.filter fun g => Nat.ble 2 g.1).flatMap fun g => hcl D g.2.1 g.2.2).map fun x =>
      (x.1 : ℝ) * (omT T x.2.1 x.2.2.1 - omT T x.2.1 x.2.2.2)).sum
      = (ig.map fun g => linR (idR T g.1) g.2.1 g.2.2).sum / D := by
  induction ig with
  | nil => simp
  | cons g ig ih =>
    rw [List.all_cons, Bool.and_eq_true] at hi
    have h1 := List.all_eq_true.mp hi.1
    rw [List.map_cons, List.sum_cons, add_div, ← ih hi.2]
    obtain ⟨e, c, ws⟩ := g
    match e with
    | 0 =>
      have h2 : linR (idR T 0) c ws = 0 := linR_zero (fun w hw => by
        have h3 := h1 w hw
        simp only [idv, Bool.and_eq_true, Nat.ble_eq] at h3
        exact hT.gau0 _ _ h3.2 (vk7_iff h3.1).1.1.2) c
      simp only [h2, zero_div, zero_add]
      rfl
    | 1 =>
      have h2 : linR (idR T 1) c ws = 0 := linR_zero (fun w hw => by
        have h3 := h1 w hw
        simp only [idv, Bool.and_eq_true] at h3
        exact sub_eq_zero.mpr (hT.gau1 _ _ _ (vk7_iff h3.1).1.1 (vk7_iff h3.2.1).1.1
          (Nat.eq_of_beq_eq_true h3.2.2))) c
      simp only [h2, zero_div, zero_add]
      rfl
    | e + 2 =>
      have h2 : ((e + 2, c, ws) :: ig).filter (fun g : Ig => Nat.ble 2 g.1)
          = (e + 2, c, ws) :: ig.filter fun g : Ig => Nat.ble 2 g.1 :=
        List.filter_cons_of_pos (by simp [Nat.ble_eq])
      rw [h2, List.flatMap_cons, List.map_append, List.sum_append, hcl_sum T hD]
      rfl

/-- **assembly** -/
noncomputable def crt_of (ht : cht rp t = true)
    -- the powers of `Θ`
    {RS : List Cb} (r0 : RS.getD 0 [] = [(1, 2, [(0, 1)]), (-1, 2, [(0, 0)])])
    (rv : (RS.all fun L => L.all fun x => vkb x.2.1 x.2.2) = true)
    (rs : ((List.range (RS.length - 1)).all fun k => ((RS.getD k []).all fun x => vk7 x.2.1 x.2.2) &&
      (Nat.blt (((RS.getD k []).map fun x => x.1.natAbs * 40).sum
        + ((RS.getD (k + 1) []).map fun x => x.1.natAbs * 1).sum) (2 ^ W) &&
        decide (evt t (RS.getD k []) = evz t (RS.getD (k + 1) [])))) = true)
    -- blocks
    {BL : List Bk} (hB : BL.all Bk.ok = true) {cuts : List (List ℕ)} {ch : List (List (ℕ × ℕ × ℕ))}
    (hch : ch.flatten.Perm ((List.range BL.length).flatMap fun b => pcs b 0 (cuts.getD b [])))
    -- one polynomial
    {P : List ℤ} (hP : P.length = RS.length) {D : ℤ} (hD : 0 < D) {M : List (List (List ℤ))}
    {ds : List (List ℕ)} (hM : ((List.range BL.length).all fun b =>
      chol (ds.getD b []) (M.getD b []) && Nat.ble (M.getD b []).length 1000) = true)
    {ig : List Ig} (hi : (ig.all fun g => g.2.2.all (idv g.1)) = true)
    {NL : ℤ} (hL : linZ (evz t) (P.map fun x => D * x) RS = NL)
    {NC : List ℤ} (hC : List.Forall₂ (fun c N => chZ t BL M c = N) ch NC)
    {NI : List ℤ} (hI : List.Forall₂ (fun g N => linZ (idZ t g.1) g.2.1 g.2.2 = N) ig NI)
    (h0 : NL = NC.sum + NI.sum)
    {AL : ℕ} (hAL : (RS.all fun L => Nat.ble (L.map fun x => x.1.natAbs * 1).sum AL) = true)
    (hA : nsm (P.map fun x => D * x) * AL
      + ((ch.map fun c => (c.map fun p => pcA (BL.getD p.1 .nil) (M.getD p.1 []) p.2.1 p.2.2).sum).sum
      + (ig.map fun g => nsm g.2.1 * 80).sum) < 2 ^ W) : Crt P where
  rs k := RS.getD k []
  hc := (ig.filter fun g => Nat.ble 2 g.1).flatMap fun g => hcl D g.2.1 g.2.2
  rs0 := r0
  rsv k hk x hx := by
    have h1 : RS.getD k [] ∈ RS := getD_mem (by omega) _
    exact (vkb_iff (List.all_eq_true.mp (List.all_eq_true.mp rv _ h1) x hx)).1
  hcv x hx := by
    obtain ⟨g, hg, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨hg, hg2⟩ := List.mem_filter.mp hg
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hi g hg) _ (hcl_mem x hx)
    obtain ⟨e, he⟩ : ∃ e, g.1 = e + 2 := ⟨g.1 - 2, by have := Nat.le_of_ble_eq_true hg2; omega⟩
    rw [he] at h1
    simp only [idv, Bool.and_eq_true] at h1
    exact ⟨(vk7_iff h1.1).1.1, (vk7_iff h1.2.1).1.1, Nat.eq_of_beq_eq_true h1.2.2⟩
  step T hT k hk := by
    have h1 := List.all_eq_true.mp rs k (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h1
    obtain ⟨h2, h3, h4⟩ := h1
    have h5 : RS.getD (k + 1) [] ∈ RS := getD_mem (by omega) _
    have h6 := (Rp.evt ht hT (List.all_eq_true.mp h2)).sub
      (Rp.ev ht hT (List.all_eq_true.mp (List.all_eq_true.mp rv _ h5)))
    rw [h4, sub_self] at h6
    have := h6.eq_zero h3
    linarith
  main T hT := by
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    -- the left hand side
    have a1 : Rp (tv T t) (nsm (P.map fun x => D * x) * AL)
        (D * ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * ev T (RS.getD k [])) NL := by
      rw [← linR_range (ev T) P RS hP, ← linR_mul, ← hL]
      refine Rp.lin (fun L hL => ?_) _
      exact (Rp.ev ht hT (List.all_eq_true.mp (List.all_eq_true.mp rv L hL))).mono
        (Nat.le_of_ble_eq_true (List.all_eq_true.mp hAL L hL))
    -- the squares
    have a2 : Rp (tv T t)
        (ch.map fun c => (c.map fun p => pcA (BL.getD p.1 .nil) (M.getD p.1 []) p.2.1 p.2.2).sum).sum
        (ch.map fun c => (c.map fun p => pcR T (BL.getD p.1 .nil) (M.getD p.1 []) p.2.1 p.2.2).sum).sum
        NC.sum := by
      clear h0 hA hch
      induction hC with
      | nil => exact Rp.zero
      | cons h1 _ ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ← h1]
        exact (Rp.lsum fun p _ => Rp.piece ht hT (getD_ok hB p.1) _ _ _).add ih
    -- the identities
    have a3 : Rp (tv T t) (ig.map fun g => nsm g.2.1 * 80).sum
        (ig.map fun g => linR (idR T g.1) g.2.1 g.2.2).sum NI.sum := by
      clear h0 hA
      induction hI with
      | nil => exact Rp.zero
      | cons h1 _ ih =>
        rw [List.all_cons, Bool.and_eq_true] at hi
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ← h1]
        exact (Rp.lin (fun w hw => Rp.idt ht hT (List.all_eq_true.mp hi.1 w hw)) _).add (ih hi.2)
    have a4 := a1.sub (a2.add a3)
    rw [h0, sub_self] at a4
    have a5 := a4.eq_zero hA
    -- squares are nonnegative
    have b1 : 0 ≤ (ch.map fun c =>
        (c.map fun p => pcR T (BL.getD p.1 .nil) (M.getD p.1 []) p.2.1 p.2.2).sum).sum := by
      rw [sum_flat, (hch.map _).sum_eq, sum_flatMap]
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have h1 := List.all_eq_true.mp hM b hb
      rw [Bool.and_eq_true] at h1
      rw [pcs_sum T BL M b (Nat.le_of_ble_eq_true h1.2), List.drop_zero, List.drop_zero]
      have h2 := getD_ok hB b
      simp only [Bk.ok, Bool.and_eq_true, List.all_eq_true] at h2
      exact block_nonneg hT h2.1 h2.2 h1.1
    rw [ig_sum hT hD.ne' hi, div_le_iff₀ hD']
    linarith

end BeatLieb.V2
