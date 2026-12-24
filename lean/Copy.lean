import Shannon

/-! Two rows drawn independently given a common key, and the Zhang–Yeung
inequality obtained from them. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation

/-! ### Entropy profiles of rows which may repeat -/

section rows
variable {Ω α V : Type} [Fintype Ω] [Fintype V] {p : Ω → ℝ}

def prof (p : Ω → ℝ) (row : Ω → V → α) (A : Finset V) : ℝ := entropy p fun x => pad A (row x)

theorem prof_sub (hp : Law p) (pp : ∀ x, 0 < p x) (row : Ω → V → α) {X Y U L : Finset V}
    (hU : ∀ v, v ∈ U ↔ v ∈ X ∨ v ∈ Y) (hL : ∀ v, v ∈ L → v ∈ X ∧ v ∈ Y) :
    prof p row U + prof p row L ≤ prof p row X + prof p row Y := by
  have e : prof p row U = entropy p fun x => (pad X (row x), pad Y (row x)) := by
    refine entropy_partition (fun x y => ?_) p
    rw [Prod.mk.injEq, pad_eq, pad_eq, pad_eq]
    exact ⟨fun h => ⟨fun v hv => h v ((hU v).mpr (Or.inl hv)),
      fun v hv => h v ((hU v).mpr (Or.inr hv))⟩,
      fun h v hv => ((hU v).mp hv).elim (h.1 v) (h.2 v)⟩
  rw [e]
  exact submodular hp pp (fun x y h => pad_eq.mpr ((pad_eq.mp h).mono fun v hv => (hL v hv).1))
    fun x y h => pad_eq.mpr ((pad_eq.mp h).mono fun v hv => (hL v hv).2)

theorem prof_empty (hp : Law p) (row : Ω → V → α) : prof p row ∅ = 0 := by
  have : ∀ x, loss p (fun x => pad ∅ (row x)) x = 0 :=
    loss_const hp fun x y => pad_eq.mpr fun v hv => absurd hv (notMem_empty v)
  change expect p (fun x => loss p (fun x => pad ∅ (row x)) x) = 0
  simp only [this]
  exact mean_const hp 0

end rows

/-! ### Conditionally independent copies -/

section twin
variable {Ω β γ κ : Type} [Fintype Ω] {p : Ω → ℝ} {c : Ω → γ}

/-- Pairs with the same key. -/
structure Twin (c : Ω → γ) where
  one : Ω
  two : Ω
  same : c two = c one

/-- Pairs with the same key as a subtype. -/
def twinEquiv (c : Ω → γ) : {z : Ω × Ω // c z.2 = c z.1} ≃ Twin c where
  toFun z := ⟨z.1.1, z.1.2, z.2⟩
  invFun z := ⟨(z.one, z.two), z.same⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Twin c) := Fintype.ofEquiv _ (twinEquiv c)

/-- Two rows drawn independently given their common key. -/
def twin (p : Ω → ℝ) (c : Ω → γ) (z : Twin c) : ℝ := p z.one * p z.two / mass p c z.one

theorem twin_pos (pp : ∀ x, 0 < p x) (z : Twin c) : 0 < twin p c z :=
  div_pos (mul_pos (pp _) (pp _)) (mass_pos pp c _)

theorem twin_sum (G : Ω → Ω → ℝ) :
    ∑ z : Twin c, twin p c z * G z.one z.two =
      ∑ x, p x * (mass p c x)⁻¹ * ∑ y, if c y = c x then p y * G x y else 0 := by
  rw [← (twinEquiv c).sum_comp]
  change ∑ z : {z : Ω × Ω // c z.2 = c z.1},
    p z.1.1 * p z.1.2 / mass p c z.1.1 * G z.1.1 z.1.2 = _
  rw [← sum_subtype (univ.filter fun z : Ω × Ω => c z.2 = c z.1) (by simp)
    fun z : Ω × Ω => p z.1 * p z.2 / mass p c z.1 * G z.1 z.2, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  dsimp only
  split
  · rw [div_eq_mul_inv]
    ring
  · rw [mul_zero]

theorem twin_fst (pp : ∀ x, 0 < p x) (g : Ω → ℝ) :
    ∑ z : Twin c, twin p c z * g z.one = ∑ x, p x * g x := by
  rw [twin_sum fun x _ => g x]
  refine sum_congr rfl fun x _ => ?_
  have : (∑ y, if c y = c x then p y * g x else 0) = mass p c x * g x := by
    unfold mass
    rw [sum_mul]
    exact sum_congr rfl fun y _ => by split <;> simp
  rw [this, mul_assoc, ← mul_assoc (mass p c x)⁻¹, inv_mul_cancel₀ (mass_pos pp c x).ne', one_mul]

theorem twin_snd (pp : ∀ x, 0 < p x) (g : Ω → ℝ) :
    ∑ z : Twin c, twin p c z * g z.two = ∑ x, p x * g x := by
  rw [twin_sum fun _ y => g y]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have : ∀ x, p x * (mass p c x)⁻¹ * (if c y = c x then p y * g y else 0) =
      (if c x = c y then p x else 0) * ((mass p c y)⁻¹ * (p y * g y)) := by
    intro x
    by_cases h : c x = c y
    · rw [if_pos h, if_pos h.symm, const_mass p h]
      ring
    · rw [if_neg h, if_neg (Ne.symm h)]
      ring
  rw [sum_congr rfl fun x _ => this x, ← sum_mul]
  change mass p c y * _ = _
  rw [← mul_assoc, mul_inv_cancel₀ (mass_pos pp c y).ne', one_mul]

theorem twin_law (hp : Law p) (pp : ∀ x, 0 < p x) : Law (twin p c) := by
  refine ⟨fun z => (twin_pos pp z).le, ?_⟩
  have := twin_fst (c := c) pp fun _ => 1
  simpa [hp.total] using this

theorem pr_weight {Λ : Type} [Fintype Λ] (q : Λ → ℝ) (f : Λ → β) (b : β) :
    pr q f b = ∑ z, q z * if f z = b then 1 else 0 := by
  simp [pr, sum_filter]

theorem twin_entropy_fst (pp : ∀ x, 0 < p x) (f : Ω → β) :
    entropy (twin p c) (fun z => f z.one) = entropy p f := by
  refine entropy_congr fun b => ?_
  rw [pr_weight, pr_weight, twin_fst pp fun x => if f x = b then 1 else 0]

theorem twin_entropy_snd (pp : ∀ x, 0 < p x) (f : Ω → β) :
    entropy (twin p c) (fun z => f z.two) = entropy p f := by
  refine entropy_congr fun b => ?_
  rw [pr_weight, pr_weight, twin_snd pp fun x => if f x = b then 1 else 0]

theorem twin_mass (k : Ω → κ) (z : Twin c) :
    mass (twin p c) (fun z => (z.one, k z.two)) z =
      p z.one * mass p (fun y => (c y, k y)) z.two / mass p c z.one := by
  have a : mass (twin p c) (fun z => (z.one, k z.two)) z =
      ∑ y : Twin c, twin p c y * if (y.one, k y.two) = (z.one, k z.two) then 1 else 0 := by
    unfold mass
    exact sum_congr rfl fun y _ => by split <;> simp
  rw [a, twin_sum fun x y => if (x, k y) = (z.one, k z.two) then 1 else 0]
  rw [sum_eq_single z.one]
  · rw [div_eq_mul_inv, mul_right_comm]
    congr 1
    unfold mass
    congr 1
    refine sum_congr rfl fun y _ => ?_
    simp only [Prod.mk.injEq, true_and, z.same]
    by_cases h1 : c y = c z.one <;> by_cases h2 : k y = k z.two <;> simp [h1, h2]
  · intro x _ n
    rw [sum_eq_zero, mul_zero]
    intro y _
    simp [n]
  · exact fun h => absurd (mem_univ _) h

/-- Given the key the second row carries no information on the first. -/
theorem twin_joint (pp : ∀ x, 0 < p x) (k : Ω → κ) :
    entropy (twin p c) (fun z => (z.one, k z.two)) =
      entropy p id + entropy p (fun y => (c y, k y)) - entropy p c := by
  have e : ∀ z : Twin c, loss (twin p c) (fun z => (z.one, k z.two)) z =
      loss p id z.one + loss p (fun y => (c y, k y)) z.two - loss p c z.one := by
    intro z
    have h1 := pp z.one
    have h2 := mass_pos pp (fun y => (c y, k y)) z.two
    have h3 := mass_pos pp c z.one
    unfold loss
    rw [twin_mass, Real.log_div (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne', mass_id]
    ring
  unfold entropy expect
  simp only [e, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [twin_fst pp (loss p id), twin_snd pp (loss p fun y => (c y, k y)), twin_fst pp (loss p c)]

end twin

/-! ### The inequality -/

/-- Eleven elemental inequalities on five columns. -/
theorem five_columns {Ω α : Type} [Fintype Ω] {p : Ω → ℝ} (hp : Law p) (pp : ∀ x, 0 < p x)
    (row : Ω → Fin 5 → α) :
    let h := prof p row
    h {2} + h {3} - h {2, 3} ≤
      (h {0, 2} + h {0, 3} - h {0, 2, 3} - h {0}) + (h {1, 2} + h {1, 3} - h {1, 2, 3} - h {1}) +
      (h {0} + h {1} - h {0, 1}) + (h {2, 4} + h {3, 4} - h {2, 3, 4} - h {4}) +
      (h {2, 3} + h {3, 4} - h {2, 3, 4} - h {3}) + (h {2, 3} + h {2, 4} - h {2, 3, 4} - h {2}) +
      3 * (h {2, 3, 4} + h {0, 1, 2, 3} - h univ - h {2, 3}) := by
  intro h
  have z : h ∅ = 0 := prof_empty hp row
  have s {X Y U L : Finset (Fin 5)} (hU : ∀ v, v ∈ U ↔ v ∈ X ∨ v ∈ Y)
      (hL : ∀ v, v ∈ L → v ∈ X ∧ v ∈ Y) : h U + h L ≤ h X + h Y := prof_sub hp pp row hU hL
  have h1 := s (X := {0, 4}) (Y := {1, 4}) (U := {0, 1, 4}) (L := {4}) (by decide) (by decide)
  have h2 := s (X := {0, 2}) (Y := {2, 4}) (U := {0, 2, 4}) (L := {2}) (by decide) (by decide)
  have h3 := s (X := {0, 3}) (Y := {3, 4}) (U := {0, 3, 4}) (L := {3}) (by decide) (by decide)
  have h4 := s (X := {0, 1, 2, 3}) (Y := {1, 2, 3, 4}) (U := univ) (L := {1, 2, 3})
    (by decide) (by decide)
  have h5 := s (X := {1, 2}) (Y := {2, 4}) (U := {1, 2, 4}) (L := {2}) (by decide) (by decide)
  have h6 := s (X := {1, 3}) (Y := {3, 4}) (U := {1, 3, 4}) (L := {3}) (by decide) (by decide)
  have h7 := s (X := {0, 1, 2, 3}) (Y := {0, 2, 3, 4}) (U := univ) (L := {0, 2, 3})
    (by decide) (by decide)
  have h8 := s (X := {0, 2, 4}) (Y := {0, 3, 4}) (U := {0, 2, 3, 4}) (L := {0, 4})
    (by decide) (by decide)
  have h9 := s (X := {1, 2, 4}) (Y := {1, 3, 4}) (U := {1, 2, 3, 4}) (L := {1, 4})
    (by decide) (by decide)
  have h10 := s (X := {0, 1, 2}) (Y := {0, 1, 4}) (U := {0, 1, 2, 4}) (L := {0, 1})
    (by decide) (by decide)
  have h11 := s (X := {0, 1, 2, 3}) (Y := {0, 1, 2, 4}) (U := univ) (L := {0, 1, 2})
    (by decide) (by decide)
  linarith

/-- The coefficients of the Zhang–Yeung form (10), with the columns
`A, B, C, D` numbered from zero. -/
def zyInt (A : Finset (Fin 4)) : ℤ :=
  if A = {2, 3} ∨ A = {0, 2} ∨ A = {0, 3} then 3
  else if A = {1, 2} ∨ A = {1, 3} then 1
  else if A = {0} ∨ A = {0, 1} ∨ A = {1, 2, 3} then -1
  else if A = {2} ∨ A = {3} then -2
  else if A = {0, 2, 3} then -4 else 0

def zy (A : Finset (Fin 4)) : ℝ := zyInt A

/-- The terms of the form. -/
def zyTerms : Finset (Finset (Fin 4)) :=
  {{2, 3}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {0}, {0, 1}, {1, 2, 3}, {2}, {3}, {0, 2, 3}}

theorem form_zy (h : Finset (Fin 4) → ℝ) : form zy h =
    3 * (h {2, 3} + h {0, 2} + h {0, 3}) + (h {1, 2} + h {1, 3}) -
      (h {0} + h {0, 1} + h {1, 2, 3}) - 2 * (h {2} + h {3}) - 4 * h {0, 2, 3} := by
  have out : ∀ A, A ∉ zyTerms → zyInt A = 0 := by decide
  rw [form, ← sum_subset (subset_univ zyTerms) fun A _ hA => by rw [zy, out A hA]; simp]
  unfold zyTerms zy
  iterate 10 rw [sum_insert (by decide)]
  rw [sum_singleton]
  have e1 : zyInt {2, 3} = 3 := by decide
  have e2 : zyInt {0, 2} = 3 := by decide
  have e3 : zyInt {0, 3} = 3 := by decide
  have e4 : zyInt {1, 2} = 1 := by decide
  have e5 : zyInt {1, 3} = 1 := by decide
  have e6 : zyInt {0} = -1 := by decide
  have e7 : zyInt {0, 1} = -1 := by decide
  have e8 : zyInt {1, 2, 3} = -1 := by decide
  have e9 : zyInt {2} = -2 := by decide
  have e10 : zyInt {3} = -2 := by decide
  have e11 : zyInt {0, 2, 3} = -4 := by decide
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  push_cast
  ring

/-- Equation (10): the form in terms of mutual informations. -/
theorem zy_information (h : Finset (Fin 4) → ℝ) : form zy h =
    (h {0} + h {1} - h {0, 1}) + (h {0} + h {2, 3} - h {0, 2, 3}) +
      3 * (h {0, 2} + h {0, 3} - h {0, 2, 3} - h {0}) +
      (h {1, 2} + h {1, 3} - h {1, 2, 3} - h {1}) - 2 * (h {2} + h {3} - h {2, 3}) := by
  rw [form_zy]
  ring

variable {S : Schema (Fin 4)}

/-- The Zhang–Yeung inequality. -/
theorem zhang_yeung (S : Schema (Fin 4)) : Valid S zy := by
  intro M
  let c : M.Ω → Fin 4 → Option M.α := M.key {2, 3}
  let q := twin M.p c
  let row : Twin c → Fin 5 → M.α := fun z =>
    ![M.row z.one 0, M.row z.one 1, M.row z.one 2, M.row z.one 3, M.row z.two 0]
  have five := five_columns (twin_law (c := c) M.law M.pos) (twin_pos M.pos) row
  have cd (z : Twin c) : M.row z.two 2 = M.row z.one 2 ∧ M.row z.two 3 = M.row z.one 3 :=
    ⟨M.key_eq.mp z.same 2 (by decide), M.key_eq.mp z.same 3 (by decide)⟩
  -- marginals on the first row
  have fst {A : Finset (Fin 5)} {B : Finset (Fin 4)}
      (h : ∀ v, v ∈ A ↔ ∃ w ∈ B, v = w.castSucc) : prof q row A = M.H B := by
    refine Eq.trans ?_ (twin_entropy_fst (c := c) M.pos (M.key B))
    refine entropy_partition (fun x y => ?_) q
    rw [pad_eq, M.key_eq]
    have r (z : Twin c) (w : Fin 4) : row z w.castSucc = M.row z.one w := by
      fin_cases w <;> rfl
    constructor
    · intro g w hw
      have := g w.castSucc ((h _).mpr ⟨w, hw, rfl⟩)
      rwa [r, r] at this
    · intro g v hv
      obtain ⟨w, hw, rfl⟩ := (h v).mp hv
      rw [r, r]
      exact g w hw
  -- marginals on the second row
  have snd {A : Finset (Fin 5)} {B : Finset (Fin 4)} (f : Fin 4 → Fin 5) (f0 : f 0 = 4)
      (f2 : f 2 = 2) (f3 : f 3 = 3) (nB : 1 ∉ B) (h : ∀ v, v ∈ A ↔ ∃ w ∈ B, v = f w) :
      prof q row A = M.H B := by
    refine Eq.trans ?_ (twin_entropy_snd (c := c) M.pos (M.key B))
    refine entropy_partition (fun x y => ?_) q
    rw [pad_eq, M.key_eq]
    have r (z : Twin c) (w : Fin 4) (hw : w ∈ B) : row z (f w) = M.row z.two w := by
      fin_cases w
      · exact congrArg (row z) f0
      · exact absurd hw nB
      · exact (congrArg (row z) f2).trans (cd z).1.symm
      · exact (congrArg (row z) f3).trans (cd z).2.symm
    constructor
    · intro g w hw
      have := g (f w) ((h _).mpr ⟨w, hw, rfl⟩)
      rwa [r _ _ hw, r _ _ hw] at this
    · intro g v hv
      obtain ⟨w, hw, rfl⟩ := (h v).mp hv
      rw [r _ _ hw, r _ _ hw]
      exact g w hw
  have all : prof q row univ = M.H univ + M.H {0, 2, 3} - M.H {2, 3} := by
    have t := twin_joint (c := c) M.pos fun y => M.row y 0
    have a : prof q row univ = entropy q (fun z => (z.one, M.row z.two 0)) := by
      refine entropy_partition (fun x y => ?_) q
      rw [pad_eq, Prod.mk.injEq]
      constructor
      · intro g
        refine ⟨M.distinct (funext fun w => ?_), g 4 (mem_univ _)⟩
        fin_cases w
        · exact g 0 (mem_univ _)
        · exact g 1 (mem_univ _)
        · exact g 2 (mem_univ _)
        · exact g 3 (mem_univ _)
      · rintro ⟨e1, e2⟩ v _
        fin_cases v
        · exact congrFun (congrArg M.row e1) 0
        · exact congrFun (congrArg M.row e1) 1
        · exact congrFun (congrArg M.row e1) 2
        · exact congrFun (congrArg M.row e1) 3
        · exact e2
    have b : entropy M.p id = M.H univ :=
      entropy_partition (fun x y => ⟨fun e => congrArg _ e, fun e => M.key_univ e⟩) M.p
    have d : entropy M.p (fun y => (c y, M.row y 0)) = M.H {0, 2, 3} := by
      refine entropy_partition (fun x y => ?_) M.p
      rw [Prod.mk.injEq, M.key_eq, M.key_eq]
      constructor
      · rintro ⟨g, g0⟩ v hv
        rcases (by decide : ∀ v : Fin 4, v ∈ ({0, 2, 3} : Finset (Fin 4)) →
          v = 0 ∨ v ∈ ({2, 3} : Finset (Fin 4))) v hv with rfl | hv
        · exact g0
        · exact g v hv
      · exact fun g => ⟨g.mono (by decide), g 0 (by decide)⟩
    rw [a, t, b, d]
    rfl
  let f : Fin 4 → Fin 5 := ![4, 1, 2, 3]
  dsimp only at five
  rw [fst (A := {2}) (B := {2}) (by decide), fst (A := {3}) (B := {3}) (by decide),
    fst (A := {2, 3}) (B := {2, 3}) (by decide), fst (A := {0, 2}) (B := {0, 2}) (by decide),
    fst (A := {0, 3}) (B := {0, 3}) (by decide), fst (A := {0, 2, 3}) (B := {0, 2, 3}) (by decide),
    fst (A := {0}) (B := {0}) (by decide), fst (A := {1, 2}) (B := {1, 2}) (by decide),
    fst (A := {1, 3}) (B := {1, 3}) (by decide), fst (A := {1, 2, 3}) (B := {1, 2, 3}) (by decide),
    fst (A := {1}) (B := {1}) (by decide), fst (A := {0, 1}) (B := {0, 1}) (by decide),
    fst (A := {0, 1, 2, 3}) (B := univ) (by decide), all,
    snd (A := {2, 4}) (B := {0, 2}) f rfl rfl rfl (by decide) (by decide),
    snd (A := {3, 4}) (B := {0, 3}) f rfl rfl rfl (by decide) (by decide),
    snd (A := {2, 3, 4}) (B := {0, 2, 3}) f rfl rfl rfl (by decide) (by decide),
    snd (A := {4}) (B := {0}) f rfl rfl rfl (by decide) (by decide)] at five
  rw [form_zy]
  linarith

end Deviation
