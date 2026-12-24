import Copy
import Listed
import Least

/-! The worked examples of Section 3: prices of mutual information and of
the Zhang–Yeung form. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation

/-! ### Mutual information -/

theorem cost_eq {V : Type} [Fintype V] {S : Schema V} {a : Finset V → ℝ} {c : ℝ}
    (up : ∀ d, Incr S d → d univ ≤ 1 → -form a d ≤ c)
    (low : ∃ d, Incr S d ∧ d univ ≤ 1 ∧ c = -form a d) : cost S a = c :=
  (cost_isGreatest S a).unique ⟨low, by rintro _ ⟨d, hd, h1, rfl⟩; exact up d hd h1⟩

/-- The indicator of the full set. -/
def crown {V : Type} [Fintype V] (A : Finset V) : ℝ := if A = univ then 1 else 0

theorem crown_univ {V : Type} [Fintype V] : crown (univ : Finset V) = 1 := if_pos rfl

theorem crown_ne {V : Type} [Fintype V] {A : Finset V} (h : A ≠ univ) : crown A = 0 := if_neg h

theorem crown_incr {V : Type} [Fintype V] [Nonempty V] : Incr (∅ : Schema V) crown := by
  refine ⟨crown_ne (univ_nonempty (α := V)).ne_empty.symm, fun A B s => ?_, fun A => ?_⟩
  · by_cases h : A = univ
    · have h' : B = univ := univ_subset_iff.mp (h ▸ s)
      rw [h, h']
    · rw [crown_ne h]
      unfold crown
      split <;> norm_num
  · rw [cl_empty_schema]

/-- `I(X;Y|Z)` on the columns `X, Y, Z`. -/
def condInfo (A : Finset (Fin 3)) : ℝ :=
  if A = {0, 2} ∨ A = {1, 2} then 1 else if A = {2} ∨ A = univ then -1 else 0

theorem form_condInfo (h : Finset (Fin 3) → ℝ) :
    form condInfo h = h {0, 2} + h {1, 2} - h univ - h {2} := by
  let L : Finset (Finset (Fin 3)) := {{0, 2}, {1, 2}, univ, {2}}
  have out : ∀ A, A ∉ L → ¬(A = {0, 2} ∨ A = {1, 2}) ∧ ¬(A = {2} ∨ A = univ) := by decide
  rw [form, ← sum_subset (subset_univ L) fun A _ hA => by
    rw [condInfo, if_neg (out A hA).1, if_neg (out A hA).2, zero_mul]]
  iterate 3 rw [sum_insert (by decide)]
  rw [sum_singleton]
  have e1 : condInfo {0, 2} = 1 := if_pos (by decide)
  have e2 : condInfo {1, 2} = 1 := if_pos (by decide)
  have e3 : condInfo univ = -1 := (if_neg (by decide)).trans (if_pos (by decide))
  have e4 : condInfo {2} = -1 := (if_neg (by decide)).trans (if_pos (by decide))
  rw [e1, e2, e3, e4]
  ring

/-- Conditional mutual information has price one. -/
theorem cost_condInfo : cost ∅ condInfo = 1 := by
  refine cost_eq (fun d hd h1 => ?_) ⟨_, crown_incr, crown_univ.le, ?_⟩
  · rw [form_condInfo]
    have := hd.mono (show ({2} : Finset (Fin 3)) ⊆ {0, 2} by decide)
    have := hd.nonneg {1, 2}
    linarith
  · rw [form_condInfo, crown_ne (by decide), crown_ne (by decide), crown_univ,
      crown_ne (by decide)]
    norm_num

/-- `I(X;Y)` on two columns. -/
def info (A : Finset (Fin 2)) : ℝ :=
  if A = {0} ∨ A = {1} then 1 else if A = univ then -1 else 0

theorem form_info (h : Finset (Fin 2) → ℝ) : form info h = h {0} + h {1} - h univ := by
  let L : Finset (Finset (Fin 2)) := {{0}, {1}, univ}
  have out : ∀ A, A ∉ L → ¬(A = {0} ∨ A = {1}) ∧ ¬A = univ := by decide
  rw [form, ← sum_subset (subset_univ L) fun A _ hA => by
    rw [info, if_neg (out A hA).1, if_neg (out A hA).2, zero_mul]]
  iterate 2 rw [sum_insert (by decide)]
  rw [sum_singleton]
  have e1 : info {0} = 1 := if_pos (by decide)
  have e2 : info {1} = 1 := if_pos (by decide)
  have e3 : info univ = -1 := (if_neg (by decide)).trans (if_pos rfl)
  rw [e1, e2, e3]
  ring

/-- The dependency `X → Y`. -/
def oneDep : Schema (Fin 2) := {({0}, {1})}

theorem oneDep_top : cl oneDep {0} = univ := by
  refine univ_subset_iff.mp fun v _ => ?_
  have h0 : (0 : Fin 2) ∈ cl oneDep {0} := subset_cl _ _ (mem_singleton_self 0)
  have h1 : (1 : Fin 2) ∈ cl oneDep {0} :=
    closed_cl oneDep {0} ({0}, {1}) rfl (subset_cl _ _) (mem_singleton_self 1)
  fin_cases v
  · exact h0
  · exact h1

/-- When `X → Y` is imposed the observed information is the loss on `Y`. -/
theorem info_loss (M : Model oneDep) (x : M.Ω) : form info (M.s x) = M.s x {1} := by
  rw [form_info, ← (M.s_incr x).flat {0}, oneDep_top]
  ring

theorem cost_info : cost oneDep info = 0 := by
  refine cost_eq (fun d hd _ => ?_) ⟨0, incr_zero _, zero_le_one, by rw [form_zero, neg_zero]⟩
  rw [form_info, ← hd.flat {0}, oneDep_top]
  linarith [hd.nonneg {1}]

/-! ### The Zhang–Yeung form -/

/-- The transfers of Section 3 bound the negated form at every increasing
profile: one unit from `A` to `AC`, two from `C` to `CD`, two from `D` to `AD`. -/
def zyMove (A B : Finset (Fin 4)) : ℤ :=
  if A = {0} ∧ B = {0, 2} then 1
  else if A = {2} ∧ B = {2, 3} then 2 else if A = {3} ∧ B = {0, 3} then 2 else 0

/-- Weights after the transfers. -/
def zyLeft (A : Finset (Fin 4)) : ℤ := -zyInt A - ∑ B, zyMove A B + ∑ B, zyMove B A

theorem zyMove_forward : ∀ A B, 0 ≤ zyMove A B ∧ (0 < zyMove A B → A ⊂ B) := by decide +kernel

/-- Only `AB`, `ACD` and `BCD` keep positive weight, six in total. -/
theorem zyLeft_values : zyLeft {0, 1} = 1 ∧ zyLeft {0, 2, 3} = 4 ∧ zyLeft {1, 2, 3} = 1 ∧
    ∀ A, A ≠ {0, 1} → A ≠ {0, 2, 3} → A ≠ {1, 2, 3} → zyLeft A ≤ 0 := by decide +kernel

theorem zyLeft_total : ∑ A, max 0 (zyLeft A) = 6 := by decide +kernel

/-- The negative coefficients have total magnitude eleven. -/
theorem zy_negative_total : ∑ A, max 0 (-zyInt A) = 11 := by decide +kernel

theorem zy_upper {S : Schema (Fin 4)} {d : Finset (Fin 4) → ℝ} (hd : Incr S d) :
    -form zy d ≤ 6 * d univ := by
  rw [form_zy]
  have h1 := hd.mono (show ({0} : Finset (Fin 4)) ⊆ {0, 2} by decide)
  have h2 := hd.mono (show ({2} : Finset (Fin 4)) ⊆ {2, 3} by decide)
  have h3 := hd.mono (show ({3} : Finset (Fin 4)) ⊆ {0, 3} by decide)
  have := hd.nonneg {0, 2}
  have := hd.nonneg {0, 3}
  have := hd.nonneg {2, 3}
  have := hd.nonneg {1, 2}
  have := hd.nonneg {1, 3}
  have := hd.le_top {0, 1}
  have := hd.le_top {0, 2, 3}
  have := hd.le_top {1, 2, 3}
  linarith

/-- The upward closure of `AB`, `ACD`, `BCD`. -/
def zyFamily : Finset (Finset (Fin 4)) :=
  univ.filter fun A => {0, 1} ⊆ A ∨ {0, 2, 3} ⊆ A ∨ {1, 2, 3} ⊆ A

theorem zyFamily_up : UpFamily ∅ zyFamily := by
  refine ⟨fun _ _ _ h => absurd h (Set.notMem_empty _), fun C hC D _ s => ?_, ?_⟩
  · refine mem_filter.mpr ⟨mem_univ D, ?_⟩
    rcases (mem_filter.mp hC).2 with h | h | h
    · exact Or.inl (h.trans s)
    · exact Or.inr (Or.inl (h.trans s))
    · exact Or.inr (Or.inr (h.trans s))
  · rw [cl_empty_schema]
    intro h
    exact absurd (mem_filter.mp h).2 (by decide)

theorem zyFamily_gain : gain ∅ zy zyFamily = 6 := by
  have l (A : Finset (Fin 4)) : level ∅ zyFamily A =
      if {0, 1} ⊆ A ∨ {0, 2, 3} ⊆ A ∨ {1, 2, 3} ⊆ A then 1 else 0 := by
    unfold level zyFamily
    rw [cl_empty_schema]
    simp only [mem_filter, mem_univ, true_and]
  rw [← form_level, form_zy]
  simp only [l]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_pos (by decide), if_pos (by decide),
    if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  norm_num

/-- The Zhang–Yeung form has price six. -/
theorem cost_zy : cost ∅ zy = 6 :=
  le_antisymm (cost_le fun U hU => by
    rw [← form_level zy U]
    refine (zy_upper (level_incr hU)).trans ?_
    linarith [level_le_one (S := ∅) U univ]) (zyFamily_gain ▸ gain_le_cost zy zyFamily_up)

/-- Theorem 1 for the Zhang–Yeung form. -/
theorem zy_moment {l : ℝ} (hl : 0 < l) :
    (∀ M : Model (∅ : Schema (Fin 4)), M.moment zy l ≤ 1) ↔ l ≤ 1 / 6 := by
  have t := (one_observation (S := ∅) (a := zy) hl).out 0 1
  rw [cost_zy] at t
  rw [← t, le_div_iff₀ (by norm_num)]
  exact and_iff_right (zhang_yeung ∅)

theorem zy_term_iff (A : Finset (Fin 4)) : A ∈ terms ∅ zy ↔ A ∈ zyTerms := by
  have z : ∀ A : Finset (Fin 4), A ≠ ∅ ∧ zyInt A ≠ 0 ↔ A ∈ zyTerms := by decide +kernel
  rw [← z, mem_terms_iff, cl_empty_schema]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨A, ?_, cl_empty_schema A⟩⟩
  · rintro ⟨B, hB, e⟩
    rw [cl_empty_schema] at e
    rw [← e]
    exact fun h => hB (by rw [zy, h, Int.cast_zero])
  · exact fun e => h (by exact_mod_cast (show ((zyInt A : ℤ) : ℝ) = 0 from e))

/-- The maximal omitted sets are the five pairs other than `AB`. -/
theorem zy_tops {U : Finset (Term ∅ zy)}
    (hU : ∀ C, C ∈ U ↔ C.1 = {0, 1} ∨ C.1 = {0, 2, 3} ∨ C.1 = {1, 2, 3}) (A : Finset (Fin 4)) :
    A ∈ tops U ↔ A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 3} ∨ A = {1, 3} ∨ A = {2, 3} := by
  have om (A : Finset (Fin 4)) : A ∈ omitted U ↔
      A = ∅ ∨ A ∈ zyTerms ∧ ¬(A = {0, 1} ∨ A = {0, 2, 3} ∨ A = {1, 2, 3}) := by
    rw [mem_omitted, cl_empty_schema]
    refine or_congr_right ⟨?_, fun h => ⟨(zy_term_iff A).mpr h.1, fun e => h.2 ((hU _).mp e)⟩⟩
    rintro ⟨h, n⟩
    exact ⟨(zy_term_iff A).mp h, fun e => n ((hU ⟨A, h⟩).mpr e)⟩
  have fin : ∀ A : Finset (Fin 4),
      ((A = ∅ ∨ A ∈ zyTerms ∧ ¬(A = {0, 1} ∨ A = {0, 2, 3} ∨ A = {1, 2, 3})) ∧
        ∀ D, (D = ∅ ∨ D ∈ zyTerms ∧ ¬(D = {0, 1} ∨ D = {0, 2, 3} ∨ D = {1, 2, 3})) →
          A ⊆ D → D = A) ↔
      A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 3} ∨ A = {1, 3} ∨ A = {2, 3} := by decide +kernel
  rw [← fin A, mem_tops, om]
  exact and_congr_right fun _ => forall_congr' fun D => imp_congr_left (om D)

end Deviation
