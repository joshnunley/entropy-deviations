import Degrees

/-! The two-column grid example for the signed test: the root alone never
violates the bound, while one further row on each axis gives four against
three. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ENNReal
open Finset Real
namespace Deviation

section general
variable {V : Type} [Fintype V] {K : Type} [Fintype K]

theorem mem_suppliers {C : K → Finset V} {A : Finset V} {s : Option K} :
    s ∈ suppliers C A ↔ A ⊆ contact C s :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

theorem rowGap_univ (h : Finset (Option K × V) → ℝ) (s : Option K) (A : Finset V) :
    rowGap h s A univ = h (strip s univ) - h (strip s A) := by
  rw [rowGap, union_eq_right.mpr (subset_univ A)]

end general

/-- `H(XY) + 2 H(Y|X) + 2 H(X|Y) ≤ 3 H(XY)` for the root alone. -/
theorem root_alone {h : Finset (Fin 2) → ℝ} (hh : h ∈ cone (∅ : Schema (Fin 2))) :
    h univ + 2 * (h univ - h {0}) + 2 * (h univ - h {1}) ≤ 3 * h univ := by
  have s : h univ + h ∅ ≤ h {0} + h {1} := by
    convert cone_submodular hh {0} {1} using 3 <;> ext v <;> fin_cases v <;> simp
  have := (cone_incr hh).nonneg ∅
  linarith

/-- The two degrees, both with values on all columns. -/
def axes (i : Fin 2) : Local (Fin 2) := ⟨{i}, univ⟩

/-- The table size as a global query. -/
def total (_ : Unit) : Global (Fin 2) := ⟨∅, univ, ⊤, ENNReal.top_ne_zero⟩

/-- The contacts for this list of queries. -/
def axisContact : Fin 2 ⊕ Unit → Finset (Fin 2) := queryContact ∅ axes

theorem axisContact_inl (i : Fin 2) : axisContact (Sum.inl i) = {i} := cl_empty_schema _

theorem axisContact_inr (u : Unit) : axisContact (Sum.inr u) = ∅ := cl_empty_schema _

theorem flip_ne : ∀ i : Fin 2, i + 1 ≠ i := by decide

theorem flip_eq : ∀ i v : Fin 2, v ≠ i → v = i + 1 := by decide

/-- All columns except the other coordinate of the row on axis `i`. -/
def axisSet (i : Fin 2) : Finset (Option (Fin 2 ⊕ Unit) × Fin 2) :=
  univ.filter fun z => ¬(z.1 = some (Sum.inl i) ∧ z.2 ≠ i)

theorem axisSet_closed (i : Fin 2) : Closed (linked ∅ axisContact) (axisSet i) := by
  rintro d (⟨_, _, h, _⟩ | ⟨s, v, hv, rfl | rfl⟩) _ u hu
  · exact absurd h (Set.notMem_empty _)
  · rw [mem_singleton.mp hu]
    exact mem_filter.mpr ⟨mem_univ _, fun e => absurd e.1 (by simp)⟩
  · rw [mem_singleton.mp hu]
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro ⟨rfl, ne⟩
    rw [contact, axisContact_inl, mem_singleton] at hv
    exact ne hv

theorem axisSet_ne (i : Fin 2) : axisSet i ≠ univ := by
  intro h
  have := h ▸ mem_univ ((some (Sum.inl i) : Option (Fin 2 ⊕ Unit)), i + 1)
  exact (mem_filter.mp this).2 ⟨rfl, flip_ne i⟩

/-- A constant root and one bit on each axis. -/
def cross2 : Finset (Option (Fin 2 ⊕ Unit) × Fin 2) → ℝ := share (axisSet 0) + share (axisSet 1)

theorem cross2_mem : cross2 ∈ coupled ∅ axisContact := by
  rw [coupled_eq]
  exact cone_add (share_mem (axisSet_closed 0) (axisSet_ne 0))
    (share_mem (axisSet_closed 1) (axisSet_ne 1))

theorem share_strip (i : Fin 2) (s : Option (Fin 2 ⊕ Unit)) (A : Finset (Fin 2)) :
    share (axisSet i) (strip s A) = if s = some (Sum.inl i) ∧ i + 1 ∈ A then 1 else 0 := by
  by_cases h : s = some (Sum.inl i) ∧ i + 1 ∈ A
  · rw [if_pos h]
    refine share_out fun sub => ?_
    exact (mem_filter.mp (sub (mem_strip.mpr ⟨rfl, h.2⟩ :
      (s, i + 1) ∈ strip s A))).2 ⟨h.1, flip_ne i⟩
  · rw [if_neg h]
    refine share_in fun z hz => mem_filter.mpr ⟨mem_univ _, fun e => h ?_⟩
    obtain ⟨a, b⟩ := mem_strip.mp hz
    exact ⟨a ▸ e.1, flip_eq i z.2 e.2 ▸ b⟩

theorem cross2_strip (s : Option (Fin 2 ⊕ Unit)) (A : Finset (Fin 2)) :
    cross2 (strip s A) = (if s = some (Sum.inl 0) ∧ 1 ∈ A then 1 else 0) +
      if s = some (Sum.inl 1) ∧ 0 ∈ A then 1 else 0 := by
  rw [cross2, Pi.add_apply, share_strip, share_strip]
  rfl

theorem cross2_le (s : Option (Fin 2 ⊕ Unit)) (A : Finset (Fin 2)) : cross2 (strip s A) ≤ 1 := by
  rw [cross2_strip]
  by_cases a : s = some (Sum.inl 0)
  · subst a
    simp only [true_and, Option.some.injEq, Sum.inl.injEq, zero_ne_one, false_and, if_false,
      add_zero]
    split <;> norm_num
  · simp only [a, false_and, if_false, zero_add]
    split <;> norm_num

theorem cross2_nonneg (A : Finset (Option (Fin 2 ⊕ Unit) × Fin 2)) : 0 ≤ cross2 A := by
  have := cross2_mem
  rw [coupled_eq] at this
  exact (cone_incr this).nonneg A

theorem cross2_root : cross2 (strip none univ) = 0 := by simp [cross2_strip]

/-- Both local exponents equal one. -/
theorem cross2_local (i : Fin 2) : localRate axisContact cross2 {i} univ = 1 := by
  refine le_antisymm (sup'_le _ _ fun s _ => ?_) ?_
  · rw [rowGap_univ]
    linarith [cross2_le s univ, cross2_nonneg (strip s {i})]
  · have mem : some (Sum.inl i) ∈ suppliers axisContact {i} := by
      refine mem_suppliers.mpr ?_
      rw [contact, axisContact_inl]
    refine le_trans (le_of_eq ?_) (le_sup' (fun s => rowGap cross2 s {i} univ) mem)
    rw [rowGap_univ, cross2_strip, cross2_strip]
    fin_cases i <;> simp

/-- The table size has exponent one. -/
theorem cross2_total : globalRate cross2 ∅ univ ⊤ = 1 := by
  have t (s : Option (Fin 2 ⊕ Unit)) : rowGap cross2 s ∅ univ +
      ((⊤ : ℝ≥0∞)⁻¹).toReal * cross2 (strip s ∅) = cross2 (strip s univ) := by
    rw [rowGap_univ, cross2_strip s ∅]
    simp
  refine le_antisymm (sup'_le _ _ fun s _ => ?_) ?_
  · rw [t]
    exact cross2_le s univ
  · refine le_trans (le_of_eq ?_) (le_sup' (fun s => rowGap cross2 s ∅ univ +
      ((⊤ : ℝ≥0∞)⁻¹).toReal * cross2 (strip s ∅)) (mem_univ (some (Sum.inl 0))))
    rw [t, cross2_strip]
    simp

/-- Four on the left against three on the right: the bound fails on some
tables although the root alone always satisfies it. -/
theorem separate_suppliers :
    excess axisContact cross2 axes (fun _ => 2) total (fun _ => 3) = 4 - 3 ∧
      ¬∀ M : Model (∅ : Schema (Fin 2)), M.Table →
        M.signed axes (fun _ => 2) ≤ M.budget total fun _ => 3 := by
  have e : excess axisContact cross2 axes (fun _ => 2) total (fun _ => 3) = 4 - 3 := by
    have l (i : Fin 2) : localRate axisContact cross2 (axes i).key (axes i).val = 1 := cross2_local i
    have g (u : Unit) : globalRate cross2 (total u).key (total u).val (total u).order = 1 :=
      cross2_total
    unfold excess
    simp only [l, g, cross2_root]
    norm_num
  refine ⟨e, fun H => ?_⟩
  have := (signed_degrees_full axes (fun _ => 2) total fun _ => 3).mp H cross2 cross2_mem
  have t := sub_nonpos.mpr this
  change excess axisContact cross2 axes (fun _ => 2) total (fun _ => 3) ≤ 0 at t
  rw [e] at t
  norm_num at t

end Deviation
