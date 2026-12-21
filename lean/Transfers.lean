import Layer

/-! Transfer certificates. Each nonnegative transfer is along an order
relation. The positive residuals certify an upper bound for all choices. -/
noncomputable section
open scoped Classical
open Finset
namespace Deviation
variable {I : Type} [Fintype I] [PartialOrder I] [OrderBot I]
def remainder (w : I → ℝ) (f : I → I → ℝ) (i : I) :=
  w i - (∑ j, f i j) + (∑ j, f j i)

theorem certificate {w : I → ℝ} {f : I → I → ℝ}
    (forward : ∀ i j, 0 ≤ f i j ∧ (0 < f i j → i ≤ j))
    {U : Finset I} (hu : UpperChoice U) :
    (∑ i ∈ U, w i) ≤ ∑ i, max 0 (remainder w f i) := by
  have trans : (∑ i ∈ U, ∑ j, f i j) ≤ ∑ i ∈ U, ∑ j, f j i := by
    calc
      _ = ∑ i ∈ U, ∑ j ∈ U, f i j := by
        refine sum_congr rfl fun i hi => (sum_subset (subset_univ U) ?_).symm
        intro j _ hj
        exact le_antisymm (le_of_not_gt fun h => hj (hu.2 hi ((forward i j).2 h)))
          (forward i j).1
      _ ≤ _ := by
        rw [sum_comm]
        exact sum_le_sum fun _ _ =>
          sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => (forward _ _).1)
  calc
    _ ≤ ∑ i ∈ U, remainder w f i := by
      simp only [remainder,sum_add_distrib,sum_sub_distrib]
      linarith
    _ ≤ ∑ i ∈ U, max 0 (remainder w f i) := sum_le_sum fun _ _ => le_max_right _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => le_max_left _ _)

theorem certify_cut [OrderTop I] {a : I → ℝ} {f : I → I → ℝ} {c : ℝ}
    (forward : ∀ i j, 0 ≤ f i j ∧ (0 < f i j → i ≤ j))
    (residual : (∑ i, max 0 (remainder (fun j => -a j) f i)) ≤ c) :
    Cut a c := by
  intro U hu _
  simpa using (certificate forward hu).trans residual

/- The checker always drops the bottom. In forced mode it also drops the
top and adds its original weight once, outside the positive-part sum. -/
def ordinaryWeight (a : I → ℝ) (i : I) : ℝ := if i = ⊥ then 0 else -a i

omit [Fintype I] in
theorem ordinary_sum (a : I → ℝ) {U : Finset I} (hu : UpperChoice U) :
    (∑ i ∈ U, ordinaryWeight a i) = -(∑ i ∈ U, a i) := by
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  exact if_neg (show i ≠ ⊥ from fun e => hu.1 (e ▸ hi))

variable [OrderTop I] {a : I → ℝ} {f : I → I → ℝ} {u : ℝ}

theorem certify_ordinary
    (forward : ∀ i j, 0 ≤ f i j ∧ (0 < f i j → i ≤ j))
    (residual : (∑ i, max 0 (remainder (ordinaryWeight a) f i)) ≤ u) :
    0 ≤ u ∧ Cut a u := by
  refine ⟨(sum_nonneg fun _ _ => le_max_left _ _).trans residual,?_⟩
  intro U hu _
  rw [← ordinary_sum a hu]
  exact (certificate forward hu).trans residual

def reducedWeight (a : I → ℝ) (i : I) : ℝ :=
  if i = ⊤ then 0 else ordinaryWeight a i

omit [Fintype I] in
theorem forced_sum (a : I → ℝ) {U : Finset I} (hu : UpperChoice U) (ht : ⊤ ∈ U) :
    -a ⊤ + (∑ i ∈ U, reducedWeight a i) = -(∑ i ∈ U, a i) := by
  have fixed : (∑ i ∈ U, if i = ⊤ then -a ⊤ else 0) = -a ⊤ := by
    rw [sum_ite_eq',if_pos ht]
  rw [← fixed,← sum_add_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hb : i ≠ ⊥ := fun e => hu.1 (e ▸ hi)
  by_cases h : i = ⊤
  · simp [reducedWeight,h]
  · simp [reducedWeight,ordinaryWeight,h,hb]

theorem certify_forced
    (forward : ∀ i j, 0 ≤ f i j ∧ (0 < f i j → i ≤ j))
    (residual : -a ⊤ + (∑ i, max 0 (remainder (reducedWeight a) f i)) ≤ u) :
    Cut a u := by
  intro U hu ht
  rw [← forced_sum a hu ht]
  exact (add_le_add le_rfl (certificate forward hu)).trans residual

/-- The example with sole term 7 H(V). The negative price is a cut
component, before combining it with the normalized entropy bound. -/
def sevenTop (I : Type) [PartialOrder I] [OrderTop I] (i : I) : ℝ :=
  if i = ⊤ then 7 else 0

theorem seven_forced (I : Type) [Fintype I] [PartialOrder I] [OrderBot I] [OrderTop I] :
    Cut (sevenTop I) (-7) := by
  have all_zero : ∀ i, reducedWeight (sevenTop I) i = 0 := by
    intro i
    by_cases h : i = ⊤ <;> simp [reducedWeight,ordinaryWeight,sevenTop,h]
  apply certify_forced (f := fun _ _ => 0) (by simp)
  simp [remainder, all_zero,sevenTop]

theorem seven_exact (ne : (⊥ : I) ≠ ⊤) :
    Cut (sevenTop I) u ↔ -7 ≤ u := by
  have ok : UpperChoice ({⊤} : Finset I) := by
    refine ⟨by simp [ne],?_⟩
    intro i j hi hij
    have e : i = ⊤ := mem_singleton.mp hi
    exact mem_singleton.mpr (top_unique (e ▸ hij))
  constructor
  · intro h
    simpa [sevenTop] using h {⊤} ok (mem_singleton_self _)
  · exact fun h U hu ht => (seven_forced I U hu ht).trans h

end Deviation
