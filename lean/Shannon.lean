import Moment

/-! Submodularity of the entropy profile, by the logarithm bound. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation

section laws
variable {Ω α β γ : Type} [Fintype Ω] {p : Ω → ℝ} {f : Ω → α} {g : Ω → β} {h : Ω → γ}

private theorem inner_sum (pp : ∀ x, 0 < p x) (hf : Refines f h) (hg : Refines g h) (y z : Ω) :
    (∑ x, if f y = f x ∧ g z = g x then
        p x / (mass p (fun x => (f x, g x)) x * mass p h x) else 0) ≤
      if h z = h y then (mass p h y)⁻¹ else 0 := by
  by_cases e : ∃ x, f y = f x ∧ g z = g x
  · obtain ⟨w, a, b⟩ := e
    have c : h y = h w := hf a
    rw [if_pos ((hg b).trans c.symm)]
    have J := mass_pos pp (fun x => (f x, g x)) w
    have t : ∀ x, (if f y = f x ∧ g z = g x then
        p x / (mass p (fun x => (f x, g x)) x * mass p h x) else 0) =
        (if (f x, g x) = (f w, g w) then p x else 0) *
          (mass p (fun x => (f x, g x)) w * mass p h w)⁻¹ := by
      intro x
      by_cases d : (f x, g x) = (f w, g w)
      · have d1 := congrArg Prod.fst d
        have d2 := congrArg Prod.snd d
        dsimp only at d1 d2
        rw [if_pos d, if_pos ⟨a.trans d1.symm, b.trans d2.symm⟩, const_mass p (f := h) (hf d1),
          const_mass p (f := fun x => (f x, g x)) d, div_eq_mul_inv]
      · rw [if_neg d, zero_mul, if_neg]
        rintro ⟨d1, d2⟩
        exact d (Prod.ext (d1.symm.trans a) (d2.symm.trans b))
    have m : (∑ x, if (f x, g x) = (f w, g w) then p x else 0) =
        mass p (fun x => (f x, g x)) w := by
      unfold mass
      exact sum_congr rfl fun x _ => by congr
    rw [sum_congr rfl fun x _ => t x, ← sum_mul, const_mass p c, m]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ J.ne', one_mul]
  · rw [sum_eq_zero fun x _ => if_neg fun d => e ⟨x, d⟩]
    split
    · exact (inv_pos.mpr (mass_pos pp h y)).le
    · exact le_rfl

private theorem budget (hp : Law p) (pp : ∀ x, 0 < p x) (hf : Refines f h) (hg : Refines g h) :
    ∑ x, p x * (mass p f x * mass p g x / (mass p (fun x => (f x, g x)) x * mass p h x)) ≤ 1 := by
  have t : ∀ x, p x * (mass p f x * mass p g x /
      (mass p (fun x => (f x, g x)) x * mass p h x)) =
      ∑ y, ∑ z, p y * p z * (if f y = f x ∧ g z = g x then
        p x / (mass p (fun x => (f x, g x)) x * mass p h x) else 0) := by
    intro x
    have : mass p f x * mass p g x =
        ∑ y, ∑ z, (if f y = f x then p y else 0) * (if g z = g x then p z else 0) :=
      sum_mul_sum _ _ _ _
    rw [mul_div_left_comm, this, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun z _ => ?_
    by_cases a : f y = f x <;> by_cases b : g z = g x <;> simp [a, b]
  rw [sum_congr rfl fun x _ => t x, sum_comm]
  calc _ = ∑ y, ∑ z, p y * p z * ∑ x, (if f y = f x ∧ g z = g x then
        p x / (mass p (fun x => (f x, g x)) x * mass p h x) else 0) := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
    _ ≤ ∑ y, ∑ z, p y * p z * (if h z = h y then (mass p h y)⁻¹ else 0) :=
        sum_le_sum fun y _ => sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (inner_sum pp hf hg y z) (mul_pos (pp y) (pp z)).le
    _ = ∑ y, p y := by
        refine sum_congr rfl fun y _ => ?_
        have : ∀ z, p y * p z * (if h z = h y then (mass p h y)⁻¹ else 0) =
            (if h z = h y then p z else 0) * (p y * (mass p h y)⁻¹) := by
          intro z
          split <;> ring
        rw [sum_congr rfl fun z _ => this z, ← sum_mul]
        change mass p h y * _ = _
        rw [mul_left_comm, mul_inv_cancel₀ (mass_pos pp h y).ne', mul_one]
    _ = 1 := hp.total

/-- Conditional mutual information is nonnegative. -/
theorem submodular (hp : Law p) (pp : ∀ x, 0 < p x) (hf : Refines f h) (hg : Refines g h) :
    entropy p (fun x => (f x, g x)) + entropy p h ≤ entropy p f + entropy p g := by
  have key : ∑ x, p x * (loss p (fun x => (f x, g x)) x + loss p h x - loss p f x - loss p g x) ≤
      ∑ x, p x * (mass p f x * mass p g x / (mass p (fun x => (f x, g x)) x * mass p h x) - 1) := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (pp x).le
    have a := mass_pos pp f x
    have b := mass_pos pp g x
    have c := mass_pos pp h x
    have d := mass_pos pp (fun x => (f x, g x)) x
    have e := Real.log_le_sub_one_of_pos (div_pos (mul_pos a b) (mul_pos d c))
    rw [Real.log_div (mul_pos a b).ne' (mul_pos d c).ne', Real.log_mul a.ne' b.ne',
      Real.log_mul d.ne' c.ne'] at e
    unfold loss
    linarith
  have l : ∑ x, p x * (loss p (fun x => (f x, g x)) x + loss p h x - loss p f x - loss p g x) =
      entropy p (fun x => (f x, g x)) + entropy p h - entropy p f - entropy p g := by
    simp only [entropy, expect, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [l] at key
  simp only [mul_sub, mul_one, sum_sub_distrib, hp.total] at key
  linarith [budget hp pp hf hg]

end laws

variable {V : Type} [Fintype V] {S : Schema V}

theorem Model.H_submodular (M : Model S) (A B : Finset V) :
    M.H (A ∪ B) + M.H (A ∩ B) ≤ M.H A + M.H B := by
  have e : M.H (A ∪ B) = entropy M.p fun x => (M.key A x, M.key B x) := by
    refine entropy_partition (fun x y => ?_) M.p
    rw [Prod.mk.injEq, M.key_eq, M.key_eq, M.key_eq]
    exact ⟨fun h => ⟨h.mono subset_union_left, h.mono subset_union_right⟩,
      fun h v hv => (mem_union.mp hv).elim (h.1 v) (h.2 v)⟩
  rw [e]
  exact submodular M.law M.pos (M.key_refines inter_subset_left) (M.key_refines inter_subset_right)

/-- Members of the cone of entropy profiles are submodular. -/
theorem cone_submodular {h : Finset V → ℝ} (hh : h ∈ cone S) (A B : Finset V) :
    h (A ∪ B) + h (A ∩ B) ≤ h A + h B := by
  refine closure_minimal (t := {h : Finset V → ℝ | h (A ∪ B) + h (A ∩ B) ≤ h A + h B}) ?_
    (isClosed_le ((continuous_apply _).add (continuous_apply _))
      ((continuous_apply _).add (continuous_apply _))) hh
  rintro _ ⟨M, c, hc, rfl⟩
  have := mul_le_mul_of_nonneg_left (M.H_submodular A B) hc.le
  simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
  linarith

/-- The same with a common part: `I(A;B|C) ≥ 0`. -/
theorem cone_conditional {h : Finset V → ℝ} (hh : h ∈ cone S) (A B C : Finset V) :
    h (A ∪ B ∪ C) + h C ≤ h (A ∪ C) + h (B ∪ C) := by
  have a := cone_submodular hh (A ∪ C) (B ∪ C)
  have b := (cone_incr hh).mono (show C ⊆ (A ∪ C) ∩ (B ∪ C) from
    subset_inter subset_union_right subset_union_right)
  have c : A ∪ C ∪ (B ∪ C) = A ∪ B ∪ C := by
    ext v
    simp only [mem_union]
    tauto
  rw [c] at a
  linarith

end Deviation
