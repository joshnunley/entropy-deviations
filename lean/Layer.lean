import Basics

/-! Price of a monotone displacement. The top is required in this bound,
allowing negative prices in the full-fiber exponent problem. -/
noncomputable section
open Finset

namespace Deviation
variable {I : Type} [Fintype I] [PartialOrder I] [OrderBot I] [OrderTop I]

def form (a v : I → ℝ) := ∑ i, a i * v i

def UpperChoice (U : Finset I) : Prop :=
  ⊥ ∉ U ∧ ∀ ⦃i j⦄, i ∈ U → i ≤ j → j ∈ U

def Cut (a : I → ℝ) (c : ℝ) : Prop :=
  ∀ U : Finset I, UpperChoice U → ⊤ ∈ U → -(∑ i ∈ U, a i) ≤ c

def active (v : I → ℝ) := univ.filter fun i => 0 < v i

omit [PartialOrder I] [OrderBot I] [OrderTop I] in
@[simp] theorem mem_active {v : I → ℝ} {i : I} : i ∈ active v ↔ 0 < v i := by
  simp [active]

private theorem peel {v : I → ℝ} (hv : Monotone v) (hb : v ⊥ = 0)
    (hne : (active v).Nonempty) :
    ∃ m : ℝ, 0 < m ∧ m ≤ v ⊤ ∧
      (active (fun i => max 0 (v i - m))).card < (active v).card ∧
      ∀ i, v i = max 0 (v i - m) + if 0 < v i then m else 0 := by
  obtain ⟨u,hu,h⟩ := exists_min_image (active v) v hne
  have hp := mem_active.mp hu
  refine ⟨v u,hp,hv le_top,card_lt_card ?_,?_⟩
  · constructor
    · intro i hi
      rw [mem_active, lt_max_iff] at hi
      rw [mem_active]
      rcases hi with h'|h' <;> linarith
    · intro sub
      have bad := sub hu
      simp at bad
  · intro i
    by_cases hi : 0 < v i
    · rw [if_pos hi, max_eq_right (sub_nonneg.mpr (h i (mem_active.mpr hi)))]
      ring
    · have n := hv (bot_le : ⊥ ≤ i)
      rw [hb] at n
      rw [if_neg hi, max_eq_left (by linarith)]
      linarith

theorem layer_bound {a : I → ℝ} {c : ℝ} (hcut : Cut a c) (v : I → ℝ)
    (hv : Monotone v) (hb : v ⊥ = 0) :
    -form a v ≤ c * v ⊤ := by
  classical
  by_cases hne : (active v).Nonempty
  · have hu : UpperChoice (active v) := by
      refine ⟨by simp [hb], ?_⟩
      exact fun _ _ h e => mem_active.mpr ((mem_active.mp h).trans_le (hv e))
    obtain ⟨m,hm,ht,smaller,eq⟩ := peel hv hb hne
    have cap := hcut _ hu (mem_active.mpr (hm.trans_le ht))
    let w := fun i => max 0 (v i - m)
    have hw : Monotone w := fun _ _ h => max_le_max le_rfl (sub_le_sub (hv h) le_rfl)
    have h0 : w ⊥ = 0 := by simp [w,hb,hm.le]
    have wt : w ⊤ = v ⊤ - m := max_eq_right (sub_nonneg.mpr ht)
    have step := layer_bound hcut w hw h0
    rw [wt] at step
    have split : form a v = form a w + (∑ i ∈ active v, a i) * m := by
      unfold form active
      rw [sum_filter, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have he : v i = w i + if 0 < v i then m else 0 := eq i
      by_cases hi : 0 < v i
      · rw [if_pos hi] at he ⊢
        rw [he, mul_add]
      · rw [if_neg hi] at he ⊢
        simpa only [add_zero, zero_mul] using congrArg (a i * ·) he
    rw [split]
    linarith [mul_le_mul_of_nonneg_right cap hm.le]
  · have hz : ∀ i, v i = 0 := by
      intro i
      have n := hv (bot_le : ⊥ ≤ i)
      rw [hb] at n
      exact le_antisymm (le_of_not_gt (fun h => hne ⟨i,mem_active.mpr h⟩)) n
    simp [form, hz]
termination_by (active v).card
decreasing_by exact smaller

end Deviation
