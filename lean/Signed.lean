import Orders

/-! An exact signed-power upper test. This module uses separate supplier
laws on one fixed table with shared key marginals. Coupling them to a
single root and the converse by type classes are written arguments. -/
noncomputable section
open Finset Real
namespace Deviation
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
theorem log_sum (y : Ω → ℝ) :
    ∃ q : Ω → ℝ, Law q ∧ log (∑ x, exp (y x)) = entropy q id + expect q y := by
  let Z := ∑ x, exp (y x)
  let q := fun x => exp (y x) / Z
  have pos : 0 < Z := sum_pos (fun x _ => exp_pos _) univ_nonempty
  have law : Law q := by
    refine ⟨fun x => (div_pos (exp_pos _) pos).le,?_⟩
    simp only [q,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ pos.ne'
  refine ⟨q,law,?_⟩
  rw [entropy,expect,expect,← sum_add_distrib]
  calc
    _ = ∑ x, q x * log Z := by rw [← sum_mul,law.total, one_mul]
    _ = _ := by
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_add,loss,mass_id]
      change _ = q x * (-log (exp (y x)/Z) + y x)
      rw [Real.log_div (exp_pos _).ne' pos.ne',Real.log_exp]
      ring

variable {I J α β : Type} [Fintype I] [Fintype J]
def weight (f : I → Ω → α) (g : I → Ω → β) (a : I → ℝ) (x : Ω) :=
  ∑ i, a i * localLog (f i) (g i) x

omit [Nonempty Ω] in
theorem weighted (f : I → Ω → α) (g : I → Ω → β) (a : I → ℝ) (q : Ω → ℝ) :
    expect q (weight f g a) = ∑ i, a i * expect q (localLog (f i) (g i)) := by
  simp only [weight, expect,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

theorem signed_test (f : I → Ω → α) (g : I → Ω → β) (a : I → ℝ)
    (u : J → Ω → α) (v : J → Ω → β) (p w : J → ℝ)
    (test : ∀ (q : Ω → ℝ) (l : I → Ω → ℝ) (b : J → Ω → ℝ),
        Law q → (∀ i, Law (l i)) → (∀ j, Law (b j)) →
        (∀ i x, mass (l i) (f i) x = mass q (f i) x) →
        (∀ i (t : Ω → ℝ), Law t → (∀ x, mass t (f i) x = mass q (f i) x) →
          gap t (f i) (g i) ≤ gap (l i) (f i) (g i)) →
        (∀ j (t : Ω → ℝ), Law t →
          entropy t (u j) + p j * gap t (u j) (v j) ≤
            entropy (b j) (u j) + p j * gap (b j) (u j) (v j)) →
        entropy q id + (∑ i, a i * gap (l i) (f i) (g i)) ≤
          ∑ j, w j * (entropy (b j) (u j) + p j * gap (b j) (u j) (v j)))
    (hp : ∀ j, 0 ≤ p j) :
    log (∑ x, exp (weight f g a x)) ≤ ∑ j, w j * log (powerSum (u j) (v j) (p j)) := by
  obtain ⟨q,hq,h⟩ := log_sum (weight f g a)
  choose l law same att using fun i => local_attained (f i) (g i) hq
  choose b ok best using fun j => order_attained (u j) (v j) (p j)
  have loc (i : I) (t : Ω → ℝ) (ht : Law t)
      (e : ∀ x, mass t (f i) x = mass q (f i) x) :
      gap t (f i) (g i) ≤ gap (l i) (f i) (g i) := by
    rw [att i]
    exact (gap_le _ _ ht).trans_eq (same_key_mean (f i) (fun z => log (degree (f i) (g i) z)) e)
  have gl (j : J) (t : Ω → ℝ) (ht : Law t) :
      entropy t (u j) + p j * gap t (u j) (v j) ≤
        entropy (b j) (u j) + p j * gap (b j) (u j) (v j) := by
    rw [best j]
    exact order_bound _ _ (hp j) ht
  have st := test q l b hq law ok same loc gl
  simp_rw [att,best] at st
  rw [h,weighted]
  exact st
end Deviation
