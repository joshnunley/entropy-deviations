import Rare

/-! Uniform laws on the distinguished-row construction, with an explicit
bound for every projected loss. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Deviation

variable {Ω α : Type} [Fintype Ω]

def uniform (Ω : Type) [Fintype Ω] (_x : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

variable [Nonempty Ω]

theorem uniform_pos (x : Ω) : 0 < uniform Ω x := by
  have h := Fintype.card_pos (α := Ω)
  unfold uniform
  positivity

theorem uniform_law (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law (uniform Ω) := by
  refine ⟨fun x => (uniform_pos x).le,?_⟩
  unfold uniform
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

omit [Nonempty Ω] in
theorem uniform_mass [DecidableEq α] (f : Ω → α) (x : Ω) :
    mass (uniform Ω) f x =
      ((univ.filter fun y => f y = f x).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold mass uniform
  rw [div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : f y = f x <;> simp [h]

omit [Nonempty Ω] in
theorem mass_le_one {p : Ω → ℝ} (h : Law p) (f : Ω → α) (x : Ω) :
    mass p f x ≤ 1 := by
  unfold mass
  exact (sum_le_sum (s := univ) (f := fun y => if f y = f x then p y else 0)
    (g := p) fun y _ => by split <;> simp [h.nonneg]).trans_eq h.total

namespace Rows
variable {I : Type} [Fintype I] [PartialOrder I] [OrderBot I] [OrderTop I]
    {U : Finset I} {i : I} {n : ℕ}

theorem rare_loss (h : UpperChoice U) (hi : i ∈ U) (n : ℕ) :
    loss (uniform (Rows I n)) (tag U i) none = log (Fintype.card (Rows I n)) := by
  have eq : tag (n := n) U i = id := funext (charge h hi)
  simp [loss,eq,mass_id,uniform]

theorem common_loss (hi : i ∉ U) (hn : 0 < n) :
    let y := loss (uniform (Rows I n)) (tag U i) none
    0 ≤ y ∧ y ≤ log ((Fintype.card I : ℝ)+1) := by
  let p := uniform (Rows I n)
  have h1 : 0 < mass p (tag U i) none := mass_pos uniform_pos _ _
  have h2 := mass_le_one (uniform_law (Rows I n)) (tag U i) none
  refine ⟨neg_nonneg.mpr (Real.log_nonpos h1.le h2),?_⟩
  change -log (mass p (tag U i) none) ≤ _
  rw [← Real.log_inv]
  apply Real.log_le_log (inv_pos.mpr h1)
  have num := multiplicity hi n
  let k := (univ.filter fun x : Rows I n => tag U i x = none).card
  have hk : (n:ℝ) ≤ k := by exact_mod_cast num
  have hp : 0 < (k:ℝ) := (Nat.cast_pos.mpr hn).trans_le hk
  unfold p
  rw [uniform_mass, tag_zero, inv_div]
  change (Fintype.card (Rows I n) : ℝ) / (k:ℝ) ≤ _
  refine (div_le_iff₀ hp).mpr ?_
  simp only [Rows, Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,
    Nat.cast_mul,Nat.cast_one]
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

def penalty (a : I → ℝ) := ∑ i, |a i| * log ((Fintype.card I : ℝ)+1)

theorem rare_bound (hu : UpperChoice U) (a : I → ℝ) (hn : 0 < n) :
    observed a (tag U) (uniform (Rows I n)) 0 none ≤
      (∑ i ∈ U, a i) * log (Fintype.card (Rows I n)) + penalty a := by
  let L := log (Fintype.card (Rows I n))
  have eq : (∑ i ∈ U, a i)*L = ∑ i : I, if i ∈ U then a i*L else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_mul]
  change 0 + form a _ ≤ (∑ i ∈ U, a i)*L + penalty a
  rw [zero_add,eq,penalty,form,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    rw [rare_loss hu hi]
    exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _)
      (Real.log_nonneg (by simp)))
  · rename_i hi
    obtain ⟨hpos,hbound⟩ := common_loss hi hn
    rw [zero_add]
    exact mul_le_mul (le_abs_self _) hbound hpos (abs_nonneg _)

end Rows
end Deviation
