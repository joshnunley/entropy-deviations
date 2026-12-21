import Uniform
import Deviation

/-! Lower tails and divergence of moments on explicit uniform finite supports.
The scale bound used here avoids any limit inside the cut computation. -/
noncomputable section
open Finset Real
namespace Deviation.Rows

variable {I : Type} [Fintype I] [PartialOrder I] [OrderBot I] [OrderTop I]
    {a : I → ℝ} {c t : ℝ} {U : Finset I}

theorem size_bounds (I : Type) [Fintype I] [Nonempty I] (T : ℝ) (hT : 0 ≤ T) :
    ∃ n : ℕ, 0 < n ∧ T ≤ log (Fintype.card (Rows I n)) ∧
      log (Fintype.card (Rows I n)) ≤ T + log (2*(Fintype.card I:ℝ)+1) := by
  let n := ⌈exp T⌉₊
  have h₁ : exp T ≤ (n:ℝ) := Nat.le_ceil _
  have h₂ : (n:ℝ) < exp T + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hn := (exp_pos T).trans_le h₁
  have hi : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht := Real.one_le_exp_iff.mpr hT
  have hz : 0 < (Fintype.card (Rows I n) : ℝ) := by positivity
  refine ⟨n,Nat.cast_pos.mp hn,?_,?_⟩
  · rw [Real.le_log_iff_exp_le hz]
    simp only [Rows,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right hi hn.le]
  · rw [Real.log_le_iff_le_exp hz,Real.exp_add,Real.exp_log (by positivity)]
    simp only [Rows,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    have big : (n:ℝ) ≤ 2*exp T := by linarith
    linarith [mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (Fintype.card I))]

theorem tail_witness (hu : UpperChoice U) (eq : -(∑ i ∈ U, a i) = c) (hc : 0 < c)
    (ht : 0 ≤ t) : ∃ n : ℕ, 0 < n ∧
      observed a (tag U) (uniform (Rows I n)) 0 none ≤ -t ∧
      -log (uniform (Rows I n) none) ≤
        (t + penalty a)/c + log (2*(Fintype.card I:ℝ)+1) := by
  have hpen : 0 ≤ penalty a := sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (Real.log_nonneg (by simp))
  obtain ⟨n,hn,lo,hi⟩ := size_bounds I ((t + penalty a)/c) (by positivity)
  refine ⟨n,hn,?_,by simpa [uniform] using hi⟩
  apply (rare_bound hu a hn).trans
  rw [neg_eq_iff_eq_neg.mp eq]
  linarith [(div_le_iff₀ hc).mp lo]

theorem moment_witness (hu : UpperChoice U) (eq : -(∑ i ∈ U, a i) = c)
    (ht : 0 < t) (rate : 1 < t*c) (L : ℝ) :
    ∃ n : ℕ, 0 < n ∧ exp L <
      ∑ x : Rows I n, uniform (Rows I n) x * exp (-t * observed a (tag U)
        (uniform (Rows I n)) 0 x) := by
  have pos : 0 < t*c-1 := by linarith
  obtain ⟨n,hn,lo,_⟩ := size_bounds I (max 0 ((L+t*penalty a+1)/(t*c-1))) (le_max_left _ _)
  have big := (div_le_iff₀ pos).mp ((le_max_right _ _).trans lo)
  refine ⟨n,hn,lt_of_lt_of_le ?_ (single_le_sum
    (f := fun x : Rows I n => uniform (Rows I n) x * exp (-t * observed a (tag U)
      (uniform (Rows I n)) 0 x))
    (fun x _ => mul_nonneg (uniform_pos x).le (exp_pos _).le) (mem_univ none))⟩
  rw [← Real.log_lt_log_iff (exp_pos _) (mul_pos (uniform_pos _) (exp_pos _)),
    Real.log_exp, Real.log_mul (uniform_pos _).ne' (exp_pos _).ne', Real.log_exp,
    uniform, Real.log_inv]
  have h := rare_bound hu a hn
  rw [neg_eq_iff_eq_neg.mp eq] at h
  linarith [mul_le_mul_of_nonneg_left h ht.le]

end Deviation.Rows
