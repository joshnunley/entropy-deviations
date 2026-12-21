import DegreeEntropy

/-! Positive real orders, including those below one. The endpoint p=0
gives the number of observed keys. All logarithms are natural. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation
variable {Ω α β : Type} [Fintype Ω]

def powerSum (f : Ω → α) (g : Ω → β) (p : ℝ) :=
  ∑ a ∈ keys f, exp (p * log (degree f g a))

def keyWeights (f : Ω → α) (g : Ω → β) (p : ℝ) (a : α) :=
  exp (p * log (degree f g a)) / powerSum f g p

variable [Nonempty Ω]
theorem power_pos (f : Ω → α) (g : Ω → β) (p : ℝ) : 0 < powerSum f g p := by
  obtain ⟨x⟩ := ‹Nonempty Ω›
  exact sum_pos (fun _ _ => exp_pos _) ⟨f x,key_mem _ _⟩

theorem weight_pos (f : Ω → α) (g : Ω → β) (p : ℝ) (a : α) :
    0 < keyWeights f g p a := div_pos (exp_pos _) (power_pos f g p)

theorem power_law (f : Ω → α) (g : Ω → β) (p : ℝ) :
    Law (supply f g (keyWeights f g p)) := by
  apply supply_law _ _ (fun a _ => (weight_pos f g p a).le)
  simp only [keyWeights,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ (power_pos f g p).ne'

theorem power_identity (f : Ω → α) (g : Ω → β) (p : ℝ) {q : Ω → ℝ} (hq : Law q) :
    log (powerSum f g p) = entropy q f + p * expect q (localLog f g) +
      divergence q (supply f g (keyWeights f g p)) f := by
  have h := cross_entropy (supply f g (keyWeights f g p)) q f
  have e : expect q (loss (supply f g (keyWeights f g p)) f) =
      log (powerSum f g p) - p*expect q (localLog f g) := by
    have eq : log (powerSum f g p) = expect q (fun _ => log (powerSum f g p)) := by
      rw [expect,← sum_mul,hq.total,one_mul]
    rw [eq,← scale_mean,← expect_sub]
    refine congrArg (expect q) (funext fun x => ?_)
    rw [loss,supply_key,keyWeights,Real.log_div (exp_pos _).ne' (power_pos f g p).ne',
      Real.log_exp,localLog]
    ring
  linarith

theorem order_bound (f : Ω → α) (g : Ω → β) {p : ℝ} (hp : 0 ≤ p)
    {q : Ω → ℝ} (hq : Law q) :
    entropy q f + p*gap q f g ≤ log (powerSum f g p) := by
  rw [power_identity f g p hq]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (gap_le f g hq) hp))
    (le_add_of_nonneg_right (divergence_nonneg (power_law f g p)
      (supply_pos _ _ (fun a _ => weight_pos f g p a)) hq f))

theorem order_attained (f : Ω → α) (g : Ω → β) (p : ℝ) :
    ∃ q : Ω → ℝ, Law q ∧ entropy q f + p*gap q f g = log (powerSum f g p) := by
  let q := supply f g (keyWeights f g p)
  have hq : Law q := power_law f g p
  refine ⟨q,hq,?_⟩
  have eq : gap q f g = expect q (localLog f g) :=
    supply_gap _ _ (fun a _ => (weight_pos f g p a).le)
  have d : divergence q q f = 0 := by simp [divergence,expect]
  rw [eq,power_identity f g p hq]
  exact (congrArg (fun z => entropy q f + p * expect q (localLog f g) + z) d).trans
    (add_zero _) |>.symm

end Deviation
