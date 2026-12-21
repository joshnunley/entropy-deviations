import Change
import Gibbs

/-! Exponential moments and tails for genuine finite probability masses. -/
noncomputable section
open Finset Real
namespace Deviation
variable {I Ω α : Type} [Fintype I] [Fintype Ω]
    [PartialOrder I] [OrderBot I] [OrderTop I]
    {a : I → ℝ} {key : I → Ω → α} {p : Ω → ℝ} {b c t : ℝ}

/-- Validity is a premise on every reweighting of this support. -/
def ValidOn (a : I → ℝ) (key : I → Ω → α) (b : ℝ) :=
  ∀ q : Ω → ℝ, Law q → 0 ≤ b + form a (fun i => entropy q (key i))

theorem moment (scheme : Scheme key) (hp : Law p) (pp : ∀ x, 0 < p x)
    (cut : Cut a c) (valid : ValidOn a key b) (ht : 0 ≤ t) (rate : t*c ≤ 1) :
    (∑ x, p x * exp (-t * observed a key p b x)) ≤ 1 := by
  let y := fun x => -t * observed a key p b x
  let q := tilt p y
  have hq : Law q := tilt_law hp pp y
  have h := changed_bound scheme hp pp cut hq (valid q hq)
  have hz := partition_pos hp pp y
  have hd := divergence_nonneg hp pp hq id
  have hy : expect q y = -t * expect q (observed a key p b) := scale_mean _ _ _
  have step : log (partition p y) ≤ 0 := by
    rw [gibbs hp pp y]
    change expect q y - divergence q p id ≤ 0
    rw [hy]
    linarith [mul_le_mul_of_nonneg_left h ht, mul_le_mul_of_nonneg_right rate hd]
  exact (Real.log_le_log_iff hz zero_lt_one).mp (by rwa [Real.log_one])

theorem tail (scheme : Scheme key) (hp : Law p) (pp : ∀ x, 0 < p x)
    (cut : Cut a c) (valid : ValidOn a key b) (hc : 0 < c)
    (E : Finset Ω) (hE : ∀ x ∈ E, observed a key p b x ≤ -t) :
    (∑ x ∈ E, p x) ≤ exp (-t / c) := by
  have h := moment scheme hp pp cut valid (inv_nonneg.mpr hc.le) (inv_mul_cancel₀ hc.ne').le
  have prod : (∑ x ∈ E, p x) * exp (t/c) ≤ 1 := by
    rw [sum_mul]
    refine le_trans (sum_le_sum ?_) (le_trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ E) ?_) h)
    · intro x hx
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hp.nonneg x)
      rw [div_eq_inv_mul, neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [hE x hx]) (inv_nonneg.mpr hc.le)
    · exact fun x _ _ => mul_nonneg (hp.nonneg x) (exp_pos _).le
  rw [neg_div, exp_neg, ← one_div]
  exact (le_div_iff₀ (exp_pos _)).mpr prod

omit [Fintype I] in
/-- On an event, all projected surprisals average to a genuine conditional
entropy profile plus a monotone profile with exact top. -/
theorem event_profile (scheme : Scheme key) (hp : Law p) (pp : ∀ x, 0 < p x)
    (E : Finset Ω) (he : 0 < ∑ x ∈ E, p x) :
    ∃ d : I → ℝ, Monotone d ∧ d ⊥ = 0 ∧ d ⊤ = -log (∑ x ∈ E, p x) ∧
      ∀ i, expect (restrictLaw p E) (loss p (key i)) =
        entropy (restrictLaw p E) (key i) + d i := by
  have hq := event_law hp E he
  refine ⟨fun i => divergence (restrictLaw p E) p (key i),
    fun _ _ hij => data_processing pp hq.nonneg (scheme.nested hij),
    flat_divergence hp hq scheme.bottom,?_,fun i => cross_entropy _ _ _⟩
  dsimp only
  rw [divergence_full scheme.top, event_cost hp pp E he]

/-- A universal moment forces nonnegative mean, already on this law. -/
theorem moment_forces_mean (hp : Law p) (y : Ω → ℝ) (ht : 0 < t)
    (h : (∑ x, p x * exp (-t*y x)) ≤ 1) : 0 ≤ expect p y := by
  have ell : ∑ x, p x*(-t*y x + 1) ≤ 1 :=
    le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (add_one_le_exp _)
      (hp.nonneg x)) h
  simp only [mul_add, mul_one, sum_add_distrib, hp.total] at ell
  have s : -t*expect p y + 1 ≤ 1 := by rw [← scale_mean]; exact ell
  exact nonneg_of_mul_nonneg_right (show 0 ≤ t * expect p y by linarith) ht

end Deviation
