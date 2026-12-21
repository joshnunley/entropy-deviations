import Relative

/-! Finite exponential tilt and restriction to a nonempty event. -/
noncomputable section
open Finset Real
namespace Deviation

variable {Ω : Type} [Fintype Ω] {p q : Ω → ℝ}

def partition (p y : Ω → ℝ) := ∑ x, p x * exp (y x)

def tilt (p y : Ω → ℝ) (x : Ω) := p x * exp (y x) / partition p y

theorem nonempty_of_law (hp : Law p) : Nonempty Ω := by
  by_contra h
  have : IsEmpty Ω := not_nonempty_iff.mp h
  have h1 := hp.total
  simp at h1

theorem partition_pos (hp : Law p) (pp : ∀ x, 0 < p x) (y : Ω → ℝ) :
    0 < partition p y := by
  have := nonempty_of_law hp
  exact sum_pos (fun x _ => mul_pos (pp x) (exp_pos _)) univ_nonempty

theorem tilt_law (hp : Law p) (pp : ∀ x, 0 < p x) (y : Ω → ℝ) : Law (tilt p y) := by
  have hz := partition_pos hp pp y
  refine ⟨fun x => div_nonneg (mul_nonneg (hp.nonneg x) (exp_pos _).le) hz.le, ?_⟩
  unfold tilt
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hz.ne'

theorem gibbs (hp : Law p) (pp : ∀ x, 0 < p x) (y : Ω → ℝ) :
    log (partition p y) = expect (tilt p y) y - divergence (tilt p y) p id := by
  have hz := partition_pos hp pp y
  have h := (tilt_law hp pp y).total
  rw [divergence, ← expect_sub]
  calc
    _ = ∑ x, tilt p y x * log (partition p y) := by rw [← sum_mul, h, one_mul]
    _ = _ := by
      refine sum_congr rfl fun x _ => ?_
      congr 1
      simp only [loss, mass_id, tilt]
      rw [Real.log_div (mul_pos (pp x) (exp_pos _)).ne' hz.ne',
        Real.log_mul (pp x).ne' (exp_pos _).ne', Real.log_exp]
      ring

def restrictLaw (p : Ω → ℝ) (E : Finset Ω) (x : Ω) : ℝ := by
  classical
  exact if x ∈ E then p x / (∑ i ∈ E, p i) else 0

theorem event_law (hp : Law p) (E : Finset Ω) (he : 0 < ∑ i ∈ E, p i) :
    Law (restrictLaw p E) := by
  classical
  constructor
  · intro x
    simp only [restrictLaw]
    split
    · exact div_nonneg (hp.nonneg x) he.le
    · exact le_rfl
  · unfold restrictLaw
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ he.ne'

theorem event_cost (hp : Law p) (pp : ∀ x, 0 < p x)
    (E : Finset Ω) (he : 0 < ∑ i ∈ E, p i) :
    divergence (restrictLaw p E) p id = -log (∑ i ∈ E, p i) := by
  classical
  have h := (event_law hp E he).total
  calc
    _ = ∑ x, restrictLaw p E x * (-log (∑ i ∈ E, p i)) := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ E
      · simp only [loss,mass_id,restrictLaw,hx,if_true]
        rw [Real.log_div (pp x).ne' he.ne']
        ring
      · simp [restrictLaw,hx]
    _ = _ := by rw [← sum_mul, h, one_mul]

theorem scale_mean (q f : Ω → ℝ) (c : ℝ) :
    expect q (fun x => c * f x) = c * expect q f := by
  rw [expect, expect, mul_sum]
  exact sum_congr rfl fun x _ => by ring

end Deviation
