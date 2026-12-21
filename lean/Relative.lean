import Fibers

/-! A direct fiberwise proof of data processing for discrete logarithms,
including zeros in the second law. -/
noncomputable section
open Finset Real
namespace Deviation

variable {Ω α β : Type} [Fintype Ω] {p q : Ω → ℝ} {f : Ω → α} {g : Ω → β}

theorem expect_sub (q a b : Ω → ℝ) :
    expect q (fun x => a x - b x) = expect q a - expect q b := by
  simp [expect, mul_sub, sum_sub_distrib]

theorem cross_entropy (p q : Ω → ℝ) (f : Ω → α) :
    expect q (loss p f) = entropy q f + divergence q p f := by
  unfold divergence entropy
  rw [expect_sub]
  ring

theorem flat_entropy (hp : Law p) (f : Ω → α) (hf : ∀ x y, f x = f y) (q : Ω → ℝ) :
    expect q (loss p f) = 0 := by
  classical
  have h : ∀ x, mass p f x = 1 := by
    intro x
    apply Eq.trans _ hp.total
    exact sum_congr rfl fun y _ => if_pos (hf y x)
  simp [loss,h,expect]

theorem flat_divergence (hp : Law p) (hq : Law q) (hf : ∀ x y, f x = f y) :
    divergence q p f = 0 := by
  rw [divergence, expect_sub, flat_entropy hp f hf, flat_entropy hq f hf, sub_zero]

private theorem log_step {u a b c d : ℝ} (hu : 0 ≤ u)
    (hc : u ≤ c) (ha : u ≤ a) (hb : 0 < b) (hd : 0 < d) :
    u*((-log b - -log a) - (-log d - -log c)) ≤ u/c*(d*(a/b))-u := by
  rcases hu.eq_or_lt with h|h
  · simp [← h]
  have a' := h.trans_le ha
  have c' := h.trans_le hc
  have h' := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < d*(a/b)/c by positivity)) hu
  rw [Real.log_div (by positivity) c'.ne', Real.log_mul hd.ne' (by positivity),
    Real.log_div a'.ne' hb.ne'] at h'
  simp only [div_eq_mul_inv] at h' ⊢
  linarith

theorem data_processing (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 ≤ q x)
    (h : Refines g f) : divergence q p f ≤ divergence q p g := by
  let b := fun x => mass q f x / mass p f x
  have hb : ∀ x, 0 ≤ b x := fun x => div_nonneg
    ((hq x).trans (mass_ge hq f x)) (mass_pos hp f x).le
  have same : ∀ x y, g x = g y → b x = b y := by
    intro x y e
    unfold b
    rw [const_mass q (h e), const_mass p (h e)]
  have rv := reverse_mass (q:=q) (fun x => (hp x).le) g b hb same
  have cost : ∑ x, p x*b x = ∑ x, q x := mean_ratio hp q f
  apply sub_nonpos.mp
  rw [divergence, divergence, ← expect_sub]
  calc
    _ ≤ ∑ x, (q x / mass q g x * (mass p g x * b x) - q x) := by
      refine sum_le_sum fun x _ => ?_
      exact log_step (hq x) (mass_ge hq g x) (mass_ge hq f x)
        (mass_pos hp f x) (mass_pos hp g x)
    _ ≤ 0 := by rw [sum_sub_distrib]; exact sub_nonpos.mpr (rv.trans_eq cost)

theorem divergence_nonneg (hp : Law p) (pp : ∀ x, 0 < p x) (hq : Law q)
    (f : Ω → α) : 0 ≤ divergence q p f := by
  have h : Refines f (fun _ => ()) := fun _ _ _ => rfl
  rw [← flat_divergence hp hq (f := fun _ => ()) (fun _ _ => rfl)]
  exact data_processing pp hq.nonneg h

theorem entropy_nonneg (hq : Law q) (f : Ω → α) : 0 ≤ entropy q f := by
  classical
  refine sum_nonneg fun x _ => mul_nonneg (hq.nonneg x) (neg_nonneg.mpr ?_)
  refine Real.log_nonpos ((hq.nonneg x).trans (mass_ge hq.nonneg f x)) ?_
  exact (sum_le_sum (s := univ) (f := fun y => if f y = f x then q y else 0)
    (g := q) fun y _ => by split <;> simp [hq.nonneg]).trans_eq hq.total

end Deviation
