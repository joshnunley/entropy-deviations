import Relative
import Layer

/-! Weighted entropy transfer for a fixed support and a family of projections. -/
noncomputable section
open Finset Real
namespace Deviation

variable {I Ω α : Type} [Fintype I] [Fintype Ω]

def observed (a : I → ℝ) (key : I → Ω → α) (p : Ω → ℝ) (b : ℝ) (x : Ω) :=
  b + form a (fun i => loss p (key i) x)

theorem transfer (a : I → ℝ) (key : I → Ω → α) (p : Ω → ℝ) (b : ℝ)
    {q : Ω → ℝ} (hq : Law q) :
    expect q (observed a key p b) =
      b + form a (fun i => entropy q (key i)) + form a (fun i => divergence q p (key i)) := by
  unfold observed expect form
  simp only [mul_add, mul_sum, sum_add_distrib]
  rw [← sum_mul,hq.total,one_mul,sum_comm]
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← cross_entropy, expect, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem divergence_full {f : Ω → α} (h : Function.Injective f) (p q : Ω → ℝ) :
    divergence q p f = divergence q p id := by
  have same (w : Ω → ℝ) (x : Ω) : mass w f x = mass w id x := by
    classical
    simp [mass, h.eq_iff]
  simp only [divergence, loss, same]

variable [PartialOrder I] [OrderBot I] [OrderTop I]

structure Scheme (key : I → Ω → α) : Prop where
  bottom : ∀ x y, key ⊥ x = key ⊥ y
  top : Function.Injective (key ⊤)
  nested : ∀ ⦃i j⦄, i ≤ j → Refines (key j) (key i)

variable {a : I → ℝ} {key : I → Ω → α} {p q : Ω → ℝ} {b c : ℝ}

theorem changed_bound (scheme : Scheme key) (hp : Law p) (pp : ∀ x, 0 < p x)
    (cut : Cut a c) (hq : Law q) (valid : 0 ≤ b + form a (fun i => entropy q (key i))) :
    -expect q (observed a key p b) ≤ c * divergence q p id := by
  let d := fun i => divergence q p (key i)
  have hd : Monotone d := fun _ _ h => data_processing pp hq.nonneg (scheme.nested h)
  have low : d ⊥ = 0 := flat_divergence hp hq scheme.bottom
  have high : d ⊤ = divergence q p id := divergence_full scheme.top p q
  have step := layer_bound cut d hd low
  rw [high] at step
  rw [transfer _ _ _ _ hq]
  unfold d at step
  linarith

theorem observed_nonneg (h : Scheme key) (hp : Law p) (pp : ∀ x, 0 < p x)
    (cut : Cut a 0) (x : Ω) : 0 ≤ observed a key p 0 x := by
  have d : Monotone (fun i => loss p (key i) x) := by
    intro i j e
    exact neg_le_neg (Real.log_le_log (mass_pos pp _ x)
      (mass_mono hp.nonneg x (h.nested e)))
  have hb : loss p (key ⊥) x = 0 := by
    classical
    have hm : mass p (key ⊥) x = 1 := by
      apply Eq.trans _ hp.total
      exact sum_congr rfl fun y _ => if_pos (h.bottom y x)
    simp [loss,hm]
  have st := layer_bound cut _ d hb
  unfold observed
  linarith

end Deviation
