import Continuations

/-! Conditional entropy versus the mean log degree, with equality for a
supplier of distinct values having the prescribed key distribution. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation
variable {Ω α β : Type} [Fintype Ω]

def localLog (f : Ω → α) (g : Ω → β) (x : Ω) := log (degree f g (f x))
def gap (q : Ω → ℝ) (f : Ω → α) (g : Ω → β) :=
  entropy q (both f g) - entropy q f

theorem pair_loss (f : Ω → α) (g : Ω → β) {w : α → ℝ} (x : Ω)
    (h : 0 < w (f x)) :
    loss (supply f g w) (both f g) x - loss (supply f g w) f x = localLog f g x := by
  have hd : 0 < (degree f g (f x):ℝ) := Nat.cast_pos.mpr (degree_pos g (key_mem _ _))
  rw [loss,loss,supply_pair,supply_key,Real.log_div h.ne' hd.ne', localLog]
  ring

theorem gap_le (f : Ω → α) (g : Ω → β) {q : Ω → ℝ} (hq : Law q) :
    gap q f g ≤ expect q (localLog f g) := by
  let p := supply f g (fun _ => 1)
  have pp : ∀ x, 0 < p x := supply_pos f g (fun _ _ => zero_lt_one)
  have h : Refines (both f g) f := fun _ _ e => congrArg Prod.fst e
  have dpi := data_processing pp hq.nonneg h
  have eq : expect q (localLog f g) =
      expect q (loss p (both f g)) - expect q (loss p f) := by
    rw [← expect_sub]
    exact congrArg (expect q) (funext fun x =>
      (pair_loss f g (w:=fun _ => 1) x zero_lt_one).symm)
  rw [eq,cross_entropy,cross_entropy,gap]
  linarith

theorem supply_gap (f : Ω → α) (g : Ω → β) {w : α → ℝ} (hw : ∀ a ∈ keys f, 0 ≤ w a) :
    gap (supply f g w) f g = expect (supply f g w) (localLog f g) := by
  rw [gap,entropy,entropy,← expect_sub]
  refine sum_congr rfl fun x _ => ?_
  rcases (hw _ (key_mem f x)).eq_or_lt with h|h
  · simp [supply,← h]
  · exact congrArg (supply f g w x * ·) (pair_loss f g x h)

theorem same_key_mean (f : Ω → α) (v : α → ℝ) {p q : Ω → ℝ}
    (h : ∀ x, mass p f x = mass q f x) :
    expect p (fun x => v (f x)) = expect q (fun x => v (f x)) := by
  rw [expect,expect,← block_sum f,← block_sum f (fun x => q x * v (f x))]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  have e (w : Ω → ℝ) : (∑ y ∈ block f (f x), w y * v (f y)) = mass w f x * v (f x) := by
    rw [mass_block,sum_mul]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
  rw [e,e,h]

theorem local_attained (f : Ω → α) (g : Ω → β) {q : Ω → ℝ} (hq : Law q) :
    ∃ p : Ω → ℝ, Law p ∧ (∀ x, mass p f x = mass q f x) ∧
        gap p f g = expect q (localLog f g) := by
  let w := fun a => ∑ x ∈ block f a, q x
  have hw : ∀ a ∈ keys f, 0 ≤ w a := fun _ _ => sum_nonneg fun x _ => hq.nonneg x
  have total : ∑ a ∈ keys f, w a = 1 := (block_sum f q).trans hq.total
  have he : ∀ x, mass (supply f g w) f x = mass q f x :=
    fun x => (supply_key f g w x).trans (mass_block q f x).symm
  refine ⟨supply f g w,supply_law f g hw total,he,?_⟩
  rw [supply_gap f g hw]
  exact same_key_mean f (fun a => log (degree f g a)) he

end Deviation
