import Basics

/-! Marginal masses and change of weights on a finite support. The finite
type Ω consists of distinct full observations. A key f is a projection,
or any function grouping observations into fibers. -/
noncomputable section
open Finset

namespace Deviation
variable {Ω α β : Type} [Fintype Ω]
def expect (w a : Ω → ℝ) : ℝ := ∑ x, w x * a x

structure Law (w : Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

def mass (w : Ω → ℝ) (f : Ω → α) (x : Ω) : ℝ := by
  classical
  exact ∑ y, if f y = f x then w y else 0

def loss (w : Ω → ℝ) (f : Ω → α) (x : Ω) : ℝ := -Real.log (mass w f x)

def entropy (w : Ω → ℝ) (f : Ω → α) := expect w (loss w f)

def divergence (q p : Ω → ℝ) (f : Ω → α) :=
  expect q (fun x => loss p f x - loss q f x)

def Refines (g : Ω → β) (f : Ω → α) : Prop :=
  ∀ ⦃x y⦄, g x = g y → f x = f y

variable {p q : Ω → ℝ} {f : Ω → α} {g : Ω → β}

theorem const_mass (p : Ω → ℝ) {x y : Ω} (h : f x = f y) : mass p f x = mass p f y := by
  classical
  unfold mass
  exact sum_congr rfl fun z _ => by rw [h]

theorem mass_mono (hp : ∀ x, 0 ≤ p x) (x : Ω) (h : Refines g f) :
    mass p g x ≤ mass p f x := by
  classical
  unfold mass
  refine sum_le_sum fun y _ => ?_
  by_cases e : g y = g x
  · simp [e, h e]
  · simp only [e, if_false]
    split <;> simp [hp]

theorem mass_id (w : Ω → ℝ) (x : Ω) : mass w id x = w x := by
  classical
  simp [mass]

theorem mass_ge (hp : ∀ x, 0 ≤ p x) (f : Ω → α) (x : Ω) : p x ≤ mass p f x := by
  rw [← mass_id p x] -- rewrite only the evaluation at x
  exact mass_mono hp x (fun _ _ e => congrArg f e)

theorem mass_pos (hp : ∀ x, 0 < p x) (f : Ω → α) (x : Ω) : 0 < mass p f x :=
  lt_of_lt_of_le (hp x) (mass_ge (fun y => (hp y).le) f x)

theorem exchange (p q : Ω → ℝ) (f : Ω → α) (a : Ω → ℝ)
    (ha : ∀ x y, f x = f y → a x = a y) :
    (∑ x, p x * a x * mass q f x) = ∑ y, q y * a y * mass p f y := by
  classical
  unfold mass
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases e : f x = f y
  · simp only [e, ha x y e, if_true]
    ring
  · simp [e, Ne.symm e]

theorem mean_ratio (hp : ∀ x, 0 < p x) (q : Ω → ℝ) (f : Ω → α) :
    (∑ x, p x * (mass q f x / mass p f x)) = ∑ x, q x := by
  have h := exchange p q f (fun x => (mass p f x)⁻¹)
    (fun _ _ e => congrArg Inv.inv (const_mass p e))
  calc
    _ = ∑ x, p x * (mass p f x)⁻¹ * mass q f x :=
      sum_congr rfl fun _ _ => by rw [div_eq_mul_inv]; ring
    _ = _ := h.trans (sum_congr rfl fun x _ => by
      rw [mul_assoc, inv_mul_cancel₀ (mass_pos hp f x).ne', mul_one])

theorem reverse_mass (hp : ∀ x, 0 ≤ p x) (g : Ω → β) (a : Ω → ℝ)
    (ha : ∀ x, 0 ≤ a x) (flat : ∀ x y, g x = g y → a x = a y) :
    (∑ x, q x / mass q g x * (mass p g x * a x)) ≤ ∑ x, p x * a x := by
  have h := exchange q p g (fun x => a x / mass q g x)
    (fun x y e => by rw [flat x y e, const_mass q e])
  calc
    _ = ∑ x, q x * (a x / mass q g x) * mass p g x :=
      sum_congr rfl fun _ _ => by simp only [div_eq_mul_inv]; ring
    _ ≤ _ := h.trans_le (sum_le_sum fun x _ => by
      have hn := mul_nonneg (hp x) (ha x)
      by_cases e : mass q g x = 0
      · simpa [e] using hn
      · rw [mul_assoc, div_mul_cancel₀ _ e])
end Deviation
