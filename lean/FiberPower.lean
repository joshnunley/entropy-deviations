import Uniform
import Transfers
import Deviation

/-! Signed powers of full fibers. We price a candidate exponent by adding
a top coefficient. Only the finite entropy and cut bounds are assumed. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation
variable {I Ω α : Type} [Fintype I] [Fintype Ω]

def fiber (f : Ω → α) (x : Ω) := (univ.filter fun y => f y = f x).card

theorem fiber_log (f : Ω → α) (x : Ω) :
    log (fiber f x) = log (Fintype.card Ω) - loss (uniform Ω) f x := by
  have h : 0 < fiber f x := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hn : Nonempty Ω := ⟨x⟩
  rw [loss,uniform_mass]
  change _ = log (Fintype.card Ω) - -log ((fiber f x:ℝ) / Fintype.card Ω)
  rw [Real.log_div (by positivity) (by positivity)]
  ring

theorem logs (a : I → ℝ) (key : I → Ω → α) (x : Ω) :
    form a (fun i => log (fiber (key i) x)) =
      (∑ i, a i) * log (Fintype.card Ω) -
        form a (fun i => loss (uniform Ω) (key i) x) := by
  simp only [fiber_log,form,mul_sub,sum_sub_distrib,sum_mul]

variable [PartialOrder I] [OrderTop I]
def addTop (a : I → ℝ) (r : ℝ) (i : I) := a i + if i = ⊤ then r - 1 else 0

theorem form_addTop (a v : I → ℝ) (u : ℝ) :
    form (addTop a u) v = form a v + (u-1)*v ⊤ := by
  simp [form,addTop,add_mul,sum_add_distrib,ite_mul]

variable [OrderBot I] {a : I → ℝ} {u : ℝ} {key : I → Ω → α}

omit [Fintype I] in
theorem cut_addTop (h : Cut a u) : Cut (addTop a u) 1 := by
  intro U hu ht
  have b := h U hu ht
  simp only [addTop,sum_add_distrib,sum_ite_eq',ht,if_true]
  linarith

omit [Fintype I] in
theorem unit_top_loss (sch : Scheme key) (x : Ω) :
    loss (uniform Ω) (key ⊤) x = log (Fintype.card Ω) := by
  simp [loss,mass,sch.top.eq_iff,uniform]

theorem one_row (sch : Scheme key) (a : I → ℝ) (u : ℝ) (x : Ω) :
    uniform Ω x * exp (-1 * observed (addTop a u) key (uniform Ω) 0 x) =
      exp (form a (fun i => log (fiber (key i) x))) /
        exp (((∑ i, a i)+u)*log (Fintype.card Ω)) := by
  have hn : Nonempty Ω := ⟨x⟩
  rw [← Real.exp_log (uniform_pos x), ← Real.exp_add, ← Real.exp_sub, logs, observed,
    form_addTop, unit_top_loss sch,uniform,Real.log_inv]
  ring_nf

theorem fiber_power [Nonempty Ω] (sch : Scheme key) (cost : Cut a u)
    (valid : ∀ q : Ω → ℝ, Law q →
      0 ≤ form a (fun i => entropy q (key i)) + (u-1)*entropy q (key ⊤)) :
    (∑ x, exp (form a (fun i => log (fiber (key i) x)))) ≤
      exp (((∑ i, a i)+u)*log (Fintype.card Ω)) := by
  have ok : ValidOn (addTop a u) key 0 := fun q hq => by
    rw [zero_add,form_addTop]
    exact valid q hq
  have h := moment sch (uniform_law Ω) uniform_pos (cut_addTop cost) ok
    zero_le_one (by simp)
  simp only [one_row sch, div_eq_mul_inv, ← sum_mul] at h
  rw [← div_eq_mul_inv] at h
  exact (div_le_one (exp_pos _)).mp h

/-- The signed residual comparison and the entropy test are separate
premises. The fixed top weight can make the first one negative. -/
theorem certified_fiber_power [Nonempty Ω] (sch : Scheme key) {f : I → I → ℝ}
    (forward : ∀ i j, 0 ≤ f i j ∧ (0 < f i j → i ≤ j))
    (residual : -a ⊤ + (∑ i, max 0 (remainder (reducedWeight a) f i)) ≤ u)
    (valid : ∀ q : Ω → ℝ, Law q →
      0 ≤ form a (fun i => entropy q (key i)) + (u-1)*entropy q (key ⊤)) :
    (∑ x, exp (form a (fun i => log (fiber (key i) x)))) ≤
      exp (((∑ i, a i)+u)*log (Fintype.card Ω)) :=
  fiber_power sch (certify_forced forward residual) valid

end Deviation
