import Deviation

/-! A finite mixture gives the simultaneous upper bound. Saturation of
an affine entropy inequality forces equality at every support point. -/
noncomputable section
open Finset Real
namespace Deviation
variable {I Ω α J : Type} [Fintype I] [Fintype J] [Fintype Ω]

def blend (w : J → ℝ) (a : J → I → ℝ) (i : I) := ∑ j, w j * a j i

theorem form_blend (w : J → ℝ) (a : J → I → ℝ) (v : I → ℝ) :
    form (blend w a) v = ∑ j, w j * form (a j) v := by
  simp only [form, blend,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

variable {p : Ω → ℝ} {t : ℝ}

theorem rigid (hp : Law p) (pp : ∀ x, 0 < p x) (y : Ω → ℝ) (ht : 0 < t)
    (hm : (∑ x, p x * exp (-t * y x)) ≤ 1) (hz : expect p y = 0) (x : Ω) :
    y x = 0 := by
  by_contra ne
  have lt : ∑ z, p z * (-t * y z + 1) < 1 := lt_of_lt_of_le (sum_lt_sum
    (fun z _ => mul_le_mul_of_nonneg_left (add_one_le_exp _) (hp.nonneg z))
    ⟨x,mem_univ _,mul_lt_mul_of_pos_left
      (Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr ht.ne') ne)) (pp x)⟩) hm
  simp only [mul_add, mul_one, sum_add_distrib, hp.total] at lt
  have d : -t*expect p y + 1 < 1 := by rw [← scale_mean]; exact lt
  simp [hz] at d

variable [PartialOrder I] [OrderBot I] [OrderTop I]
    {a : J → I → ℝ} {w : J → ℝ} {key : I → Ω → α} {c : ℝ}

theorem simultaneous (scheme : Scheme key) (hp : Law p) (pp : ∀ x, 0 < p x)
    (hw : Law w) (cut : Cut (blend w a) c) (valid : ValidOn (blend w a) key 0)
    (ht : 0 ≤ t) (rate : t * c ≤ 1) (y : Ω → ℝ)
    (major : ∀ x j, observed (a j) key p 0 x ≤ y x) :
    (∑ x, p x * exp (-t*y x)) ≤ 1 := by
  refine le_trans (sum_le_sum ?_) (moment scheme hp pp cut valid ht rate)
  intro x _
  have h : observed (blend w a) key p 0 x ≤ y x := by
    rw [observed,zero_add,form_blend]
    calc
      _ ≤ ∑ j, w j * y x := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw.nonneg j)
        simpa only [observed,zero_add] using major x j
      _ = y x := by rw [← sum_mul,hw.total,one_mul]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ht))) (hp.nonneg _)

end Deviation
