import Orders
import Models
import Mathlib.Data.ENNReal.Inv

/-! The degree statistic of every order `0 < p ≤ ∞`, its entropy bound and
the law which attains it. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ENNReal
open Finset Real
namespace Deviation
variable {Ω α β : Type} [Fintype Ω] [Nonempty Ω]

/-- The largest number of values above one key. -/
def maxDegree (f : Ω → α) (g : Ω → β) : ℕ :=
  univ.sup' univ_nonempty fun x => degree f g (f x)

/-- `D_p`: keys are counted once each. -/
def orderStat (f : Ω → α) (g : Ω → β) (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then maxDegree f g
  else (∑ a ∈ keys f, (degree f g a : ℝ) ^ p.toReal) ^ (1 / p.toReal)

theorem maxDegree_ge (f : Ω → α) (g : Ω → β) (x : Ω) : degree f g (f x) ≤ maxDegree f g :=
  le_sup' (fun x => degree f g (f x)) (mem_univ x)

theorem maxDegree_attained (f : Ω → α) (g : Ω → β) : ∃ x, degree f g (f x) = maxDegree f g := by
  obtain ⟨x, _, e⟩ := exists_mem_eq_sup' univ_nonempty fun x => degree f g (f x)
  exact ⟨x, e.symm⟩

theorem degree_pos' (f : Ω → α) (g : Ω → β) (x : Ω) : 0 < degree f g (f x) :=
  degree_pos g (key_mem f x)

theorem maxDegree_pos (f : Ω → α) (g : Ω → β) : 0 < maxDegree f g := by
  obtain ⟨x, e⟩ := maxDegree_attained f g
  exact e ▸ degree_pos' f g x

theorem powerSum_eq (f : Ω → α) (g : Ω → β) (p : ℝ) :
    ∑ a ∈ keys f, (degree f g a : ℝ) ^ p = powerSum f g p := by
  refine sum_congr rfl fun a ha => ?_
  rw [Real.rpow_def_of_pos (by exact_mod_cast degree_pos g ha), mul_comm]

theorem orderStat_top (f : Ω → α) (g : Ω → β) : orderStat f g ⊤ = maxDegree f g := if_pos rfl

theorem orderStat_pos (f : Ω → α) (g : Ω → β) (p : ℝ≥0∞) : 0 < orderStat f g p := by
  unfold orderStat
  split
  · exact_mod_cast maxDegree_pos f g
  · rw [powerSum_eq]
    exact Real.rpow_pos_of_pos (power_pos f g _) _

theorem log_orderStat (f : Ω → α) (g : Ω → β) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    log (orderStat f g p) = (p⁻¹).toReal * log (powerSum f g p.toReal) := by
  rw [orderStat, if_neg hp, powerSum_eq, Real.log_rpow (power_pos f g _), ENNReal.toReal_inv,
    one_div]

/-- The degree inequality for all orders. -/
theorem stat_bound (f : Ω → α) (g : Ω → β) {p : ℝ≥0∞} (h0 : p ≠ 0) {q : Ω → ℝ} (hq : Law q) :
    gap q f g + (p⁻¹).toReal * entropy q f ≤ log (orderStat f g p) := by
  by_cases hp : p = ⊤
  · subst hp
    rw [orderStat_top, ENNReal.inv_top, ENNReal.toReal_zero, zero_mul, add_zero]
    refine (gap_le f g hq).trans ?_
    rw [← mean_const hq (log (maxDegree f g))]
    refine mean_mono hq.nonneg fun x _ => ?_
    exact Real.log_le_log (by exact_mod_cast degree_pos' f g x)
      (by exact_mod_cast maxDegree_ge f g x)
  · have pos : 0 < p.toReal := ENNReal.toReal_pos h0 hp
    rw [log_orderStat f g hp, ENNReal.toReal_inv]
    have b := mul_le_mul_of_nonneg_left (order_bound f g pos.le hq) (inv_nonneg.mpr pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul] at b
    linarith

/-- For finite orders the slack is the divergence from the weights
proportional to the powers of the degrees, up to the mean log degree. -/
theorem stat_slack (f : Ω → α) (g : Ω → β) {p : ℝ≥0∞} (h0 : p ≠ 0) (hp : p ≠ ⊤) {q : Ω → ℝ}
    (hq : Law q) : log (orderStat f g p) - (expect q (localLog f g) + (p⁻¹).toReal * entropy q f) =
      (p⁻¹).toReal * divergence q (supply f g (keyWeights f g p.toReal)) f := by
  have pos : 0 < p.toReal := ENNReal.toReal_pos h0 hp
  rw [log_orderStat f g hp, ENNReal.toReal_inv, power_identity f g p.toReal hq]
  field_simp
  ring

/-- A largest fiber, with its distinct values equally likely. -/
theorem max_attained (f : Ω → α) (g : Ω → β) :
    ∃ q : Ω → ℝ, Law q ∧ gap q f g = log (maxDegree f g) := by
  obtain ⟨x, e⟩ := maxDegree_attained f g
  let w : α → ℝ := fun a => if a = f x then 1 else 0
  have hw : ∀ a ∈ keys f, 0 ≤ w a := fun a _ => by
    dsimp only [w]
    split <;> norm_num
  have tot : ∑ a ∈ keys f, w a = 1 := by
    simp [w, key_mem]
  have law := supply_law f g hw tot
  refine ⟨supply f g w, law, ?_⟩
  rw [supply_gap f g hw, ← mean_const law (log (maxDegree f g))]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : f y = f x
  · rw [localLog, h, e]
  · have z : supply f g w y = 0 := by simp [supply, w, h]
    rw [z, zero_mul, zero_mul]

theorem stat_attained (f : Ω → α) (g : Ω → β) {p : ℝ≥0∞} (h0 : p ≠ 0) :
    ∃ q : Ω → ℝ, Law q ∧ gap q f g + (p⁻¹).toReal * entropy q f = log (orderStat f g p) := by
  by_cases hp : p = ⊤
  · subst hp
    obtain ⟨q, hq, e⟩ := max_attained f g
    exact ⟨q, hq, by rw [orderStat_top, ENNReal.inv_top, ENNReal.toReal_zero, zero_mul, add_zero, e]⟩
  · have pos : 0 < p.toReal := ENNReal.toReal_pos h0 hp
    obtain ⟨q, hq, e⟩ := order_attained f g p.toReal
    refine ⟨q, hq, ?_⟩
    rw [log_orderStat f g hp, ENNReal.toReal_inv, ← e, mul_add, ← mul_assoc,
      inv_mul_cancel₀ pos.ne', one_mul, add_comm]

/-- Entropy is at most the logarithm of the number of points. -/
theorem entropy_le_card {q : Ω → ℝ} (hq : Law q) (f : Ω → β) :
    entropy q f ≤ log (Fintype.card Ω) := by
  have c := cross_entropy (uniform Ω) q f
  have d := divergence_nonneg (uniform_law Ω) uniform_pos hq f
  have b : expect q (loss (uniform Ω) f) ≤ log (Fintype.card Ω) := by
    rw [← mean_const hq (log (Fintype.card Ω))]
    refine mean_mono hq.nonneg fun x _ => ?_
    refine (loss_mono uniform_pos (f := f) (g := id) (fun _ _ e => congrArg f e) x).trans ?_
    rw [loss, mass_id, uniform, Real.log_inv, neg_neg]
  linarith

end Deviation
