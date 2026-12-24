import Models
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Field

/-! Joint type classes. All arrangements of a word with prescribed letter
counts form a table on which every letterwise projection is uniform, with
log sizes growing at the rate of the entropies. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Nat
open Finset Real Filter Topology
namespace Deviation

/-! ### Factorials on the log scale -/

theorem log_factorial_lower (k : ℕ) : k * log k - k ≤ log (k ! : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h'
  linarith

theorem log_factorial_step (k : ℕ) : log (k ! : ℝ) ≤ (k + 1) * log (k + 1) - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hf : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) hf.ne']
    push_cast
    have r := Real.log_le_sub_one_of_pos (div_pos h1 h2)
    rw [Real.log_div h1.ne' h2.ne'] at r
    have r' := mul_le_mul_of_nonneg_left r h2.le
    have e : ((k : ℝ) + 2) * (((k : ℝ) + 1) / (k + 2) - 1) = -1 := by field_simp; ring
    rw [e] at r'
    have e2 : (k : ℝ) + 1 + 1 = k + 2 := by ring
    rw [e2]
    linarith

theorem log_factorial_upper (k : ℕ) :
    log (k ! : ℝ) ≤ k * log k - k + (1 + log (k + 1)) := by
  refine (log_factorial_step k).trans ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have r := Real.log_le_sub_one_of_pos (div_pos (add_pos hk' one_pos) hk')
  rw [Real.log_div (by positivity) hk'.ne'] at r
  have r' := mul_le_mul_of_nonneg_left r hk'.le
  have e : (k : ℝ) * (((k : ℝ) + 1) / k - 1) = 1 := by field_simp; ring
  rw [e] at r'
  linarith

theorem log_div_limit : Tendsto (fun n : ℕ => log (n : ℝ) / n) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

theorem const_div_limit (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- The leading terms of a factorial at a linear rate. -/
theorem log_factorial_limit {k : ℕ → ℕ} {x : ℝ}
    (h : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (log ((k n)! : ℝ) - k n * log n + k n) / n) atTop (𝓝 (x * log x)) := by
  have main : Tendsto (fun n => ((k n : ℝ) / n) * log ((k n : ℝ) / n)) atTop (𝓝 (x * log x)) :=
    (Real.continuous_mul_log.tendsto x).comp h
  have one : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := const_div_limit 1
  have err : Tendsto (fun n : ℕ => 1 / (n : ℝ) + log n / n + ((k n : ℝ) / n + 1 / n) * (1 / n))
      atTop (𝓝 0) := by
    have := (one.add log_div_limit).add ((h.add one).mul one)
    simpa using this
  have up := main.add err
  rw [add_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' main up ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have l := log_factorial_lower (k n)
    rw [le_div_iff₀ hn']
    rcases Nat.eq_zero_or_pos (k n) with e | e
    · simp [e]
    have e' : (0 : ℝ) < k n := by exact_mod_cast e
    rw [Real.log_div e'.ne' hn'.ne']
    have : (k n : ℝ) / n * (log (k n) - log n) * n = k n * (log (k n) - log n) := by field_simp
    rw [this]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have u := log_factorial_upper (k n)
    have step : log ((k n : ℝ) + 1) ≤ log n + ((k n : ℝ) / n + 1 / n) := by
      have r := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < k n + 1) hn')
      rw [Real.log_div (by positivity) hn'.ne', add_div] at r
      linarith
    rw [div_le_iff₀ hn']
    have expand : ((k n : ℝ) / n * log ((k n : ℝ) / n) +
        (1 / (n : ℝ) + log n / n + ((k n : ℝ) / n + 1 / n) * (1 / n))) * n =
        k n * log ((k n : ℝ) / n) + 1 + log n + ((k n : ℝ) / n + 1 / n) := by
      field_simp
      ring
    rw [expand]
    rcases Nat.eq_zero_or_pos (k n) with e | e
    · simp only [e, Nat.factorial_zero, Nat.cast_one, Real.log_one, Nat.cast_zero, zero_mul,
        zero_div, zero_add, sub_zero, add_zero]
      have : 0 ≤ log (n : ℝ) := Real.log_natCast_nonneg n
      positivity
    have e' : (0 : ℝ) < k n := by exact_mod_cast e
    rw [Real.log_div e'.ne' hn'.ne']
    linarith

/-! ### Arrangements with prescribed counts -/

variable {Ω β γ : Type} [Fintype Ω]

/-- Positions, grouped by the letter that the reference word puts there. -/
def Pos (k : Ω → ℕ) := Σ x, Fin (k x)

instance (k : Ω → ℕ) : Fintype (Pos k) := by unfold Pos; infer_instance

/-- The reference word. -/
def letter (k : Ω → ℕ) (i : Pos k) : Ω := i.1

/-- All arrangements of the reference word. -/
def Words (k : Ω → ℕ) := {w : Pos k → Ω // ∃ σ : Equiv.Perm (Pos k), w = letter k ∘ σ}

instance (k : Ω → ℕ) : Fintype (Words k) := by unfold Words; infer_instance
instance (k : Ω → ℕ) : Nonempty (Words k) := ⟨⟨letter k, 1, rfl⟩⟩

def stab {P : Type} [Fintype P] (u : P → β) : ℕ :=
  (univ.filter fun σ : Equiv.Perm P => u ∘ σ = u).card

theorem stab_pos {P : Type} [Fintype P] (u : P → β) : 0 < stab u :=
  card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

theorem stab_shift {P : Type} [Fintype P] (u : P → β) (τ : Equiv.Perm P) :
    (univ.filter fun σ : Equiv.Perm P => u ∘ σ = u ∘ τ).card = stab u := by
  unfold stab
  refine card_equiv (Equiv.mulRight τ⁻¹) fun σ => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight]
  constructor
  · intro h
    funext i
    have := congrFun h (τ⁻¹ i)
    simpa [Equiv.Perm.mul_apply] using this
  · intro h
    funext i
    have := congrFun h (τ i)
    simpa [Equiv.Perm.mul_apply] using this

theorem stab_eq {P : Type} [Fintype P] (u : P → β) {T : Finset β} (hT : ∀ i, u i ∈ T) :
    stab u = ∏ b ∈ T, (univ.filter fun i => u i = b).card ! := by
  have h := DomMulAct.stabilizer_card' u
  rw [Fintype.card_subtype] at h
  unfold stab
  rw [h]
  have e : ∀ b, Fintype.card {a // u a = b} = (univ.filter fun i => u i = b).card :=
    fun b => Fintype.card_subtype _
  simp_rw [e]
  refine prod_subset (fun b hb => ?_) fun b _ hb => ?_
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    exact hT i
  · rw [filter_false_of_mem, card_empty, Nat.factorial_zero]
    intro i _ e
    exact hb (mem_image.mpr ⟨i, mem_univ _, e⟩)

variable (k : Ω → ℕ)

/-- Occurrences of a value of `f` in the reference word. -/
def times (f : Ω → β) (b : β) : ℕ := ∑ x with f x = b, k x

theorem times_eq (f : Ω → β) (b : β) :
    (univ.filter fun i : Pos k => f (letter k i) = b).card = times k f b := by
  have h : (univ.filter fun i : Pos k => f (letter k i) = b).card =
      ∑ i : Pos k, if f (letter k i) = b then 1 else 0 := by rw [← sum_filter]; simp
  have h2 : (∑ i : Pos k, if f (letter k i) = b then 1 else 0) =
      ∑ x, ∑ _j : Fin (k x), if f x = b then 1 else 0 :=
    Fintype.sum_sigma (fun i : (Σ x, Fin (k x)) => if f i.1 = b then 1 else 0)
  rw [h, h2, times, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : f x = b <;> simp [e]

/-- Fibers of a letterwise map have equal size. -/
theorem words_fiber (f : Ω → β) (w : Words k) :
    (univ.filter fun z : Words k => f ∘ z.1 = f ∘ w.1).card * stab (letter k) =
      stab (f ∘ letter k) := by
  obtain ⟨w, τ, rfl⟩ := w
  let g : Equiv.Perm (Pos k) → Words k := fun σ => ⟨letter k ∘ σ, σ, rfl⟩
  have h := card_eq_sum_card_fiberwise (f := g)
    (s := univ.filter fun σ : Equiv.Perm (Pos k) =>
      (f ∘ letter k) ∘ σ = (f ∘ letter k) ∘ τ)
    (t := univ.filter fun z : Words k => f ∘ z.1 = f ∘ (letter k ∘ τ))
    (fun σ hσ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2⟩)
  rw [stab_shift (f ∘ letter k) τ] at h
  change (univ.filter fun z : Words k => f ∘ z.1 = f ∘ (letter k ∘ τ)).card * _ = _
  rw [h, ← smul_eq_mul, ← sum_const]
  refine (sum_congr rfl fun z hz => ?_).symm
  obtain ⟨z, ρ, rfl⟩ := z
  rw [← stab_shift (letter k) ρ]
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and, g]
  constructor
  · exact fun h => congrArg Subtype.val h.2
  · intro e
    refine ⟨?_, Subtype.ext e⟩
    have := (mem_filter.mp hz).2
    rw [Function.comp_assoc, e]
    exact this

theorem words_card_aux (f : Ω → β) (hf : ∀ x y, f x = f y) :
    Fintype.card (Words k) * stab (letter k) = stab (f ∘ letter k) := by
  rw [← words_fiber k f ⟨letter k, 1, rfl⟩, filter_true_of_mem, card_univ]
  exact fun z _ => funext fun i => hf _ _

theorem words_card : Fintype.card (Words k) * stab (letter k) = (∑ x, k x)! := by
  rw [words_card_aux k (fun _ => ()) fun _ _ => rfl,
    stab_eq (T := {()}) _ fun _ => mem_singleton_self _, prod_singleton]
  have h := times_eq k (fun _ => ()) ()
  simp only [times, filter_true] at h
  simp [h]

/-- The common loss of a letterwise projection on the arrangement table. -/
def typeLoss (f : Ω → β) : ℝ :=
  log ((∑ x, k x)! : ℝ) - ∑ b ∈ univ.image f, log ((times k f b)! : ℝ)

theorem words_mass (f : Ω → β) (w : Words k) :
    mass (uniform (Words k)) (fun z : Words k => f ∘ z.1) w =
      stab (f ∘ letter k) / ((∑ x, k x)! : ℝ) := by
  have a := stab_pos (letter k)
  have a' : (0 : ℝ) < stab (letter k) := by exact_mod_cast a
  have c : (0 : ℝ) < Fintype.card (Words k) := by exact_mod_cast Fintype.card_pos
  rw [uniform_mass, ← words_fiber k f w, ← words_card k]
  push_cast
  field_simp

theorem words_loss (f : Ω → β) (w : Words k) :
    loss (uniform (Words k)) (fun z : Words k => f ∘ z.1) w = typeLoss k f := by
  have a : (0 : ℝ) < stab (f ∘ letter k) := by exact_mod_cast stab_pos _
  have c : (0 : ℝ) < ((∑ x, k x)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [loss, words_mass, Real.log_div a.ne' c.ne', typeLoss,
    stab_eq (T := univ.image f) (f ∘ letter k)
      fun i => mem_image_of_mem f (mem_univ _)]
  have e : ∀ b, (univ.filter fun i : Pos k => (f ∘ letter k) i = b).card = times k f b :=
    fun b => times_eq k f b
  simp_rw [e]
  push_cast
  rw [Real.log_prod fun b _ => by exact_mod_cast (Nat.factorial_pos _).ne']
  ring

/-! ### Rates -/

/-- Letter counts at scale `n`. -/
def counts (p : Ω → ℝ) (c : ℝ) (n : ℕ) (x : Ω) : ℕ := ⌈c * p x * n⌉₊

theorem counts_limit {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) {c : ℝ} (hc : 0 ≤ c) (x : Ω) :
    Tendsto (fun n : ℕ => (counts p c n x : ℝ) / n) atTop (𝓝 (c * p x)) :=
  (tendsto_nat_ceil_mul_div_atTop (mul_nonneg hc (hp x))).comp tendsto_natCast_atTop_atTop

theorem times_limit {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) {c : ℝ} (hc : 0 ≤ c) (f : Ω → β) (b : β) :
    Tendsto (fun n : ℕ => (times (counts p c n) f b : ℝ) / n) atTop (𝓝 (c * pr p f b)) := by
  unfold times pr
  push_cast
  simp_rw [sum_div, mul_sum]
  exact tendsto_finsetSum _ fun x _ => counts_limit hp hc x

theorem typeLoss_limit {p : Ω → ℝ} (hp : Law p) {c : ℝ} (hc : 0 ≤ c) (f : Ω → β) :
    Tendsto (fun n : ℕ => typeLoss (counts p c n) f / n) atTop (𝓝 (c * entropy p f)) := by
  let T := univ.image f
  have hT : ∀ x, f x ∈ T := fun x => mem_image_of_mem _ (mem_univ x)
  have tot (n : ℕ) : ∑ x, counts p c n x = ∑ b ∈ T, times (counts p c n) f b :=
    (sum_fiberwise_of_maps_to (fun x _ => hT x) _).symm
  have h1 : Tendsto (fun n : ℕ => ((∑ x, counts p c n x : ℕ) : ℝ) / n) atTop (𝓝 c) := by
    have := tendsto_finsetSum (univ : Finset Ω) fun x _ => counts_limit hp.nonneg hc x
    rw [← mul_sum, hp.total, mul_one] at this
    push_cast
    simp_rw [sum_div]
    exact this
  have h2 := (log_factorial_limit h1).sub
    (tendsto_finsetSum T fun b _ => log_factorial_limit (times_limit hp.nonneg hc f b))
  have value : c * log c - ∑ b ∈ T, c * pr p f b * log (c * pr p f b) = c * entropy p f := by
    rw [entropy_eq p f hT, mul_sum]
    have one : ∑ b ∈ T, pr p f b = 1 := (pr_total p f hT).trans hp.total
    have e : c * log c = ∑ b ∈ T, c * log c * pr p f b := by rw [← mul_sum, one, mul_one]
    rw [e, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [negMulLog]
    rcases hc.eq_or_lt with e | e
    · simp [← e]
    by_cases z : pr p f b = 0
    · simp [z]
    · rw [Real.log_mul e.ne' z]
      ring
  rw [value] at h2
  refine h2.congr fun n => ?_
  rw [typeLoss, ← sum_div, ← sub_div]
  congr 1
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul]
  rw [tot n]
  push_cast
  ring

end Deviation
