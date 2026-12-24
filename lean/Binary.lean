import Rigidity

/-! The binary pair law whose observed mutual information has mean of
second order and mean absolute value of first order, so that the square
root in the bound for the mean absolute value is necessary. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Deviation

theorem mass_iff {Ω α : Type} [Fintype Ω] (p : Ω → ℝ) (f : Ω → α) (x : Ω) {P : Ω → Prop}
    [DecidablePred P] (h : ∀ y, f y = f x ↔ P y) : mass p f x = ∑ y, if P y then p y else 0 :=
  sum_congr rfl fun y _ => if_congr (h y) rfl rfl

/-- The sign `(-1)^(x+y)`. -/
def parity (z : Bool × Bool) : ℝ := if z.1 = z.2 then 1 else -1

theorem parity_abs (z : Bool × Bool) {ε : ℝ} (h : |ε| < 1) : 0 < 1 + ε * parity z := by
  rw [abs_lt] at h
  unfold parity
  split <;> linarith

/-- The law `(1 + ε (-1)^(x+y)) / 4` on pairs of bits. -/
def pairLaw (ε : ℝ) (h : |ε| < 1) : Model (∅ : Schema (Fin 2)) where
  Ω := Bool × Bool
  α := Bool
  fin := inferInstance
  row z := ![z.1, z.2]
  distinct x y e := Prod.ext (congrFun e 0) (congrFun e 1)
  obeys _ hd := absurd hd (Set.notMem_empty _)
  p z := (1 + ε * parity z) / 4
  law := by
    refine ⟨fun z => (div_pos (parity_abs z h) (by norm_num)).le, ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, parity]
    norm_num
    ring
  pos z := div_pos (parity_abs z h) (by norm_num)

variable {ε : ℝ} (h : |ε| < 1)

theorem pair_marginal (i : Fin 2) (z : Bool × Bool) :
    mass (pairLaw ε h).p ((pairLaw ε h).key {i}) z = 1 / 2 := by
  have k (u : Bool × Bool) : (pairLaw ε h).key {i} u = (pairLaw ε h).key {i} z ↔
      (![u.1, u.2] : Fin 2 → Bool) i = (![z.1, z.2] : Fin 2 → Bool) i := by
    refine ((pairLaw ε h).key_eq).trans ⟨fun a => a i (mem_singleton_self i), fun a v hv => ?_⟩
    rw [mem_singleton.mp hv]
    exact a
  refine (mass_iff _ _ _ k).trans ?_
  change ∑ u : Bool × Bool, (if (![u.1, u.2] : Fin 2 → Bool) i = (![z.1, z.2] : Fin 2 → Bool) i
    then (1 + ε * parity u) / 4 else 0) = 1 / 2
  rw [Fintype.sum_prod_type]
  obtain ⟨a, b⟩ := z
  fin_cases i <;> cases a <;> cases b <;> simp [parity] <;> ring

/-- The observed mutual information is `log (1 ± ε)`. -/
theorem pair_info (z : Bool × Bool) :
    form info ((pairLaw ε h).s z) = log (1 + ε * parity z) := by
  have m (i : Fin 2) : (pairLaw ε h).s z {i} = log 2 := by
    refine (congrArg (fun t => -log t) (pair_marginal h i z)).trans ?_
    rw [one_div, Real.log_inv, neg_neg]
  have t : (pairLaw ε h).s z univ = log 4 - log (1 + ε * parity z) := by
    refine ((pairLaw ε h).s_univ z).trans ?_
    change -log ((1 + ε * parity z) / 4) = _
    rw [Real.log_div (parity_abs z h).ne' (by norm_num)]
    ring
  refine (form_info _).trans ?_
  rw [m, m, t, show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
  ring

theorem pair_expect (g : ℝ → ℝ) :
    expect (pairLaw ε h).p (fun z => g (form info ((pairLaw ε h).s z))) =
      (1 + ε) / 2 * g (log (1 + ε)) + (1 - ε) / 2 * g (log (1 - ε)) := by
  have e : expect (pairLaw ε h).p (fun z => g (form info ((pairLaw ε h).s z))) =
      ∑ z : Bool × Bool, (1 + ε * parity z) / 4 * g (log (1 + ε * parity z)) :=
    sum_congr rfl fun z _ => congrArg (fun t => (pairLaw ε h).p z * g t) (pair_info h z)
  rw [e, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, parity, if_true, reduceCtorEq, if_false, mul_one, mul_neg,
    ← sub_eq_add_neg]
  ring

/-- The two values have probabilities `(1 ± ε) / 2`. -/
theorem pair_probability (h0 : ε ≠ 0) :
    (pairLaw ε h).prob (fun z => form info ((pairLaw ε h).s z) = log (1 + ε)) = (1 + ε) / 2 ∧
      (pairLaw ε h).prob (fun z => form info ((pairLaw ε h).s z) = log (1 - ε)) = (1 - ε) / 2 := by
  have b := abs_lt.mp h
  have ne : log (1 + ε) ≠ log (1 - ε) := fun e => h0 (by
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) e
    linarith)
  have t (r : ℝ) : (pairLaw ε h).prob (fun z => form info ((pairLaw ε h).s z) = r) =
      (1 + ε) / 2 * (if log (1 + ε) = r then 1 else 0) +
        (1 - ε) / 2 * if log (1 - ε) = r then 1 else 0 := by
    rw [← pair_expect h fun y => if y = r then 1 else 0]
    unfold Model.prob expect
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    change _ = (pairLaw ε h).p z * if form info ((pairLaw ε h).s z) = r then 1 else 0
    rw [mul_ite, mul_one, mul_zero]
  constructor
  · rw [t, if_pos rfl, if_neg ne.symm]
    ring
  · rw [t, if_neg ne, if_pos rfl]
    ring

/-- `E Y`. -/
def pairMean (ε : ℝ) : ℝ := (1 + ε) / 2 * log (1 + ε) + (1 - ε) / 2 * log (1 - ε)

/-- `E |Y|`. -/
def pairAbs (ε : ℝ) : ℝ := (1 + ε) / 2 * |log (1 + ε)| + (1 - ε) / 2 * |log (1 - ε)|

theorem pair_mean : expect (pairLaw ε h).p (fun z => form info ((pairLaw ε h).s z)) = pairMean ε :=
  pair_expect h id

theorem pair_abs : expect (pairLaw ε h).p (fun z => |form info ((pairLaw ε h).s z)|) = pairAbs ε :=
  pair_expect h fun y => |y|

theorem log_slope : Tendsto (fun t : ℝ => log (1 + t) / t) (𝓝[≠] 0) (𝓝 1) := by
  have d : HasDerivAt (fun t : ℝ => log (1 + t)) 1 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num))
    simpa using this
  have s := d.tendsto_slope
  refine s.congr fun t => ?_
  simp [slope_def_field]

theorem to_punctured {f : ℝ → ℝ} (c : Tendsto f (𝓝 0) (𝓝 0)) (n : ∀ t, 0 < t → f t ≠ 0) :
    Tendsto f (𝓝[>] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨c.mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun t ht => n t ht⟩

/-- The mean is asymptotic to `ε² / 2`. -/
theorem pairMean_limit : Tendsto (fun ε => pairMean ε / ε ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have a := log_slope.comp (to_punctured (f := fun t => t) tendsto_id fun t ht => ht.ne')
  have b := log_slope.comp (to_punctured (f := fun t => -t) (by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg) fun t ht => (neg_neg_of_pos ht).ne)
  have c := log_slope.comp (to_punctured (f := fun t => -t ^ 2) (by
    have : Continuous fun t : ℝ => -t ^ 2 := by fun_prop
    simpa using this.tendsto 0) fun t ht => (neg_neg_of_pos (pow_pos ht 2)).ne)
  have l := ((a.add b).sub c).const_mul (1 / 2)
  rw [show (1 / 2 : ℝ) * (1 + 1 - 1) = 1 / 2 by norm_num] at l
  refine l.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have t0 := ht.1.ne'
  have p1 : (1 + t) ≠ 0 := by linarith [ht.1]
  have p2 : (1 - t) ≠ 0 := by linarith [ht.2]
  have e : log (1 + -t ^ 2) = log (1 + t) + log (1 - t) := by
    rw [← Real.log_mul p1 p2]
    congr 1
    ring
  simp only [Function.comp, pairMean]
  rw [e, ← sub_eq_add_neg]
  field_simp
  ring

/-- The mean absolute value is asymptotic to `ε`. -/
theorem pairAbs_limit : Tendsto (fun ε => pairAbs ε / ε) (𝓝[>] 0) (𝓝 1) := by
  have a := log_slope.comp (to_punctured (f := fun t => t) tendsto_id fun t ht => ht.ne')
  have b := log_slope.comp (to_punctured (f := fun t => -t) (by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg) fun t ht => (neg_neg_of_pos ht).ne)
  have u : Tendsto (fun t : ℝ => (1 + t) / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have : Continuous fun t : ℝ => (1 + t) / 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have v : Tendsto (fun t : ℝ => (1 - t) / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have : Continuous fun t : ℝ => (1 - t) / 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have l := (u.mul a).add (v.mul b)
  rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * 1 = 1 by norm_num] at l
  refine l.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have t0 := ht.1.ne'
  have p1 : 0 ≤ log (1 + t) := Real.log_nonneg (by linarith [ht.1])
  have p2 : log (1 - t) ≤ 0 := Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1])
  simp only [Function.comp, pairAbs]
  rw [abs_of_nonneg p1, abs_of_nonpos p2, ← sub_eq_add_neg]
  field_simp

/-- For a biased bit the entropy less the observed loss has mean zero, but its
two values have opposite signs. So a prescribed marginal entropy, which is not
kept under reweighting, gives no one-sided bound. -/
theorem biased_bit {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (ne : p ≠ 1 / 2) :
    let r : Bool → ℝ := fun b => if b then p else 1 - p
    expect r (fun b => entropy r id - loss r id b) = 0 ∧
      (entropy r id - loss r id true) * (entropy r id - loss r id false) < 0 := by
  intro r
  have q0 : 0 < 1 - p := sub_pos.mpr h1
  have t : loss r id true = -log p := by
    rw [loss, mass_id]
    rfl
  have f : loss r id false = -log (1 - p) := by
    rw [loss, mass_id]
    rfl
  have e : entropy r id = p * -log p + (1 - p) * -log (1 - p) := by
    change ∑ b, r b * loss r id b = _
    rw [Fintype.sum_bool, t, f]
    rfl
  have d : log p - log (1 - p) ≠ 0 := fun z => ne (by
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr h0) (Set.mem_Ioi.mpr q0) (sub_eq_zero.mp z)
    linarith)
  constructor
  · change ∑ b, r b * (entropy r id - loss r id b) = 0
    rw [Fintype.sum_bool, t, f, e]
    change p * _ + (1 - p) * _ = 0
    ring
  · rw [t, f, e]
    have s : (p * -log p + (1 - p) * -log (1 - p) - -log p) *
        (p * -log p + (1 - p) * -log (1 - p) - -log (1 - p)) =
        -(p * (1 - p) * (log p - log (1 - p)) ^ 2) := by ring
    rw [s]
    exact neg_neg_of_pos (mul_pos (mul_pos h0 q0) (pow_pos (abs_pos.mpr d) 2 |>.trans_eq (sq_abs _)))

end Deviation
