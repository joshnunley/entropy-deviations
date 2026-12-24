import Cone

/-! Theorem 1: validity together with the cost decides the exponential
moment for all laws and already for uniform tables, with sharp lower tails. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Deviation

section forms
variable {ι : Type} [Fintype ι]

theorem form_add (a u v : ι → ℝ) : form a (u + v) = form a u + form a v := by
  simp [form, mul_add, sum_add_distrib]

theorem form_smul (a u : ι → ℝ) (c : ℝ) : form a (c • u) = c * form a u := by
  simp only [form, mul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem form_zero (a : ι → ℝ) : form a 0 = 0 := by simp [form]

theorem form_neg (a u : ι → ℝ) : form a (-u) = -form a u := by
  simp [form, sum_neg_distrib]

theorem form_sub (a u v : ι → ℝ) : form a (u - v) = form a u - form a v := by
  simp [form, mul_sub, sum_sub_distrib]

theorem continuous_form (a : ι → ℝ) : Continuous (form a) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- The sum of the absolute coefficients. -/
def weight1 (a : ι → ℝ) : ℝ := ∑ i, |a i|

theorem weight1_nonneg (a : ι → ℝ) : 0 ≤ weight1 a := sum_nonneg fun _ _ => abs_nonneg _

theorem form_near {a u v : ι → ℝ} {e : ℝ} (h : ∀ i, |u i - v i| ≤ e) :
    |form a u - form a v| ≤ weight1 a * e := by
  rw [← form_sub, form, weight1, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

end forms

variable {V : Type} [Fintype V] {S : Schema V} {a : Finset V → ℝ} {l t : ℝ}

/-- The form is nonnegative on every permitted entropy profile. -/
def Valid (S : Schema V) (a : Finset V → ℝ) : Prop := ∀ M : Model S, 0 ≤ form a M.H

theorem valid_iff : Valid S a ↔ ∀ h ∈ cone S, 0 ≤ form a h := by
  constructor
  · intro v
    refine closure_minimal ?_ (isClosed_le continuous_const (continuous_form a))
    rintro _ ⟨M, c, hc, rfl⟩
    change 0 ≤ form a (c • M.H)
    rw [form_smul]
    exact mul_nonneg hc.le (v M)
  · exact fun h M => h _ (H_mem M)

/-- The exponential moment of the observed form. -/
def Model.moment (M : Model S) (a : Finset V → ℝ) (l : ℝ) : ℝ :=
  ∑ x, M.p x * exp (-l * form a (M.s x))

theorem observed_eq (M : Model S) (a : Finset V → ℝ) (x : M.Ω) :
    observed (push S a) (fun C : Flat S => M.key C.1) M.p 0 x = form a (M.s x) := by
  rw [observed, zero_add]
  exact form_push a (M.s x) (M.s_incr x).flat

theorem observed_fun (M : Model S) (a : Finset V → ℝ) :
    observed (push S a) (fun C : Flat S => M.key C.1) M.p 0 = fun x => form a (M.s x) :=
  funext (observed_eq M a)

theorem Valid.on (h : Valid S a) (M : Model S) :
    ValidOn (push S a) (fun C : Flat S => M.key C.1) 0 := by
  intro q hq
  have e := form_push a (fun A => entropy q (M.key A)) fun A => entropy_partition (M.key_cl A) q
  rw [zero_add]
  change 0 ≤ form (push S a) (fun C : Flat S => entropy q (M.key C.1))
  rw [e]
  simpa only [← M.reweight_H q hq] using h (M.reweight q hq)

/-- Equation (5): the cost of a change of law. -/
theorem change_cost (h : Valid S a) (M : Model S) {q : M.Ω → ℝ} (hq : Law q) :
    -expect q (fun x => form a (M.s x)) ≤ cost S a * divergence q M.p id := by
  have b := changed_bound M.scheme M.law M.pos (cut_cost S a) hq (h.on M q hq)
  rwa [observed_fun] at b

theorem moment_le (h : Valid S a) (hl : 0 ≤ l) (rate : l * cost S a ≤ 1) (M : Model S) :
    M.moment a l ≤ 1 := by
  have b := moment M.scheme M.law M.pos (cut_cost S a) (h.on M) hl rate
  simp only [observed_eq] at b
  exact b

/-- With cost zero the observed form is nonnegative at every support point. -/
theorem nonneg_of_cost_zero (h : cost S a = 0) (M : Model S) (x : M.Ω) :
    0 ≤ form a (M.s x) := by
  have b := layers (M.s_incr x) a
  rw [h, zero_mul] at b
  linarith

theorem upper_tail (h : Valid S a) (hc : 0 < cost S a) (M : Model S) (t : ℝ) :
    M.prob (fun x => form a (M.s x) ≤ -t) ≤ exp (-t / cost S a) := by
  refine tail M.scheme M.law M.pos (cut_cost S a) (h.on M) hc _ fun x hx => ?_
  rw [observed_eq]
  exact (mem_filter.mp hx).2

theorem Model.prob_ge (M : Model S) {E : M.Ω → Prop} {x : M.Ω} (h : E x) : M.p x ≤ M.prob E :=
  single_le_sum (f := M.p) (fun y _ => M.law.nonneg y) (mem_filter.mpr ⟨mem_univ x, h⟩)

theorem Model.prob_le_one (M : Model S) (E : M.Ω → Prop) : M.prob E ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => M.law.nonneg x).trans_eq
    M.law.total

theorem Model.prob_nonneg (M : Model S) (E : M.Ω → Prop) : 0 ≤ M.prob E :=
  sum_nonneg fun x _ => M.law.nonneg x

theorem Model.p_eq_exp (M : Model S) (x : M.Ω) : M.p x = exp (-M.s x univ) := by
  rw [M.s_univ, neg_neg, Real.exp_log (M.pos x)]

/-- One row whose observed form is as negative as its cost permits. -/
theorem spike_form (S : Schema V) (a : Finset V → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (M : Model S) (x : M.Ω), M.Table ∧
      form a (M.s x) ≤ -(cost S a * T) + weight1 a * slack S ∧
      exp (-(T + slack S)) ≤ M.p x := by
  obtain ⟨U, hU, e⟩ := exists_cost S a
  obtain ⟨M, x, tab, h⟩ := spike ((level_incr hU).smul hT)
  refine ⟨M, x, tab, ?_, ?_⟩
  · have n := (abs_le.mp (form_near (a := a) h)).2
    have f : form a (level S U) = -cost S a := by rw [← e, ← form_level, neg_neg]
    rw [form_smul, f] at n
    linarith
  · rw [M.p_eq_exp, exp_le_exp]
    have u := (abs_le.mp (h univ)).2
    have b : (T • level S U) univ ≤ T := by
      rw [Pi.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_right hT (level_le_one U _)
    linarith

/-- If the test fails, moments over uniform tables are unbounded. -/
theorem moment_unbounded (hl : 0 < l) (h : ¬(Valid S a ∧ l * cost S a ≤ 1)) (L : ℝ) :
    ∃ M : Model S, M.Table ∧ L < M.moment a l := by
  suffices ∀ L, ∃ M : Model S, M.Table ∧ exp L < M.moment a l by
    obtain ⟨M, tab, b⟩ := this L
    exact ⟨M, tab, (lt_of_lt_of_le (lt_add_one L) (add_one_le_exp L)).trans b⟩
  clear L
  intro L
  by_cases v : Valid S a
  · have big : 0 < l * cost S a - 1 := by
      have := not_le.mp fun e => h ⟨v, e⟩
      linarith
    let T := max 0 ((L + slack S + l * (weight1 a * slack S) + 1) / (l * cost S a - 1))
    obtain ⟨M, x, tab, f, p⟩ := spike_form S a (le_max_left 0 _ : 0 ≤ T)
    refine ⟨M, tab, lt_of_lt_of_le ?_ (single_le_sum
      (f := fun x => M.p x * exp (-l * form a (M.s x)))
      (fun y _ => mul_nonneg (M.law.nonneg y) (exp_pos _).le) (mem_univ x))⟩
    have b := (div_le_iff₀ big).mp (le_max_right 0 _ : _ ≤ T)
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right p (exp_pos _).le)
    rw [← exp_add, exp_lt_exp]
    have := mul_le_mul_of_nonneg_left f hl.le
    linarith
  · obtain ⟨M, neg⟩ := not_forall.mp v
    have neg : form a M.H < 0 := not_le.mp neg
    have lim := ((continuous_form a).tendsto _).comp (M.arrange_limit zero_le_one)
    rw [one_smul] at lim
    have ev : ∀ᶠ n : ℕ in atTop, form a ((n : ℝ)⁻¹ • (M.arrange (counts M.p 1 n)).H) <
        form a M.H / 2 := lim.eventually (gt_mem_nhds (by linarith))
    have grow : ∀ᶠ n : ℕ in atTop, L / (l * (-(form a M.H) / 2)) < n :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    obtain ⟨n, h1, h2, h3⟩ := (ev.and (grow.and (eventually_gt_atTop 0))).exists
    have hn : (0 : ℝ) < n := by exact_mod_cast h3
    let N := M.arrange (counts M.p 1 n)
    have reg : N.Regular := M.arrange_regular _
    refine ⟨N, reg.1, ?_⟩
    have const : N.moment a l = exp (-l * form a N.H) := by
      unfold Model.moment
      have e : ∀ x, N.s x = N.H := fun x => funext (reg.s_eq x)
      simp only [e, ← sum_mul, N.law.total, one_mul]
    rw [const, exp_lt_exp]
    rw [form_smul, inv_mul_lt_iff₀ hn] at h1
    rw [div_lt_iff₀ (by nlinarith)] at h2
    have := mul_lt_mul_of_pos_left h1 hl
    change L < -l * form a N.H
    linarith

/-- **Theorem 1**, the moment criterion. -/
theorem one_observation (hl : 0 < l) :
    List.TFAE [Valid S a ∧ l * cost S a ≤ 1,
      ∀ M : Model S, M.moment a l ≤ 1,
      ∀ M : Model S, M.Table → M.moment a l ≤ 1] := by
  tfae_have 1 → 2 := fun h M => moment_le h.1 hl.le h.2 M
  tfae_have 2 → 3 := fun h M _ => h M
  tfae_have 3 → 1 := by
    intro h
    by_contra n
    obtain ⟨M, tab, b⟩ := moment_unbounded hl n 1
    exact absurd (h M tab) (not_le.mpr b)
  tfae_finish

/-- The largest probability of a violation by `t` among uniform tables. -/
def supTables (S : Schema V) (a : Finset V → ℝ) (t : ℝ) : ℝ :=
  sSup {r | ∃ M : Model S, M.Table ∧ r = M.prob fun x => form a (M.s x) ≤ -t}

/-- The largest probability of a violation by `t` among all permitted laws. -/
def supLaws (S : Schema V) (a : Finset V → ℝ) (t : ℝ) : ℝ :=
  sSup {r | ∃ M : Model S, r = M.prob fun x => form a (M.s x) ≤ -t}

/-- **Theorem 1**, the tail bounds (2). -/
theorem tail_bounds (h : Valid S a) (hc : 0 < cost S a) :
    ∃ C > 0, ∀ t > 0, C * exp (-t / cost S a) ≤ supTables S a t ∧
      supTables S a t ≤ supLaws S a t ∧ supLaws S a t ≤ exp (-t / cost S a) := by
  have bd (t : ℝ) : BddAbove {r | ∃ M : Model S, r = M.prob fun x => form a (M.s x) ≤ -t} :=
    ⟨1, by rintro _ ⟨M, rfl⟩; exact M.prob_le_one _⟩
  have sub (t : ℝ) : {r | ∃ M : Model S, M.Table ∧ r = M.prob fun x => form a (M.s x) ≤ -t} ⊆
      {r | ∃ M : Model S, r = M.prob fun x => form a (M.s x) ≤ -t} :=
    fun r ⟨M, _, e⟩ => ⟨M, e⟩
  refine ⟨exp (-(weight1 a * slack S / cost S a + slack S)), exp_pos _, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · have hB : 0 ≤ weight1 a * slack S := mul_nonneg (weight1_nonneg a) (slack_nonneg S)
    obtain ⟨M, x, tab, f, p⟩ := spike_form S a
      (div_nonneg (add_nonneg ht.le hB) hc.le : 0 ≤ (t + weight1 a * slack S) / cost S a)
    rw [mul_div_cancel₀ _ hc.ne'] at f
    refine le_trans ?_ (le_csSup ((bd t).mono (sub t)) ⟨M, tab, rfl⟩)
    refine le_trans ?_ (M.prob_ge (x := x) (by linarith))
    refine le_trans (le_of_eq ?_) p
    rw [← exp_add]
    congr 1
    ring
  · exact csSup_le_csSup (bd t) ⟨_, _, (Model.single_regular S).1, rfl⟩ (sub t)
  · refine csSup_le ⟨_, Model.single S, rfl⟩ ?_
    rintro _ ⟨M, rfl⟩
    exact upper_tail h hc M t

end Deviation
