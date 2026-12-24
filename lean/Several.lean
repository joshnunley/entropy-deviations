import Least
import Mixture

/-! Theorem 4: several forms failing at once. The least cost of a valid
convex combination equals a supremum over loss profiles and is the exact
moment threshold and tail rate, already for uniform tables. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Deviation

variable {V : Type} [Fintype V] {S : Schema V}
variable {J : Type} [Fintype J] [Nonempty J] {F : J → Finset V → ℝ} {l t : ℝ}

/-- The maximum of the observed forms at one observation. -/
def Model.top (M : Model S) (F : J → Finset V → ℝ) (x : M.Ω) : ℝ :=
  univ.sup' univ_nonempty fun j => form (F j) (M.s x)

/-- The moment of the maximum. -/
def Model.topMoment (M : Model S) (F : J → Finset V → ℝ) (l : ℝ) : ℝ :=
  ∑ x, M.p x * exp (-l * M.top F x)

/-- On every profile some form is nonnegative. -/
def MaxValid (S : Schema V) (F : J → Finset V → ℝ) : Prop :=
  ∀ h ∈ cone S, ∃ j, 0 ≤ form (F j) h

theorem maxValid_sup : MaxValid S F ↔
    ∀ h ∈ cone S, 0 ≤ univ.sup' univ_nonempty fun j => form (F j) h := by
  simp only [MaxValid, le_sup'_iff, mem_univ, true_and]

/-- It suffices to check finite laws. -/
theorem maxValid_iff : MaxValid S F ↔ ∀ M : Model S, ∃ j, 0 ≤ form (F j) M.H := by
  refine ⟨fun h M => h _ (H_mem M), fun h => ?_⟩
  have cl : IsClosed {g : Finset V → ℝ | ∃ j, 0 ≤ form (F j) g} := by
    have e : {g : Finset V → ℝ | ∃ j, 0 ≤ form (F j) g} = ⋃ j, {g | 0 ≤ form (F j) g} := by
      ext g
      simp
    rw [e]
    exact isClosed_iUnion_of_finite fun j => isClosed_le continuous_const (continuous_form _)
  refine closure_minimal ?_ cl
  rintro _ ⟨M, c, hc, rfl⟩
  obtain ⟨j, hj⟩ := h M
  exact ⟨j, by rw [form_smul]; exact mul_nonneg hc.le hj⟩

/-- The guaranteed common violation of a profile. -/
def common (F : J → Finset V → ℝ) (v : Finset V → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun j => -form (F j) v

/-- Costs of the valid convex combinations. -/
def mixtures (S : Schema V) (F : J → Finset V → ℝ) : Set ℝ :=
  {c | ∃ w : J → ℝ, Law w ∧ Valid S (blend w F) ∧ c = cost S (blend w F)}

/-- Common violations of the admissible loss profiles. -/
def violations (S : Schema V) (F : J → Finset V → ℝ) : Set ℝ :=
  {c | ∃ h ∈ cone S, ∃ d, Incr S d ∧ d univ ≤ 1 ∧ c = common F (h + d)}

/-- The least cost `c_*`. -/
def price (S : Schema V) (F : J → Finset V → ℝ) : ℝ := sInf (mixtures S F)

theorem common_le_mean {w : J → ℝ} (hw : Law w) (v : Finset V → ℝ) :
    common F v ≤ -form (blend w F) v := by
  rw [form_blend, ← sum_neg_distrib]
  calc common F v = ∑ j, w j * common F v := by rw [← sum_mul, hw.total, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ j)) (hw.nonneg j)

theorem violation_le_mixture {c r : ℝ} (hc : c ∈ mixtures S F) (hr : r ∈ violations S F) :
    r ≤ c := by
  obtain ⟨w, hw, val, rfl⟩ := hc
  obtain ⟨h, hh, d, hd, d1, rfl⟩ := hr
  refine (common_le_mean hw _).trans ?_
  rw [form_add]
  have := valid_iff.mp val h hh
  have := (cost_isGreatest S (blend w F)).2 ⟨d, hd, d1, rfl⟩
  linarith

theorem violations_zero (S : Schema V) (F : J → Finset V → ℝ) : (0 : ℝ) ∈ violations S F := by
  refine ⟨0, cone_zero S, 0, incr_zero S, by simp, ?_⟩
  simp [common, form]

theorem violations_bdd (h : MaxValid S F) : BddAbove (violations S F) := by
  refine ⟨∑ j, cost S (F j), ?_⟩
  rintro _ ⟨g, hg, d, hd, d1, rfl⟩
  obtain ⟨j, hj⟩ := h g hg
  refine (inf'_le _ (mem_univ j)).trans ?_
  have a := (cost_isGreatest S (F j)).2 ⟨d, hd, d1, rfl⟩
  have b := single_le_sum (f := fun j => cost S (F j)) (fun j _ => cost_nonneg S (F j))
    (mem_univ j)
  rw [form_add]
  linarith

/-- Separation gives a valid combination whose cost is at most the supremum. -/
theorem exists_mixture (h : MaxValid S F) :
    ∃ w : J → ℝ, Law w ∧ Valid S (blend w F) ∧ cost S (blend w F) ≤ sSup (violations S F) := by
  set a := sSup (violations S F) with ha
  let C : Set (J → ℝ) :=
    {u | ∃ g ∈ cone S, ∃ d, Incr S d ∧ d univ ≤ 1 ∧ ∀ j, u j = -form (F j) (g + d)}
  let O : Set (J → ℝ) := {u | ∀ j, a < u j}
  have cC : Convex ℝ C := by
    rintro u ⟨g, hg, d, hd, d1, e⟩ u' ⟨g', hg', d', hd', d1', e'⟩ x y hx hy hxy
    refine ⟨x • g + y • g', cone_convex S hg hg' hx hy hxy, x • d + y • d',
      (hd.smul hx).add (hd'.smul hy), ?_, fun j => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc _ ≤ x * 1 + y * 1 := add_le_add (mul_le_mul_of_nonneg_left d1 hx)
            (mul_le_mul_of_nonneg_left d1' hy)
        _ = 1 := by linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, e', form_add, form_smul]
      ring
  have cO : Convex ℝ O := by
    intro u hu u' hu' x y hx hy hxy j
    have e : a = x * a + y * a := by rw [← add_mul, hxy, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e]
    rcases hx.eq_or_lt with z | z
    · have hy1 : y = 1 := by linarith
      simp only [← z, hy1, zero_mul, one_mul, zero_add]
      exact hu' j
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu j) z)
        (mul_le_mul_of_nonneg_left (hu' j).le hy)
  have oO : IsOpen O := by
    have e : O = ⋂ j, {u : J → ℝ | a < u j} := by ext u; simp [O]
    rw [e]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have dis : Disjoint O C := by
    rw [Set.disjoint_left]
    rintro u hu ⟨g, hg, d, hd, d1, e⟩
    have le : common F (g + d) ≤ a := le_csSup (violations_bdd h) ⟨g, hg, d, hd, d1, rfl⟩
    obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty fun j => -form (F j) (g + d)
    have := hu j
    rw [e, ← hj] at this
    exact absurd le (not_le.mpr this)
  obtain ⟨f, u, lo, hi⟩ := geometric_hahn_banach_open cO oO cC dis
  obtain ⟨b, hb⟩ := functional_form f
  have base (x : ℝ) (hx : 0 < x) (j : J) (y : ℝ) (hy : 0 ≤ y) :
      (a + x) * ∑ i, b i + y * b j < u := by
    have mem : (fun i => a + x + if i = j then y else 0) ∈ O := by
      intro i
      dsimp only
      split <;> linarith
    have := lo _ mem
    rw [hb, form] at this
    refine lt_of_eq_of_lt ?_ this
    have e : ∀ i, b i * (a + x + if i = j then y else 0) =
        b i * (a + x) + if i = j then b j * y else 0 := by
      intro i
      by_cases h : i = j
      · simp [h, mul_add]
      · simp [h]
    simp only [e, sum_add_distrib, ← sum_mul, sum_ite_eq', mem_univ, if_true]
    ring
  have neg (j : J) : b j ≤ 0 := by
    by_contra n
    have pos := not_le.mp n
    have := base 1 one_pos j (|u - (a + 1) * ∑ i, b i| / b j) (by positivity)
    rw [div_mul_cancel₀ _ pos.ne'] at this
    linarith [le_abs_self (u - (a + 1) * ∑ i, b i)]
  have c0 : (0 : J → ℝ) ∈ C :=
    ⟨0, cone_zero S, 0, incr_zero S, by simp, fun j => by simp [form]⟩
  have u0 : u ≤ 0 := by simpa using hi 0 c0
  obtain ⟨j0⟩ := ‹Nonempty J›
  have tot : ∑ i, b i < 0 := by
    refine lt_of_le_of_ne (sum_nonpos fun i _ => neg i) fun z => ?_
    have := base 1 one_pos j0 0 le_rfl
    rw [z] at this
    linarith
  let W := -∑ i, b i
  have hW : 0 < W := neg_pos.mpr tot
  let w : J → ℝ := fun j => -b j / W
  have hw : Law w := by
    refine ⟨fun j => div_nonneg (neg_nonneg.mpr (neg j)) hW.le, ?_⟩
    simp only [w, ← sum_div, sum_neg_distrib]
    exact div_self hW.ne'
  have main (g : Finset V → ℝ) (hg : g ∈ cone S) (d : Finset V → ℝ) (hd : Incr S d)
      (d1 : d univ ≤ 1) : -form (blend w F) (g + d) ≤ a := by
    refine le_of_forall_pos_le_add fun x hx => ?_
    have p := hi (fun j => -form (F j) (g + d)) ⟨g, hg, d, hd, d1, fun _ => rfl⟩
    have q := base x hx j0 0 le_rfl
    rw [zero_mul, add_zero] at q
    rw [hb] at p
    have e : -form (blend w F) (g + d) * W = -form b fun j => -form (F j) (g + d) := by
      rw [form_blend]
      simp only [w, form, neg_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      field_simp
    have r : -form (blend w F) (g + d) * W ≤ (a + x) * W := by
      rw [e]
      have : (a + x) * W = -((a + x) * ∑ i, b i) := by simp [W]
      rw [this]
      linarith
    exact le_of_mul_le_mul_right r hW
  refine ⟨w, hw, valid_iff.mpr fun g hg => ?_, ?_⟩
  · by_contra n
    have pos : 0 < -form (blend w F) g := neg_pos.mpr (not_le.mp n)
    have := main (((a ^ 2 + 1 + a) / -form (blend w F) g) • g)
      (cone_smul hg (div_nonneg (by nlinarith [sq_nonneg (a + 1), sq_nonneg a]) pos.le)) 0
      (incr_zero S) (by simp)
    rw [add_zero, form_smul, ← mul_neg, div_mul_cancel₀ _ pos.ne'] at this
    nlinarith [sq_nonneg a]
  · obtain ⟨⟨d, hd, d1, e⟩, _⟩ := cost_isGreatest S (blend w F)
    rw [e]
    simpa using main 0 (cone_zero S) d hd d1

/-- **Theorem 4**, equation (14): the minimum exists and equals the supremum. -/
theorem price_formula (h : MaxValid S F) :
    IsLeast (mixtures S F) (price S F) ∧ IsLUB (violations S F) (price S F) := by
  obtain ⟨w, hw, val, le⟩ := exists_mixture h
  have ne : (violations S F).Nonempty := ⟨0, violations_zero S F⟩
  have mem : cost S (blend w F) ∈ mixtures S F := ⟨w, hw, val, rfl⟩
  have e : cost S (blend w F) = sSup (violations S F) :=
    le.antisymm (csSup_le ne fun r hr => violation_le_mixture mem hr)
  have L : IsLeast (mixtures S F) (cost S (blend w F)) :=
    ⟨mem, fun c hc => e ▸ csSup_le ne fun r hr => violation_le_mixture hc hr⟩
  have p : price S F = cost S (blend w F) := L.csInf_eq
  rw [p]
  exact ⟨L, e ▸ isLUB_csSup ne (violations_bdd h)⟩

theorem price_nonneg (h : MaxValid S F) : 0 ≤ price S F :=
  (price_formula h).2.1 (violations_zero S F)

theorem mean_le_top {w : J → ℝ} (hw : Law w) (M : Model S) (x : M.Ω) :
    form (blend w F) (M.s x) ≤ M.top F x := by
  rw [form_blend]
  calc _ ≤ ∑ j, w j * M.top F x := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (le_sup' (fun j => form (F j) (M.s x)) (mem_univ j)) (hw.nonneg j)
    _ = _ := by rw [← sum_mul, hw.total, one_mul]

theorem topMoment_le (h : MaxValid S F) (hl : 0 ≤ l) (rate : l * price S F ≤ 1) (M : Model S) :
    M.topMoment F l ≤ 1 := by
  obtain ⟨w, hw, val, e⟩ := (price_formula h).1.1
  rw [e] at rate
  refine le_trans (sum_le_sum fun x _ => ?_) (moment_le val hl rate M)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (mean_le_top hw M x) (neg_nonpos.mpr hl))) (M.law.nonneg x)

theorem top_nonneg_of_price_zero (h : MaxValid S F) (z : price S F = 0) (M : Model S) (x : M.Ω) :
    0 ≤ M.top F x := by
  obtain ⟨w, hw, _, e⟩ := (price_formula h).1.1
  exact (nonneg_of_cost_zero (e.symm.trans z) M x).trans (mean_le_top hw M x)

theorem top_tail (h : MaxValid S F) (hc : 0 < price S F) (M : Model S) (t : ℝ) :
    M.prob (fun x => M.top F x ≤ -t) ≤ exp (-t / price S F) := by
  obtain ⟨w, hw, val, e⟩ := (price_formula h).1.1
  refine le_trans ?_ (e ▸ upper_tail val (e ▸ hc) M t)
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => M.law.nonneg x
  exact mem_filter.mpr ⟨mem_univ x, (mean_le_top hw M x).trans (mem_filter.mp hx).2⟩

/-- Uniform tables with large common violations. -/
theorem common_violation (h : MaxValid S F) {b : ℝ} (hb : b < price S F) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∃ M : Model S, M.Table ∧
      exp (-(n * (1 + e))) ≤ M.prob (fun x => M.top F x ≤ -(n * b)) := by
  obtain ⟨_, ⟨g, hg, d, hd, d1, rfl⟩, lt⟩ :=
    (lt_isLUB_iff (price_formula h).2).mp hb
  obtain ⟨P, E, tab, ne, rate, unif, _⟩ := realize hg hd
  let B := ∑ j, weight1 (F j) + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => weight1_nonneg _) one_pos
  have gap : 0 < common F (g + d) - b := sub_pos.mpr lt
  filter_upwards [unif _ (div_pos gap hB), rate.eventually (gt_mem_nhds
    (show d univ < 1 + e by linarith)), eventually_gt_atTop 0] with n h1 h2 h3
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  refine ⟨P n, tab n, ?_⟩
  have sub : (P n).mass (E n) ≤ (P n).prob fun x => (P n).top F x ≤ -(n * b) := by
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => (P n).law.nonneg x
    refine mem_filter.mpr ⟨mem_univ x, sup'_le _ _ fun j _ => ?_⟩
    have near := form_near (a := F j) (e := (common F (g + d) - b) / B)
      ((pi_norm_le_iff_of_nonneg (div_pos gap hB).le).mp (h1 x hx))
    rw [form_smul] at near
    have w : weight1 (F j) * ((common F (g + d) - b) / B) ≤ common F (g + d) - b := by
      rw [mul_div_assoc', div_le_iff₀ hB, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ gap.le
      have := single_le_sum (f := fun j => weight1 (F j)) (fun j _ => weight1_nonneg _)
        (mem_univ j)
      simp only [B]
      linarith
    have c : common F (g + d) ≤ -form (F j) (g + d) := inf'_le _ (mem_univ j)
    have : (n : ℝ)⁻¹ * form (F j) ((P n).s x) ≤ -b := by linarith [(abs_le.mp near).2]
    rw [inv_mul_le_iff₀ hn] at this
    linarith
  refine le_trans ?_ sub
  rw [← Real.le_log_iff_exp_le ((P n).mass_pos (ne n))]
  rw [div_lt_iff₀ hn] at h2
  linarith

theorem topMoment_ge (M : Model S) {b : ℝ} (hl : 0 < l) :
    M.prob (fun x => M.top F x ≤ -b) * exp (l * b) ≤ M.topMoment F l := by
  unfold Model.prob Model.topMoment
  rw [sum_mul]
  refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) fun x _ _ => mul_nonneg (M.law.nonneg x) (exp_pos _).le)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (M.law.nonneg x)
  have := mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 hl.le
  linarith

/-- Above the threshold the moments over uniform tables are unbounded. -/
theorem topMoment_unbounded (h : MaxValid S F) (hl : 0 < l) (rate : 1 < l * price S F) (L : ℝ) :
    ∃ M : Model S, M.Table ∧ L < M.topMoment F l := by
  obtain ⟨b, h1, h2⟩ := exists_between ((inv_lt_iff_one_lt_mul₀ hl).mpr (by rwa [mul_comm] at rate))
  have h1' : 0 < l * b - 1 := by
    have := (inv_lt_iff_one_lt_mul₀ hl).mp h1
    rw [mul_comm] at this
    linarith
  have grow : ∀ᶠ n : ℕ in atTop, L / ((l * b - 1) / 2) < n :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨n, ⟨M, tab, p⟩, big⟩ := ((common_violation h h2 (half_pos h1')).and grow).exists
  refine ⟨M, tab, ?_⟩
  refine lt_of_lt_of_le ?_ (topMoment_ge (b := n * b) M hl)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right p (exp_pos _).le)
  rw [← exp_add]
  refine lt_of_lt_of_le (lt_add_one L) (le_trans ?_ (add_one_le_exp _))
  rw [div_lt_iff₀ (half_pos h1')] at big
  have : -(n * (1 + (l * b - 1) / 2)) + l * (n * b) = n * ((l * b - 1) / 2) := by ring
  rw [this]
  linarith

/-- **Theorem 4**, the moment criterion. -/
theorem several_observation (h : MaxValid S F) (hl : 0 < l) :
    List.TFAE [l * price S F ≤ 1, ∀ M : Model S, M.topMoment F l ≤ 1,
      ∀ M : Model S, M.Table → M.topMoment F l ≤ 1] := by
  tfae_have 1 → 2 := fun r M => topMoment_le h hl.le r M
  tfae_have 2 → 3 := fun h M _ => h M
  tfae_have 3 → 1 := by
    intro b
    by_contra n
    obtain ⟨M, tab, c⟩ := topMoment_unbounded h hl (not_le.mp n) 1
    exact absurd (b M tab) (not_le.mpr c)
  tfae_finish

/-- Largest probability, over uniform tables, that all forms fail by `t`. -/
def topTables (S : Schema V) (F : J → Finset V → ℝ) (t : ℝ) : ℝ :=
  sSup {r | ∃ M : Model S, M.Table ∧ r = M.prob fun x => M.top F x ≤ -t}

/-- The same over all permitted laws. -/
def topLaws (S : Schema V) (F : J → Finset V → ℝ) (t : ℝ) : ℝ :=
  sSup {r | ∃ M : Model S, r = M.prob fun x => M.top F x ≤ -t}

theorem topLaws_bdd (t : ℝ) :
    BddAbove {r | ∃ M : Model S, r = M.prob fun x => M.top F x ≤ -t} :=
  ⟨1, by rintro _ ⟨M, rfl⟩; exact M.prob_le_one _⟩

theorem tables_subset (t : ℝ) :
    {r | ∃ M : Model S, M.Table ∧ r = M.prob fun x => M.top F x ≤ -t} ⊆
      {r | ∃ M : Model S, r = M.prob fun x => M.top F x ≤ -t} := by
  rintro _ ⟨M, _, e⟩
  exact ⟨M, e⟩

theorem topTables_le_laws (t : ℝ) : topTables S F t ≤ topLaws S F t :=
  csSup_le_csSup (topLaws_bdd t) ⟨_, _, (Model.single_regular S).1, rfl⟩
    (tables_subset t)

theorem le_topTables {M : Model S} (h : M.Table) (t : ℝ) :
    M.prob (fun x => M.top F x ≤ -t) ≤ topTables S F t :=
  le_csSup ((topLaws_bdd t).mono (tables_subset t)) ⟨M, h, rfl⟩

theorem topLaws_le (h : MaxValid S F) (hc : 0 < price S F) (t : ℝ) :
    topLaws S F t ≤ exp (-t / price S F) := by
  refine csSup_le ⟨_, Model.single S, rfl⟩ ?_
  rintro _ ⟨M, rfl⟩
  exact top_tail h hc M t

/-- **Theorem 4**, the exact tail rate for all laws and for uniform tables. -/
theorem several_rate (h : MaxValid S F) (hc : 0 < price S F) :
    Tendsto (fun t => 1 / t * log (topLaws S F t)) atTop (𝓝 (-(1 / price S F))) ∧
      Tendsto (fun t => 1 / t * log (topTables S F t)) atTop (𝓝 (-(1 / price S F))) := by
  have low : ∀ y < -(1 / price S F), ∀ᶠ t : ℝ in atTop,
      0 < topTables S F t ∧ y < 1 / t * log (topTables S F t) := by
    intro y hy
    have y0 : 0 < -y := by have := one_div_pos.mpr hc; linarith
    have q : 1 / -y < price S F := by
      rw [one_div_lt y0 hc]
      linarith
    obtain ⟨b, b1, b2⟩ := exists_between q
    have hb : 0 < b := (one_div_pos.mpr y0).trans b1
    have k : 1 / b < -y := by rwa [one_div_lt hb y0]
    have k' : 1 < -y * b := by rwa [div_lt_iff₀ hb] at k
    obtain ⟨e, e0, e1⟩ : ∃ e > 0, (1 + e) / b < -y :=
      ⟨(-y * b - 1) / 2, by linarith, by rw [div_lt_iff₀ hb]; linarith⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (common_violation h b2 e0)
    have lim : Tendsto (fun t : ℝ => (1 + e) / b + (1 + e) * (1 / t)) atTop
        (𝓝 ((1 + e) / b + (1 + e) * 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
      exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).congr fun t => (one_div t).symm
    rw [mul_zero, add_zero] at lim
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (N * b),
      lim.eventually (gt_mem_nhds e1)] with t t0 tN tl
    have ge : N ≤ ⌈t / b⌉₊ := by
      have : (N : ℝ) ≤ t / b := (le_div_iff₀ hb).mpr tN
      exact_mod_cast this.trans (Nat.le_ceil _)
    obtain ⟨M, tab, p⟩ := hN _ ge
    have up : (⌈t / b⌉₊ : ℝ) < t / b + 1 := Nat.ceil_lt_add_one (div_pos t0 hb).le
    have lo : t ≤ ⌈t / b⌉₊ * b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
    have mono : M.prob (fun x => M.top F x ≤ -(⌈t / b⌉₊ * b)) ≤ M.prob fun x => M.top F x ≤ -t :=
      sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.mpr
        ⟨mem_univ x, (mem_filter.mp hx).2.trans (neg_le_neg lo)⟩) fun x _ _ => M.law.nonneg x
    have big := p.trans (mono.trans (le_topTables tab t))
    have pos := (exp_pos _).trans_le big
    refine ⟨pos, ?_⟩
    have lg := (Real.le_log_iff_exp_le pos).mpr big
    rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ t0]
    refine lt_of_lt_of_le ?_ lg
    have : (⌈t / b⌉₊ : ℝ) * (1 + e) < (t / b + 1) * (1 + e) :=
      mul_lt_mul_of_pos_right up (by linarith)
    have e3 : (t / b + 1) * (1 + e) = ((1 + e) / b + (1 + e) * (1 / t)) * t := by field_simp
    have := mul_lt_mul_of_pos_right tl t0
    linarith
  have high : ∀ t > 0, 0 < topLaws S F t → 1 / t * log (topLaws S F t) ≤ -(1 / price S F) := by
    intro t t0 pos
    have := Real.log_le_log pos (topLaws_le h hc t)
    rw [Real.log_exp] at this
    have := mul_le_mul_of_nonneg_left this (one_div_pos.mpr t0).le
    refine this.trans (le_of_eq ?_)
    field_simp
  constructor
  · refine tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
    · filter_upwards [low y hy, eventually_gt_atTop 0] with t ⟨p, q⟩ t0
      exact q.trans_le (mul_le_mul_of_nonneg_left (Real.log_le_log p (topTables_le_laws t))
        (one_div_pos.mpr t0).le)
    · filter_upwards [low (-(1 / price S F) - 1) (by linarith), eventually_gt_atTop 0]
        with t ⟨p, _⟩ t0
      exact (high t t0 (p.trans_le (topTables_le_laws t))).trans_lt hy
  · refine tendsto_order.mpr ⟨fun y hy => (low y hy).mono fun _ h => h.2, fun y hy => ?_⟩
    filter_upwards [low (-(1 / price S F) - 1) (by linarith), eventually_gt_atTop 0]
      with t ⟨p, _⟩ t0
    refine lt_of_le_of_lt ?_ hy
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log p (topTables_le_laws t))
      (one_div_pos.mpr t0).le).trans (high t t0 (p.trans_le (topTables_le_laws t)))

/-! ### Failure of the max inequality -/

/-- If the max inequality fails, regular tables have all tests negative on
every row by a margin growing linearly. -/
theorem max_failure (h : ¬MaxValid S F) : ∃ e > 0, ∃ T : ℕ → Model S, (∀ n, (T n).Regular) ∧
    ∀ᶠ n : ℕ in atTop, ∀ x j, form (F j) ((T n).s x) ≤ -(e * n) := by
  simp only [MaxValid, not_forall, not_exists, not_le] at h
  obtain ⟨g, hg, neg⟩ := h
  obtain ⟨T, reg, lim⟩ := regular_sequence hg
  have pos : 0 < common F g := (lt_inf'_iff _).mpr fun j _ => neg_pos.mpr (neg j)
  refine ⟨common F g / 2, half_pos pos, T, reg, ?_⟩
  have ev : ∀ᶠ n : ℕ in atTop, ∀ j, form (F j) ((n : ℝ)⁻¹ • (T n).H) < -(common F g / 2) := by
    refine eventually_all.mpr fun j => ?_
    refine (((continuous_form (F j)).tendsto g).comp lim).eventually (gt_mem_nhds ?_)
    have : common F g ≤ -form (F j) g := inf'_le _ (mem_univ j)
    linarith
  filter_upwards [ev, eventually_gt_atTop 0] with n hn n0 x j
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have e : (T n).s x = (T n).H := funext ((reg n).s_eq x)
  have := hn j
  rw [form_smul, inv_mul_lt_iff₀ n0'] at this
  rw [e]
  linarith

/-- Then no positive moment parameter works. -/
theorem max_failure_moment (h : ¬MaxValid S F) (hl : 0 < l) (L : ℝ) :
    ∃ M : Model S, M.Table ∧ L < M.topMoment F l := by
  obtain ⟨e, he, T, reg, ev⟩ := max_failure h
  have grow : ∀ᶠ n : ℕ in atTop, L / (l * e) < n :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨n, h1, h2⟩ := (ev.and grow).exists
  refine ⟨T n, (reg n).1, lt_of_lt_of_le ?_ (topMoment_ge (T n) (b := e * n) hl)⟩
  have all : (T n).prob (fun x => (T n).top F x ≤ -(e * n)) = 1 := by
    have : ∀ x ∈ univ, (T n).top F x ≤ -(e * n) := fun x _ => sup'_le _ _ fun j _ => h1 x j
    unfold Model.prob
    rw [filter_true_of_mem this, (T n).law.total]
  rw [all, one_mul]
  rw [div_lt_iff₀ (mul_pos hl he)] at h2
  refine lt_of_lt_of_le (lt_add_one L) (le_trans ?_ (add_one_le_exp _))
  linarith

end Deviation
