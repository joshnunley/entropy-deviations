import Joint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! The least exponential cost of a loss profile, its dual over valid
forms of cost at most one, and a finite bound for convex sets of profiles. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Pointwise
open Finset Real Filter Topology
namespace Deviation

variable {V : Type} [Fintype V] {S : Schema V} {v : Finset V → ℝ}

/-- The rates `r` for which `(v, r)` occurs. -/
def rates (S : Schema V) (v : Finset V → ℝ) : Set ℝ :=
  {r | ∃ h ∈ cone S, ∃ d, Incr S d ∧ v = h + d ∧ d univ = r}

/-- The least rate, `+∞` if there is none. -/
def least (S : Schema V) (v : Finset V → ℝ) : EReal := sInf ((fun r : ℝ => (r : EReal)) '' rates S v)

theorem rates_eq (v : Finset V → ℝ) : rates S v = {r | Occurs S v r} :=
  Set.ext fun r => (joint_losses v r).symm

theorem rates_nonneg {r : ℝ} (h : r ∈ rates S v) : 0 ≤ r := by
  obtain ⟨_, _, d, hd, _, rfl⟩ := h
  exact hd.nonneg _

/-- Outside the increasing profiles no decomposition is possible. -/
theorem rates_empty (h : ¬Incr S v) : rates S v = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro r ⟨g, hg, d, hd, rfl, _⟩
  exact h ((cone_incr hg).add hd)

theorem least_top (h : ¬Incr S v) : least S v = ⊤ := by simp [least, rates_empty h]

/-- The feasible entropy parts of an increasing profile form a compact set. -/
theorem parts_compact (v : Finset V → ℝ) : IsCompact {h | h ∈ cone S ∧ Incr S (v - h)} := by
  refine (isCompact_Icc (a := (0 : Finset V → ℝ)) (b := v)).of_isClosed_subset
    ((cone_closed S).inter ((isClosed_incr S).preimage (continuous_const.sub continuous_id))) ?_
  rintro h ⟨hh, hd⟩
  exact ⟨fun A => (cone_incr hh).nonneg A, fun A => sub_nonneg.mp (hd.nonneg A)⟩

/-- Equation (10). -/
theorem least_formula (hv : Incr S v) :
    ∃ m, IsGreatest {x | ∃ h ∈ cone S, Incr S (v - h) ∧ x = h univ} m ∧
      IsLeast (rates S v) (v univ - m) ∧ least S v = ((v univ - m : ℝ) : EReal) := by
  obtain ⟨h, ⟨hh, hd⟩, mx⟩ := (parts_compact (S := S) v).exists_isMaxOn
    ⟨0, cone_zero S, by simpa using hv⟩ (continuous_apply univ).continuousOn
  have G : IsGreatest {x | ∃ h ∈ cone S, Incr S (v - h) ∧ x = h univ} (h univ) := by
    refine ⟨⟨h, hh, hd, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, hgd, rfl⟩
    exact mx ⟨hg, hgd⟩
  have L : IsLeast (rates S v) (v univ - h univ) := by
    refine ⟨⟨h, hh, v - h, hd, by simp, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, d, hdd, rfl, rfl⟩
    have := G.2 ⟨g, hg, by simpa using hdd, rfl⟩
    simp only [Pi.add_apply]
    linarith
  refine ⟨h univ, G, L, le_antisymm (sInf_le ⟨_, L.1, rfl⟩) (le_sInf ?_)⟩
  rintro _ ⟨r, hr, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (L.2 hr)

/-! ### Duality -/

theorem gain_smul (a : Finset V → ℝ) (c : ℝ) (U : Finset (Finset V)) :
    gain S (c • a) U = c * gain S a U := by
  simp [gain, mul_sum]

theorem cost_smul (a : Finset V → ℝ) {c : ℝ} (hc : 0 ≤ c) : cost S (c • a) = c * cost S a := by
  refine le_antisymm (cost_le fun U hU => ?_) ?_
  · rw [gain_smul]
    exact mul_le_mul_of_nonneg_left (gain_le_cost a hU) hc
  · obtain ⟨U, hU, e⟩ := exists_cost S a
    rw [← e, ← gain_smul]
    exact gain_le_cost _ hU

theorem form_smul_left {ι : Type} [Fintype ι] (a u : ι → ℝ) (c : ℝ) :
    form (c • a) u = c * form a u := by
  simp only [form, mul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem Valid.smul {a : Finset V → ℝ} (h : Valid S a) {c : ℝ} (hc : 0 ≤ c) : Valid S (c • a) :=
  fun M => by rw [form_smul_left]; exact mul_nonneg hc (h M)

/-- Every linear functional on profiles is a linear form. -/
theorem functional_form {ι : Type} [Fintype ι] (f : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ a : ι → ℝ, ∀ u, f u = form a u := by
  refine ⟨fun i => f (Pi.single i 1), fun u => ?_⟩
  have h : u = ∑ i, u i • (Pi.single i 1 : ι → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum, form]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem small_compact (S : Schema V) (t : ℝ) : IsCompact {d | Incr S d ∧ d univ ≤ t} := by
  refine (isCompact_Icc (a := (0 : Finset V → ℝ)) (b := fun _ => t)).of_isClosed_subset
    ((isClosed_incr S).inter (isClosed_le (continuous_apply univ) continuous_const)) ?_
  rintro d ⟨hd, ht⟩
  exact ⟨fun A => hd.nonneg A, fun A => (hd.le_top A).trans ht⟩

/-- A profile whose least cost exceeds `t` fails a valid form of cost at
most one by at least `t`. -/
theorem separating_form {t : ℝ} (ht : 0 ≤ t) (h : ∀ r ∈ rates S v, t < r) :
    ∃ a, Valid S a ∧ cost S a ≤ 1 ∧ t ≤ -form a v := by
  let C : Set (Finset V → ℝ) := cone S + {d | Incr S d ∧ d univ ≤ t}
  have cl : IsClosed C := (cone_closed S).add_right_of_isCompact (small_compact S t)
  have cv : Convex ℝ C := (cone_convex S).add fun d hd e he a b ha hb hab => by
    refine ⟨(hd.1.smul ha).add (he.1.smul hb), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ ≤ a * t + b * t := add_le_add (mul_le_mul_of_nonneg_left hd.2 ha)
          (mul_le_mul_of_nonneg_left he.2 hb)
      _ = t := by rw [← add_mul, hab, one_mul]
  have out : v ∉ C := by
    rintro ⟨g, hg, d, ⟨hd, hdt⟩, e⟩
    exact absurd (h _ ⟨g, hg, d, hd, e.symm, rfl⟩) (not_lt.mpr hdt)
  obtain ⟨f, u, lo, hi⟩ := geometric_hahn_banach_point_closed cv cl out
  obtain ⟨a, ha⟩ := functional_form f
  have zeroD : (0 : Finset V → ℝ) ∈ {d | Incr S d ∧ d univ ≤ t} := ⟨incr_zero S, ht⟩
  have valid : Valid S a := by
    refine valid_iff.mpr fun g hg => ?_
    by_contra n
    have neg := not_le.mp n
    have u0 : u < 0 := by simpa using hi _ (Set.add_mem_add (cone_zero S) zeroD)
    have := hi _ (Set.add_mem_add (cone_smul hg (c := u / form a g)
      (div_nonneg_of_nonpos u0.le neg.le)) zeroD)
    rw [add_zero, ha, form_smul, div_mul_cancel₀ _ neg.ne] at this
    exact lt_irrefl _ this
  have key : t * cost S a < -form a v := by
    obtain ⟨⟨d, hd, d1, e⟩, _⟩ := cost_isGreatest S a
    have := hi _ (Set.add_mem_add (cone_zero S) (show t • d ∈ {d | Incr S d ∧ d univ ≤ t} from
      ⟨hd.smul ht, by simpa using mul_le_of_le_one_right ht d1⟩))
    rw [zero_add, ha, form_smul] at this
    rw [ha] at lo
    rw [e]
    linarith
  rcases (cost_nonneg S a).eq_or_lt with z | z
  · rw [← z, mul_zero] at key
    refine ⟨(t / -form a v) • a, valid.smul (div_nonneg ht key.le), ?_, ?_⟩
    · rw [cost_smul _ (div_nonneg ht key.le), ← z, mul_zero]
      exact zero_le_one
    · rw [form_smul_left, ← mul_neg, div_mul_cancel₀ _ key.ne']
  · refine ⟨(cost S a)⁻¹ • a, valid.smul (inv_nonneg.mpr z.le), ?_, ?_⟩
    · rw [cost_smul _ (inv_nonneg.mpr z.le), inv_mul_cancel₀ z.ne']
    · rw [form_smul_left, ← mul_neg, inv_mul_eq_div, le_div_iff₀ z]
      exact key.le

/-- A valid form of cost at most one bounds every rate from below. -/
theorem form_le_rate {a : Finset V → ℝ} (h : Valid S a) (hc : cost S a ≤ 1) {r : ℝ}
    (hr : r ∈ rates S v) : -form a v ≤ r := by
  obtain ⟨g, hg, d, hd, rfl, rfl⟩ := hr
  rw [form_add]
  have := valid_iff.mp h g hg
  have := layers hd a
  have := mul_le_of_le_one_left (hd.nonneg univ) hc
  linarith

theorem valid_zero (S : Schema V) : Valid S 0 := fun M => by simp [form]

theorem cost_zero (S : Schema V) : cost S 0 = 0 := by
  simpa using cost_smul (S := S) 0 (le_refl (0 : ℝ))

/-- Equation (11), the dual formula, valid for every vector. -/
theorem least_dual (v : Finset V → ℝ) :
    least S v = ⨆ a : {a : Finset V → ℝ // Valid S a ∧ cost S a ≤ 1},
      ((-form a.1 v : ℝ) : EReal) := by
  refine le_antisymm (le_of_forall_lt fun c hc => ?_) (iSup_le fun a => le_sInf ?_)
  · obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    refine h1.trans_le ?_
    rcases lt_or_ge t 0 with neg | pos
    · refine le_trans ?_ (le_iSup _ ⟨0, valid_zero S, (cost_zero S).trans_le zero_le_one⟩)
      refine EReal.coe_le_coe_iff.mpr ?_
      simpa [form] using neg.le
    · obtain ⟨a, va, ca, b⟩ := separating_form pos fun r hr => EReal.coe_lt_coe_iff.mp
        (h2.trans_le (sInf_le ⟨r, hr, rfl⟩))
      exact (EReal.coe_le_coe_iff.mpr b).trans (le_iSup (fun a : {a : Finset V → ℝ //
        Valid S a ∧ cost S a ≤ 1} => ((-form a.1 v : ℝ) : EReal)) ⟨a, va, ca⟩)
  · rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (form_le_rate a.2.1 a.2.2 hr)

/-! ### A finite bound for convex sets -/

theorem convex_bound {T : Set (Finset V → ℝ)} (hT : Convex ℝ T) (M : Model S) {r : ℝ}
    (hr : ∀ v ∈ T, (r : EReal) ≤ least S v) : M.prob (fun x => M.s x ∈ T) ≤ exp (-r) := by
  let E := univ.filter fun x => M.s x ∈ T
  rcases E.eq_empty_or_nonempty with e | ne
  · have : M.prob (fun x => M.s x ∈ T) = 0 := by
      change ∑ x ∈ E, _ = 0
      rw [e, sum_empty]
    rw [this]
    exact (exp_pos _).le
  have hq := event_law M.law E (M.mass_pos ne)
  obtain ⟨N, _, d, hd, top, split⟩ := event_split M ne
  have mean : (N.H + d) ∈ T := by
    have e : N.H + d = ∑ x ∈ E, restrictLaw M.p E x • M.s x := by
      funext A
      rw [Pi.add_apply, ← split, Finset.sum_apply, expect]
      refine (sum_subset (subset_univ E) fun x _ hx => ?_).symm
      have z : restrictLaw M.p E x = 0 := if_neg hx
      change restrictLaw M.p E x * M.s x A = 0
      rw [z, zero_mul]
    rw [e]
    refine hT.sum_mem (fun x _ => hq.nonneg x) ?_ fun x hx => (mem_filter.mp hx).2
    rw [← hq.total]
    exact sum_subset (subset_univ E) fun x _ hx => if_neg hx
  have b := (hr _ mean).trans (sInf_le ⟨_, ⟨N.H, H_mem N, d, hd, rfl, rfl⟩, rfl⟩)
  rw [EReal.coe_le_coe_iff, top] at b
  change M.mass E ≤ _
  rw [← Real.log_le_iff_le_exp (M.mass_pos ne)]
  linarith

theorem least_nonneg (v : Finset V → ℝ) : 0 ≤ least S v := by
  refine le_sInf ?_
  rintro _ ⟨r, hr, rfl⟩
  exact EReal.coe_nonneg.mpr (rates_nonneg hr)

/-- Equation (12). -/
theorem convex_probability {T : Set (Finset V → ℝ)} (hT : Convex ℝ T) (M : Model S) :
    ENNReal.ofReal (M.prob fun x => M.s x ∈ T) ≤ EReal.exp (-⨅ v ∈ T, least S v) := by
  have nn : 0 ≤ ⨅ v ∈ T, least S v := le_iInf₂ fun v _ => least_nonneg v
  have use {r : ℝ} (h : (r : EReal) ≤ ⨅ v ∈ T, least S v) :
      M.prob (fun x => M.s x ∈ T) ≤ exp (-r) :=
    convex_bound hT M fun v hv => h.trans (iInf₂_le v hv)
  rcases eq_or_ne (⨅ v ∈ T, least S v) ⊤ with e | e
  · have z : M.prob (fun x => M.s x ∈ T) ≤ 0 := by
      refine ge_of_tendsto (Real.tendsto_exp_neg_atTop_nhds_zero) (Eventually.of_forall fun r => ?_)
      exact use (e ▸ le_top)
    rw [ENNReal.ofReal_of_nonpos z]
    exact bot_le
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) = ⨅ v ∈ T, least S v :=
      ⟨_, EReal.coe_toReal e (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero nn))⟩
    rw [← hr, ← EReal.coe_neg, EReal.exp_coe]
    exact ENNReal.ofReal_le_ofReal (use hr.le)

end Deviation
