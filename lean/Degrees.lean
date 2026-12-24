import Union
import Joint
import Signed
import Shannon
import Powers

/-! Degree profiles: the possible exponential rates of an event, its local
projected degrees and the global degree statistics of one table, together
with the test for signed inequalities with constant one. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ENNReal
open Finset Real Filter Topology
namespace Deviation

variable {V : Type} [Fintype V] {S : Schema V}

/-! ### Realization -/

theorem Model.recode_regular {S' : Schema V} {M : Model S'} (reg : M.Regular) (h : S ⊆ S')
    {β : Type} (r : M.Ω → V → β) (hr : ∀ v x y, r x v = r y v ↔ M.row x v = M.row y v) :
    (M.recode h r hr).Regular := by
  refine ⟨reg.1, fun A x y => ?_⟩
  have k (u v : M.Ω) : (M.recode h r hr).key A u = (M.recode h r hr).key A v ↔
      M.key A u = M.key A v :=
    ((M.recode h r hr).key_eq).trans (Iff.trans (forall₂_congr fun c _ => hr c u v) M.key_eq.symm)
  exact (mass_congr k _ x).trans ((reg.2 A x y).trans (mass_congr k _ y).symm)

/-- A quantity within a constant of a sequence has the same rate. -/
theorem near_rate {a : ℕ → ℝ} {c : ℝ} (κ : ℝ)
    (ha : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * a n) atTop (𝓝 c)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t, a n ≤ t → t ≤ κ + a n → |(n : ℝ)⁻¹ * t - c| ≤ ε := by
  filter_upwards [Metric.tendsto_nhds.mp ha (ε / 2) (half_pos he),
    Metric.tendsto_nhds.mp (const_div_limit κ) (ε / 2) (half_pos he)] with n h1 h2 t l u
  rw [Real.dist_eq, abs_lt] at h1 h2
  have i : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have l' := mul_le_mul_of_nonneg_left l i
  have u' := mul_le_mul_of_nonneg_left u i
  rw [mul_add, ← div_eq_inv_mul κ] at u'
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- One sequence of tables has all local and global rates of a joint
profile, for every pair of column sets and every order simultaneously. -/
theorem realize_degrees {K : Type} [Fintype K] {C : K → Finset V} (hC : ∀ k, Closed S (C k))
    {h : Finset (Option K × V) → ℝ} (hh : h ∈ coupled S C) :
    ∃ (R : ℕ → Model S) (E : ∀ n, Finset (R n).Ω), (∀ n, (R n).Table) ∧ (∀ n, (E n).Nonempty) ∧
      (∀ᶠ n : ℕ in atTop, log (Fintype.card (R n).Ω) ≤ (h univ + 1) * n) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log ((E n).card)) atTop (𝓝 (h (strip none univ))) ∧
      (∀ A B, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n,
        |(n : ℝ)⁻¹ * (R n).degLog A B x - localRate C h A B| ≤ ε) ∧
      ∀ A B p, p ≠ 0 → Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log ((R n).stat A B p)) atTop
        (𝓝 (globalRate h A B p)) := by
  rw [coupled_eq] at hh
  obtain ⟨T, reg, lim⟩ := regular_sequence hh
  let N : ℕ → Model (rowwise S K) := fun n => align (T n)
  have m (n : ℕ) : Meets C (N n) := align_meets (T n)
  have rN (n : ℕ) : (N n).Regular := Model.recode_regular (reg n) _ _ _
  have l2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (N n).H) atTop (𝓝 h) :=
    lim.congr fun n => by rw [show (N n).H = (T n).H from align_H (T n)]
  have i (n : ℕ) : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  let κ := log (Fintype.card (Option K))
  refine ⟨fun n => merge (N n) (m n) hC, fun n => rootRows (N n) (m n) hC,
    fun n => merge_table _ _ _, fun n => rootRows_nonempty _ _ _, ?_, ?_, fun A B ε he => ?_,
    fun A B p h0 => ?_⟩
  · have a : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (N n).H univ) atTop (𝓝 (h univ)) :=
      tendsto_pi_nhds.mp l2 univ
    filter_upwards [near_rate κ a one_pos, eventually_gt_atTop 0] with n hn pos
    have pos' : (0 : ℝ) < n := by exact_mod_cast pos
    have b := (abs_le.mp (hn (κ + (N n).H univ) (by
      have : 0 ≤ κ := Real.log_natCast_nonneg _
      linarith) le_rfl)).2
    have c := merge_size (m n) hC (rN n)
    rw [sub_le_iff_le_add, inv_mul_le_iff₀ pos'] at b
    exact c.trans (b.trans (le_of_eq (by ring)))
  · refine (tendsto_pi_nhds.mp l2 (strip none univ)).congr fun n => ?_
    rw [merge_root (m n) hC (rN n)]
    rfl
  · have a : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * localRate C (N n).H A B) atTop
        (𝓝 (localRate C h A B)) :=
      (((localRate_continuous C A B).tendsto h).comp l2).congr fun n =>
        localRate_smul C (i n) _ A B
    filter_upwards [near_rate κ a he] with n hn x hx
    have b := merge_local (m n) hC (rN n) hx A B
    exact hn _ b.1 b.2
  · have a : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * globalRate (N n).H A B p) atTop
        (𝓝 (globalRate h A B p)) :=
      (((globalRate_continuous A B p).tendsto h).comp l2).congr fun n =>
        globalRate_smul (i n) _ A B p
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [near_rate ((1 + (p⁻¹).toReal) * κ) a (half_pos he)] with n hn
    have b := merge_global (m n) hC (rN n) A B h0
    exact (hn _ b.1 b.2).trans_lt (half_lt_self he)

/-! ### Degree profiles -/

section profiles
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- The data (17) are limits along tables with an exponential size bound:
the size of a nonempty event, local degrees uniformly on the event, global
statistics, and upper budgets for the limits superior of further ones. -/
def Realizes (S : Schema V) (l : I → Local V) (g : J → Global V) (u : L → Global V) (e : ℝ)
    (z : I → ℝ) (b : J → ℝ) (c : L → ℝ) : Prop :=
  ∃ (R : ℕ → Model S) (E : ∀ n, Finset (R n).Ω), (∀ n, (R n).Table) ∧ (∀ n, (E n).Nonempty) ∧
    (∃ r : ℝ, ∀ᶠ n : ℕ in atTop, log (Fintype.card (R n).Ω) ≤ r * n) ∧
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log ((E n).card)) atTop (𝓝 e) ∧
    (∀ i, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n,
      |(n : ℝ)⁻¹ * (R n).degLog (l i).key (l i).val x - z i| ≤ ε) ∧
    (∀ j, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log ((R n).stat (g j).key (g j).val (g j).order))
      atTop (𝓝 (b j))) ∧
    ∀ k, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * log ((R n).stat (u k).key (u k).val (u k).order) ≤ c k + ε

theorem queryContact_closed (S : Schema V) (l : I → Local V) (k : I ⊕ J) :
    Closed S (queryContact S l k) := by
  rcases k with i | j <;> exact closed_cl S _

theorem meets_mem {K : Type} [Fintype K] {C : K → Finset V} {N : Model (rowwise S K)}
    (m : Meets C N) : N.H ∈ coupled S C := subset_closure ⟨N, 1, m, one_pos, (one_smul _ _).symm⟩

theorem coupled_smul {K : Type} [Fintype K] {C : K → Finset V} {h : Finset (Option K × V) → ℝ}
    (hh : h ∈ coupled S C) {c : ℝ} (hc : 0 ≤ c) : c • h ∈ coupled S C := by
  rw [coupled_eq] at hh ⊢
  exact cone_smul hh hc

/-- The uniform law on an event of a table. -/
theorem event_entropy {M : Model S} (t : M.Table) {E : Finset M.Ω} (ne : E.Nonempty) :
    entropy (restrictLaw M.p E) id = log E.card := by
  have hq := event_law M.law E (M.mass_pos ne)
  have v : ∀ x ∈ E, restrictLaw M.p E x = (E.card : ℝ)⁻¹ := by
    intro x hx
    have c : (Fintype.card M.Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have e : (E.card : ℝ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
    unfold restrictLaw
    rw [if_pos hx]
    simp only [t.eq, uniform, sum_const, nsmul_eq_mul]
    field_simp
  rw [← mean_const hq (log E.card)]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ E
  · rw [loss, mass_id, v x hx, Real.log_inv, neg_neg]
  · have z : restrictLaw M.p E x = 0 := if_neg hx
    rw [z, zero_mul, zero_mul]

/-- **Theorem 6.** One further row for each local query and each prescribed
global statistic is enough. A statistic with only an upper budget needs no
row of its own. -/
theorem degree_profiles (l : I → Local V) (g : J → Global V) (u : L → Global V) (e : ℝ)
    (z : I → ℝ) (b : J → ℝ) (c : L → ℝ) :
    Realizes S l g u e z b c ↔
      ∃ h ∈ coupled S (queryContact S l : I ⊕ J → Finset V), e = h (strip none univ) ∧
        (∀ i, z i = localRate (queryContact S l) h (l i).key (l i).val) ∧
        (∀ j, b j = globalRate h (g j).key (g j).val (g j).order) ∧
        ∀ k, globalRate h (u k).key (u k).val (u k).order ≤ c k := by
  constructor
  · rintro ⟨R, E, tab, ne, ⟨r, size⟩, he, hz, hb, hc⟩
    have hq (n : ℕ) := event_law (R n).law (E n) ((R n).mass_pos (ne n))
    choose N m root loc _ glo up big using fun n => extract (R n) (hq n) l g
    let v : ℕ → Finset (Option (I ⊕ J) × V) → ℝ := fun n => (n : ℝ)⁻¹ • (N n).H
    have i (n : ℕ) : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have mem (n : ℕ) : v n ∈ coupled S (queryContact S l : I ⊕ J → Finset V) :=
      coupled_smul (meets_mem (m n)) (i n)
    have box : ∃ᶠ n in atTop, v n ∈ Set.Icc 0 fun _ => (1 + Fintype.card (I ⊕ J)) * r := by
      refine Eventually.frequently ?_
      filter_upwards [size, eventually_gt_atTop 0] with n hn pos
      have pos' : (0 : ℝ) < n := by exact_mod_cast pos
      refine ⟨fun X => mul_nonneg (i n) ((N n).H_incr.nonneg X), fun X => ?_⟩
      change (n : ℝ)⁻¹ * (N n).H X ≤ _
      rw [inv_mul_le_iff₀ pos']
      refine (big n X).trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans
        (le_of_eq (by ring)))
    obtain ⟨h, _, φ, mono, conv⟩ := isCompact_Icc.tendsto_subseq' box
    have sub := mono.tendsto_atTop
    refine ⟨h, isClosed_closure.mem_of_tendsto conv (Eventually.of_forall fun n => mem _), ?_,
      fun j => ?_, fun j => ?_, fun k => ?_⟩
    · refine tendsto_nhds_unique (he.comp sub)
        ((tendsto_pi_nhds.mp conv (strip none univ)).congr fun n => ?_)
      change ((φ n : ℕ) : ℝ)⁻¹ * (N (φ n)).H (strip none univ) = _
      rw [root, event_entropy (tab _) (ne _)]
      rfl
    · have lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
          expect (restrictLaw (R n).p (E n)) ((R n).degLog (l j).key (l j).val)) atTop
          (𝓝 (z j)) := by
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        filter_upwards [hz j (ε / 2) (half_pos hε)] with n hn
        have t := restrict_mean_near (R n) (ne n)
          (f := fun x => (n : ℝ)⁻¹ * (R n).degLog (l j).key (l j).val x) hn
        rw [scale_mean] at t
        exact t.trans_lt (half_lt_self hε)
      refine tendsto_nhds_unique (lim.comp sub)
        ((((localRate_continuous _ _ _).tendsto h).comp conv).congr fun n => ?_)
      change localRate _ (((φ n : ℕ) : ℝ)⁻¹ • (N (φ n)).H) _ _ = _
      rw [localRate_smul _ (i _), loc]
      rfl
    · refine tendsto_nhds_unique ((hb j).comp sub)
        ((((globalRate_continuous _ _ _).tendsto h).comp conv).congr fun n => ?_)
      change globalRate (((φ n : ℕ) : ℝ)⁻¹ • (N (φ n)).H) _ _ _ = _
      rw [globalRate_smul (i _), glo]
      rfl
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      refine le_of_tendsto (((globalRate_continuous _ _ _).tendsto h).comp conv) ?_
      filter_upwards [sub.eventually (hc k ε hε)] with n hn
      change globalRate (((φ n : ℕ) : ℝ)⁻¹ • (N (φ n)).H) _ _ _ ≤ _
      rw [globalRate_smul (i _)]
      exact (mul_le_mul_of_nonneg_left (up _ _ _ _ (u k).pos) (i _)).trans hn
  · rintro ⟨h, hh, rfl, hz, hb, hc⟩
    obtain ⟨R, E, tab, ne, size, he, loc, glo⟩ := realize_degrees (queryContact_closed S l) hh
    refine ⟨R, E, tab, ne, ⟨_, size⟩, he, fun i ε hε => ?_, fun j => ?_, fun k ε hε => ?_⟩
    · rw [hz i]
      exact loc _ _ ε hε
    · rw [hb j]
      exact glo _ _ _ (g j).pos
    · filter_upwards [Metric.tendsto_nhds.mp (glo (u k).key (u k).val _ (u k).pos) ε hε] with n hn
      rw [Real.dist_eq, abs_lt] at hn
      linarith [hn.2, hc k]

/-- Theorem 6 without budgets. -/
theorem degree_profiles_exact (l : I → Local V) (g : J → Global V) (e : ℝ) (z : I → ℝ)
    (b : J → ℝ) : Realizes S l g (fun k : Empty => k.elim) e z b (fun k => k.elim) ↔
      ∃ h ∈ coupled S (queryContact S l : I ⊕ J → Finset V), e = h (strip none univ) ∧
        (∀ i, z i = localRate (queryContact S l) h (l i).key (l i).val) ∧
        ∀ j, b j = globalRate h (g j).key (g j).val (g j).order := by
  rw [degree_profiles]
  refine exists_congr fun h => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_iff_left fun k => k.elim

/-! ### Signed inequalities -/

/-- The left side of (20). -/
def Model.signed (M : Model S) (l : I → Local V) (a : I → ℝ) : ℝ :=
  ∑ x, ∏ i, (degree (M.key (l i).key) (M.key (l i).val) (M.key (l i).key x) : ℝ) ^ a i

/-- The right side of (20). -/
def Model.budget (M : Model S) (g : J → Global V) (w : J → ℝ) : ℝ :=
  ∏ j, M.stat (g j).key (g j).val (g j).order ^ w j

theorem Model.signed_eq (M : Model S) (l : I → Local V) (a : I → ℝ) :
    M.signed l a = ∑ x, exp (∑ i, a i * M.degLog (l i).key (l i).val x) := by
  refine sum_congr rfl fun x _ => ?_
  rw [Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (by
    exact_mod_cast degree_pos' (M.key (l i).key) (M.key (l i).val) x), mul_comm]
  rfl

theorem Model.budget_eq (M : Model S) (g : J → Global V) (w : J → ℝ) :
    M.budget g w = exp (∑ j, w j * log (M.stat (g j).key (g j).val (g j).order)) := by
  rw [Real.exp_sum]
  refine prod_congr rfl fun j _ => ?_
  rw [Real.rpow_def_of_pos (M.stat_pos _ _ _), mul_comm]

/-- The excess of the left side of (21) over its right side. -/
def excess {K : Type} [Fintype K] (C : K → Finset V) (h : Finset (Option K × V) → ℝ)
    (l : I → Local V) (a : I → ℝ) (g : J → Global V) (w : J → ℝ) : ℝ :=
  h (strip none univ) + (∑ i, a i * localRate C h (l i).key (l i).val) -
    ∑ j, w j * globalRate h (g j).key (g j).val (g j).order

/-- The tables of a joint profile change the two sides by the exponential
of the excess. -/
theorem signed_growth {K : Type} [Fintype K] {C : K → Finset V} (hC : ∀ k, Closed S (C k))
    {h : Finset (Option K × V) → ℝ} (hh : h ∈ coupled S C) (l : I → Local V) (a : I → ℝ)
    (g : J → Global V) (w : J → ℝ) : ∃ R : ℕ → Model S, (∀ n, (R n).Table) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        exp (n * (excess C h l a g w - ε)) * (R n).budget g w ≤ (R n).signed l a := by
  obtain ⟨R, E, tab, ne, _, he, loc, glo⟩ := realize_degrees hC hh
  refine ⟨R, tab, fun ε hε => ?_⟩
  let A := (∑ i, |a i|) + 1
  have hA : 0 < A := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => abs_nonneg _) one_pos
  have δ : 0 < ε / (3 * A) := by positivity
  have hw : Tendsto (fun n : ℕ => ∑ j, w j *
      ((n : ℝ)⁻¹ * log ((R n).stat (g j).key (g j).val (g j).order))) atTop
      (𝓝 (∑ j, w j * globalRate h (g j).key (g j).val (g j).order)) :=
    tendsto_finsetSum _ fun j _ => (glo _ _ _ (g j).pos).const_mul _
  have all : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ x ∈ E n, |(n : ℝ)⁻¹ * (R n).degLog (l i).key (l i).val x -
      localRate C h (l i).key (l i).val| ≤ ε / (3 * A) :=
    eventually_all.mpr fun i => loc _ _ _ δ
  filter_upwards [all, Metric.tendsto_nhds.mp he (ε / 3) (by positivity),
    Metric.tendsto_nhds.mp hw (ε / 3) (by positivity), eventually_gt_atTop 0] with n h1 h2 h3 pos
  have pos' : (0 : ℝ) < n := by exact_mod_cast pos
  rw [Real.dist_eq, abs_lt] at h2 h3
  have term (x) (hx : x ∈ E n) : (n : ℝ) * ((∑ i, a i * localRate C h (l i).key (l i).val) - ε / 3) ≤
      ∑ i, a i * (R n).degLog (l i).key (l i).val x := by
    have s : (∑ i, a i * localRate C h (l i).key (l i).val) -
        (∑ i, a i * ((n : ℝ)⁻¹ * (R n).degLog (l i).key (l i).val x)) ≤ ε / 3 := by
      rw [← sum_sub_distrib]
      calc _ ≤ ∑ i, |a i| * (ε / (3 * A)) := by
            refine sum_le_sum fun i _ => ?_
            rw [← mul_sub]
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (h1 i x hx) (abs_nonneg _)
        _ = (∑ i, |a i|) * (ε / (3 * A)) := (sum_mul _ _ _).symm
        _ ≤ A * (ε / (3 * A)) := mul_le_mul_of_nonneg_right (by simp [A]) δ.le
        _ = ε / 3 := by field_simp
    have e : (∑ i, a i * ((n : ℝ)⁻¹ * (R n).degLog (l i).key (l i).val x)) =
        (n : ℝ)⁻¹ * ∑ i, a i * (R n).degLog (l i).key (l i).val x := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [e] at s
    have t := mul_le_mul_of_nonneg_left s pos'.le
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ pos'.ne', one_mul] at t
    linarith
  have size : (n : ℝ) * (h (strip none univ) - ε / 3) ≤ log ((E n).card) := by
    have t := mul_le_mul_of_nonneg_left (show h (strip none univ) - ε / 3 ≤
      (n : ℝ)⁻¹ * log ((E n).card) by linarith [h2.1]) pos'.le
    rwa [← mul_assoc, mul_inv_cancel₀ pos'.ne', one_mul] at t
  have bud : (∑ j, w j * log ((R n).stat (g j).key (g j).val (g j).order)) ≤
      n * ((∑ j, w j * globalRate h (g j).key (g j).val (g j).order) + ε / 3) := by
    have e : (∑ j, w j * ((n : ℝ)⁻¹ * log ((R n).stat (g j).key (g j).val (g j).order))) =
        (n : ℝ)⁻¹ * ∑ j, w j * log ((R n).stat (g j).key (g j).val (g j).order) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [e] at h3
    rw [← inv_mul_le_iff₀ pos']
    linarith [h3.2]
  have card : (0 : ℝ) < (E n).card := by exact_mod_cast (ne n).card_pos
  rw [(R n).budget_eq, (R n).signed_eq, ← Real.exp_add]
  calc _ ≤ exp (log ((E n).card) +
        n * ((∑ i, a i * localRate C h (l i).key (l i).val) - ε / 3)) := by
        refine Real.exp_le_exp.mpr ?_
        unfold excess
        linarith
    _ = ∑ _x ∈ E n, exp (n * ((∑ i, a i * localRate C h (l i).key (l i).val) - ε / 3)) := by
        rw [Real.exp_add, Real.exp_log card, sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ E n, exp (∑ i, a i * (R n).degLog (l i).key (l i).val x) :=
        sum_le_sum fun x hx => Real.exp_le_exp.mpr (term x hx)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (exp_pos _).le

/-- **Corollary 7.** The signed inequality holds on every permitted table
exactly when (21) holds for all joint profiles. The lists `f` and `t` of
designated queries need only contain the local queries with positive and the
global queries with negative coefficients. -/
theorem signed_degrees {P Q : Type} [Fintype P] [Fintype Q] (l : I → Local V) (a : I → ℝ)
    (g : J → Global V) (w : J → ℝ) (f : P → I) (t : Q → J) (hf : ∀ i, 0 < a i → ∃ s, f s = i)
    (ht : ∀ j, w j < 0 → ∃ s, t s = j) :
    (∀ M : Model S, M.Table → M.signed l a ≤ M.budget g w) ↔
      ∀ h ∈ coupled S (queryContact S (fun s => l (f s)) : P ⊕ Q → Finset V),
        h (strip none univ) + ∑ i, a i * localRate (queryContact S fun s => l (f s)) h
          (l i).key (l i).val ≤ ∑ j, w j * globalRate h (g j).key (g j).val (g j).order := by
  constructor
  · intro H h hh
    obtain ⟨R, tab, grow⟩ := signed_growth (queryContact_closed S fun s => l (f s)) hh l a g w
    refine sub_nonpos.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨n, hn, pos⟩ := ((grow ε hε).and (eventually_gt_atTop 0)).exists
    have b : 0 < (R n).budget g w := by
      rw [(R n).budget_eq]
      exact exp_pos _
    have c := le_of_mul_le_mul_right ((hn.trans (H _ (tab n))).trans_eq (one_mul _).symm) b
    rw [Real.exp_le_one_iff] at c
    have pos' : (0 : ℝ) < n := by exact_mod_cast pos
    have d := nonpos_of_mul_nonpos_right c pos'
    unfold excess at d
    linarith
  · intro H M _
    obtain ⟨q, hq, e⟩ := log_sum fun x => ∑ i, a i * M.degLog (l i).key (l i).val x
    obtain ⟨N, m, root, loc, low, glo, up, _⟩ := extract M hq (fun s => l (f s)) fun s => g (t s)
    have b := H N.H (meets_mem m)
    rw [root] at b
    have c : expect q (fun x => ∑ i, a i * M.degLog (l i).key (l i).val x) ≤
        ∑ i, a i * localRate (queryContact S fun s => l (f s)) N.H (l i).key (l i).val := by
      rw [mean_sum]
      refine sum_le_sum fun i _ => ?_
      rw [scale_mean]
      by_cases pos : 0 < a i
      · obtain ⟨s, rfl⟩ := hf i pos
        rw [loc s]
      · exact mul_le_mul_of_nonpos_left (low _ _) (not_lt.mp pos)
    have d : ∑ j, w j * globalRate N.H (g j).key (g j).val (g j).order ≤
        ∑ j, w j * log (M.stat (g j).key (g j).val (g j).order) := by
      refine sum_le_sum fun j _ => ?_
      by_cases neg : w j < 0
      · obtain ⟨s, rfl⟩ := ht j neg
        rw [glo s]
      · exact mul_le_mul_of_nonneg_left (up _ _ _ (g j).pos) (not_lt.mp neg)
    rw [M.budget_eq, M.signed_eq, ← Real.log_le_iff_le_exp
      (sum_pos (fun x _ => exp_pos _) univ_nonempty), e]
    linarith

/-- With the full list of queries. -/
theorem signed_degrees_full (l : I → Local V) (a : I → ℝ) (g : J → Global V) (w : J → ℝ) :
    (∀ M : Model S, M.Table → M.signed l a ≤ M.budget g w) ↔
      ∀ h ∈ coupled S (queryContact S l : I ⊕ J → Finset V),
        h (strip none univ) + ∑ i, a i * localRate (queryContact S l) h (l i).key (l i).val ≤
          ∑ j, w j * globalRate h (g j).key (g j).val (g j).order :=
  signed_degrees l a g w id id (fun i _ => ⟨i, rfl⟩) fun j _ => ⟨j, rfl⟩

/-- With the root, the local rows for positive and the global rows for
negative coefficients. -/
theorem signed_degrees_reduced (l : I → Local V) (a : I → ℝ) (g : J → Global V) (w : J → ℝ) :
    (∀ M : Model S, M.Table → M.signed l a ≤ M.budget g w) ↔
      ∀ h ∈ coupled S (queryContact S (fun s : {i // 0 < a i} => l s) :
          {i // 0 < a i} ⊕ {j // w j < 0} → Finset V),
        h (strip none univ) + ∑ i, a i * localRate (queryContact S fun s : {i // 0 < a i} => l s) h
          (l i).key (l i).val ≤ ∑ j, w j * globalRate h (g j).key (g j).val (g j).order :=
  signed_degrees l a g w Subtype.val Subtype.val (fun i h => ⟨⟨i, h⟩, rfl⟩) fun j h => ⟨⟨j, h⟩, rfl⟩

end profiles
end Deviation
