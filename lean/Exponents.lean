import Powers
import Least

/-! Consequences of Theorem 5: which tables approach the two terms, powers
of one sign, the example of a grid, and the comparison which decides
validity of an entropy inequality. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Deviation

variable {V : Type} [Fintype V] {S : Schema V} {a : Finset V → ℝ}

/-! ### The two terms of the maximum -/

theorem Model.Table.log_term {M : Model S} (h : M.Table) (a : Finset V → ℝ) (x : M.Ω) :
    ∏ A, (M.fib A x : ℝ) ^ a A = exp ((∑ A, a A) * log M.rows - form a (M.s x)) := by
  rw [M.prod_fib]
  congr 1
  simp only [h.fib_log, form, mul_sub, sum_sub_distrib, sum_mul]

theorem Model.Regular.power_eq {M : Model S} (h : M.Regular) (a : Finset V → ℝ) :
    M.power a = exp ((1 + ∑ A, a A) * log M.rows - form a M.H) := by
  have hm : (0 : ℝ) < M.rows := by exact_mod_cast M.rows_pos
  have e : ∀ x, M.s x = M.H := fun x => funext (h.s_eq x)
  simp only [Model.power, h.1.log_term, e, sum_const, card_univ, nsmul_eq_mul]
  change (M.rows : ℝ) * exp ((∑ A, a A) * log M.rows - form a M.H) = _
  calc _ = exp (log M.rows) * exp ((∑ A, a A) * log M.rows - form a M.H) := by
        rw [Real.exp_log hm]
    _ = _ := by
        rw [← exp_add]
        congr 1
        ring

theorem Model.Regular.H_univ {M : Model S} (h : M.Regular) : M.H univ = log M.rows := by
  obtain ⟨x⟩ : Nonempty M.Ω := inferInstance
  rw [← h.s_eq x, h.1.s_univ]
  rfl

theorem unitMin_le (ne : cl S ∅ ≠ univ) (a : Finset V → ℝ) {h : Finset V → ℝ} (hh : h ∈ cone S) :
    unitMin S a * h univ ≤ form a h := by
  rcases (cone_incr hh).nonneg univ |>.eq_or_lt with e | e
  · rw [cone_eq_zero hh e.symm, form_zero]
    simp
  · have := (unitMin_least ne a).2 ⟨(h univ)⁻¹ • h, cone_smul hh (inv_pos.mpr e).le, by
      simp [inv_mul_cancel₀ e.ne'], rfl⟩
    rw [form_smul, le_inv_mul_iff₀ e] at this
    linarith

/-- Quasi-uniform tables obey the comparison with the first exponent alone. -/
theorem regular_power (ne : cl S ∅ ≠ univ) (a : Finset V → ℝ) {M : Model S} (h : M.Regular) :
    M.power a ≤ (M.rows : ℝ) ^ ((∑ A, a A) + (1 - unitMin S a)) := by
  have hm : (0 : ℝ) < M.rows := by exact_mod_cast M.rows_pos
  rw [h.power_eq, Real.rpow_def_of_pos hm, exp_le_exp]
  have := unitMin_le ne a (H_mem M)
  rw [h.H_univ] at this
  linarith

/-- Lemma 2 at a minimizing profile approaches the first exponent. -/
theorem regular_approach (ne : cl S ∅ ≠ univ) (a : Finset V → ℝ) {e : ℝ} (he : 0 < e) (N : ℕ) :
    ∃ M : Model S, M.Regular ∧ N ≤ M.rows ∧
      (M.rows : ℝ) ^ ((∑ A, a A) + (1 - unitMin S a) - e) < M.power a := by
  obtain ⟨⟨h, hh, h1, eh⟩, _⟩ := unitMin_least ne a
  obtain ⟨T, r, l⟩ := regular_sequence hh
  have top := (tendsto_pi_nhds.mp l) univ
  rw [h1] at top
  have fr := ((continuous_form a).tendsto _).comp l
  rw [← eh] at fr
  have lim : Tendsto (fun n : ℕ => form a ((n : ℝ)⁻¹ • (T n).H) -
      (unitMin S a + e) * ((n : ℝ)⁻¹ • (T n).H) univ) atTop
      (𝓝 (unitMin S a - (unitMin S a + e) * 1)) := fr.sub (top.const_mul _)
  have big : ∀ᶠ n : ℕ in atTop, 2 * log ((N : ℝ) + 1) < n :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨n, h1, h2, h3, h4⟩ := ((lim.eventually (gt_mem_nhds
    (show unitMin S a - (unitMin S a + e) * 1 < 0 by linarith))).and
    ((top.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).and
      (big.and (eventually_gt_atTop 0)))).exists
  have hn : (0 : ℝ) < n := by exact_mod_cast h4
  have hm : (0 : ℝ) < (T n).rows := by exact_mod_cast (T n).rows_pos
  rw [Pi.smul_apply, smul_eq_mul, (r n).H_univ, lt_inv_mul_iff₀ hn] at h2
  refine ⟨T n, r n, ?_, ?_⟩
  · have : log ((N : ℝ) + 1) < log (T n).rows := by linarith
    have := (Real.log_lt_log_iff (by positivity) hm).mp this
    have : (N : ℝ) < (T n).rows := by linarith
    exact_mod_cast this.le
  · rw [(r n).power_eq, Real.rpow_def_of_pos hm, exp_lt_exp]
    rw [form_smul, Pi.smul_apply, smul_eq_mul, (r n).H_univ] at h1
    have : (n : ℝ)⁻¹ * (form a (T n).H - (unitMin S a + e) * log (T n).rows) < 0 := by linarith
    rw [inv_mul_lt_iff₀ hn] at this
    linarith

/-- One exceptional row approaches the second exponent up to a constant. -/
theorem row_approach (ne : cl S ∅ ≠ univ) (a : Finset V → ℝ) :
    ∃ C > 0, ∀ N : ℕ, ∃ M : Model S, M.Table ∧ N ≤ M.rows ∧
      C * (M.rows : ℝ) ^ ((∑ A, a A) + topCost S a) ≤ M.power a := by
  obtain ⟨⟨U, hU, tU, eU⟩, _⟩ := topCost_greatest ne a
  refine ⟨exp (-(|topCost S a| * slack S + weight1 a * slack S)), exp_pos _, fun N => ?_⟩
  have hT : 0 ≤ log ((N : ℝ) + 1) + slack S := add_nonneg (Real.log_nonneg (by simp)) (slack_nonneg S)
  obtain ⟨M, x, tab, near⟩ := spike ((level_incr hU).smul hT)
  have hm : (0 : ℝ) < M.rows := by exact_mod_cast M.rows_pos
  have lev : level S U univ = 1 := by
    rw [level, cl_univ, if_pos tU]
  have top := abs_le.mp (near univ)
  rw [tab.s_univ, Pi.smul_apply, lev, smul_eq_mul, mul_one] at top
  change _ ≤ log (M.rows : ℝ) - _ ∧ log (M.rows : ℝ) - _ ≤ _ at top
  refine ⟨M, tab, ?_, ?_⟩
  · have := (Real.log_le_log_iff (by positivity) hm).mp
      (show log ((N : ℝ) + 1) ≤ log M.rows by linarith [top.1])
    have : (N : ℝ) ≤ M.rows := by linarith
    exact_mod_cast this
  · refine le_trans ?_ (single_le_sum (f := fun x => ∏ A, (M.fib A x : ℝ) ^ a A)
      (fun y _ => prod_nonneg fun A _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (mem_univ x))
    rw [tab.log_term, Real.rpow_def_of_pos hm, ← exp_add, exp_le_exp]
    have f := (abs_le.mp (form_near (a := a) near)).2
    have g : form a (level S U) = -topCost S a := by rw [eU, ← form_level, neg_neg]
    rw [form_smul, g] at f
    have d : |topCost S a * (log M.rows - (log ((N : ℝ) + 1) + slack S))| ≤
        |topCost S a| * slack S := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr top) (abs_nonneg _)
    have := (abs_le.mp d).2
    linarith

/-! ### Powers of one sign -/

/-- Nonpositive powers: after removing the factors on constant projections
the exponent is one. -/
theorem nonpositive_exponent (ne : cl S ∅ ≠ univ) (h : ∀ A, a A ≤ 0) :
    exponent S a = (∑ A with cl S A = cl S ∅, a A) + 1 := by
  have split : ∑ A, a A = (∑ A with cl S A = cl S ∅, a A) + ∑ A with ¬cl S A = cl S ∅, a A :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have bot (A : Finset V) : A ⊆ cl S ∅ ↔ cl S A = cl S ∅ :=
    ⟨fun s => (cl_min (closed_cl S ∅) s).antisymm (cl_mono (empty_subset A)),
      fun e => e ▸ subset_cl S A⟩
  have mn : unitMin S a = ∑ A with ¬cl S A = cl S ∅, a A := by
    refine (unitMin_least ne a).unique ⟨⟨share (cl S ∅), share_mem (closed_cl S ∅) ne,
      share_univ ne, ?_⟩, ?_⟩
    · simp only [form, share, bot, mul_ite, mul_zero, mul_one]
      rw [sum_filter]
      exact sum_congr rfl fun A _ => by split <;> simp_all
    · rintro _ ⟨g, hg, g1, rfl⟩
      have i := cone_incr hg
      rw [form, sum_filter]
      refine sum_le_sum fun A _ => ?_
      split
      · have := i.le_top A
        rw [g1] at this
        nlinarith [h A]
      · rename_i e
        rw [not_not] at e
        rw [← i.flat A, e, i.flat, i.zero, mul_zero]
  have tc : topCost S a ≤ -unitMin S a := by
    obtain ⟨⟨U, hU, _, eU⟩, _⟩ := topCost_greatest ne a
    rw [eU, mn, gain, ← sum_neg_distrib, ← sum_neg_distrib]
    refine sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun A _ _ => neg_nonneg.mpr (h A)
    exact mem_filter.mpr ⟨mem_univ _, fun e => hU.bottom (e ▸ (mem_filter.mp hA).2)⟩
  rw [exponent, max_eq_left (by linarith), mn, split]
  ring

/-- A submodular increasing function dominates an additive one with the same total. -/
theorem additive_below {h : Finset V → ℝ} (h0 : h ∅ = 0) (mono : Monotone h)
    (sub : ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B) (T : Finset V) :
    ∃ u : V → ℝ, (∀ v, 0 ≤ u v) ∧ (∀ A ⊆ T, ∑ v ∈ A, u v ≤ h A) ∧ ∑ v ∈ T, u v = h T := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun _ => le_rfl, fun A hA => by simp [subset_empty.mp hA, h0], by simp [h0]⟩
  | insert v T hv ih =>
    obtain ⟨u, pos, low, tot⟩ := ih
    have old : ∀ A ⊆ T, ∑ w ∈ A, Function.update u v (h (insert v T) - h T) w = ∑ w ∈ A, u w :=
      fun A hA => sum_congr rfl fun w hw => Function.update_of_ne
        (fun e : w = v => hv (by rw [← e]; exact hA hw)) _ _
    refine ⟨Function.update u v (h (insert v T) - h T), fun w => ?_, fun A hA => ?_, ?_⟩
    · by_cases e : w = v
      · rw [e, Function.update_self]
        exact sub_nonneg.mpr (mono (subset_insert v T))
      · rw [Function.update_of_ne e]
        exact pos w
    · by_cases hvA : v ∈ A
      · have s : A.erase v ⊆ T := fun w hw =>
          (mem_insert.mp (hA (mem_of_mem_erase hw))).resolve_left (ne_of_mem_erase hw)
        rw [← add_sum_erase A _ hvA, Function.update_self, old _ s]
        have a1 := low _ s
        have a2 := sub A T
        have e1 : A ∪ T = insert v T := by
          refine subset_antisymm (union_subset hA (subset_insert v T)) ?_
          exact insert_subset (mem_union_left _ hvA) subset_union_right
        have e2 : A ∩ T = A.erase v := by
          ext w
          simp only [mem_inter, mem_erase]
          exact ⟨fun p => ⟨fun e => hv (e ▸ p.2), p.1⟩, fun p => ⟨p.2, s (mem_erase.mpr p)⟩⟩
        rw [e1, e2] at a2
        linarith
      · have s : A ⊆ T := fun w hw =>
          (mem_insert.mp (hA hw)).resolve_left fun e => hvA (e ▸ hw)
        rw [old _ s]
        exact low _ s
    · rw [sum_insert hv, Function.update_self, old T subset_rfl, tot]
      ring

/-- Total weight of the listed sets which contain a column. -/
def cover (a : Finset V → ℝ) (v : V) : ℝ := ∑ A with v ∈ A, a A

/-- Nonnegative powers without dependencies, the full set being discarded. -/
theorem nonnegative_exponent [Nonempty V] (h : ∀ A, 0 ≤ a A) (full : a univ = 0) :
    exponent (∅ : Schema V) a =
      (∑ A, a A) + max 0 (1 - univ.inf' univ_nonempty (cover a)) := by
  have ne : cl (∅ : Schema V) ∅ ≠ univ := by
    rw [cl_empty_schema]
    exact (univ_nonempty (α := V)).ne_empty.symm
  have tc : topCost (∅ : Schema V) a = 0 := by
    obtain ⟨⟨U, _, _, eU⟩, up⟩ := topCost_greatest ne a
    refine le_antisymm ?_ (up ⟨{univ}, ⟨?_, ?_, ?_⟩, mem_singleton_self _, ?_⟩)
    · rw [eU, gain]
      exact neg_nonpos.mpr (sum_nonneg fun A _ => h A)
    · exact fun C hC => (mem_singleton.mp hC) ▸ closed_univ'
    · intro C hC C' _ s
      rw [mem_singleton.mp hC] at s
      exact mem_singleton.mpr (univ_subset_iff.mp s)
    · exact fun e => ne (mem_singleton.mp e)
    · have : (univ.filter fun A : Finset V => cl (∅ : Schema V) A ∈ ({univ} : Finset (Finset V))) =
          {univ} := by
        ext A
        simp [cl_empty_schema]
      rw [gain, this, sum_singleton, full, neg_zero]
  have mn : unitMin (∅ : Schema V) a = univ.inf' univ_nonempty (cover a) := by
    refine (unitMin_least ne a).unique ⟨?_, ?_⟩
    · obtain ⟨v, _, ev⟩ := exists_mem_eq_inf' (univ_nonempty (α := V)) (cover a)
      have nv : ({v}ᶜ : Finset V) ≠ univ := fun e => by
        have := mem_univ v
        rw [← e] at this
        simp at this
      refine ⟨share {v}ᶜ, share_mem (fun _ hd => absurd hd (Set.notMem_empty _)) nv,
        share_univ nv, ?_⟩
      rw [ev, cover, sum_filter, form]
      refine sum_congr rfl fun A _ => ?_
      have : A ⊆ {v}ᶜ ↔ v ∉ A := by
        rw [subset_compl_comm, singleton_subset_iff, mem_compl]
      simp only [share, this]
      by_cases hv : v ∈ A <;> simp [hv]
    · rintro _ ⟨g, hg, g1, rfl⟩
      obtain ⟨u, pos, low, tot⟩ := additive_below (cone_incr hg).zero
        (fun _ _ s => (cone_incr hg).mono s) (cone_submodular hg) univ
      calc univ.inf' univ_nonempty (cover a) =
          ∑ v, u v * univ.inf' univ_nonempty (cover a) := by rw [← sum_mul, tot, g1, one_mul]
        _ ≤ ∑ v, u v * cover a v :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ v)) (pos v)
        _ = ∑ A, a A * ∑ v ∈ A, u v := by
          simp only [cover, mul_sum, sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun A _ => ?_
          simp only [mul_ite, mul_zero]
          rw [← sum_filter]
          exact sum_congr (by ext; simp) fun v _ => mul_comm _ _
        _ ≤ form a g := sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (low A (subset_univ A)) (h A)
  rw [exponent, tc, mn, max_comm]

/-! ### Two columns with powers two -/

/-- Powers two on each of two columns. -/
def pairTwo (A : Finset (Fin 2)) : ℝ := if A = {0} ∨ A = {1} then 2 else 0

theorem pairTwo_sum (g : Finset (Fin 2) → ℝ) : ∑ A, pairTwo A * g A = 2 * g {0} + 2 * g {1} := by
  have u : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, univ} := by decide
  have n0 : ¬((∅ : Finset (Fin 2)) = {0} ∨ (∅ : Finset (Fin 2)) = {1}) := by decide
  have n1 : ¬((univ : Finset (Fin 2)) = {0} ∨ (univ : Finset (Fin 2)) = {1}) := by decide
  rw [u, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [pairTwo, n0, n1, true_or, or_true, if_true, if_false]
  ring

theorem pairTwo_exponent : exponent (∅ : Schema (Fin 2)) pairTwo = 4 := by
  have c : ∀ v, cover pairTwo v = 2 := by
    intro v
    have := pairTwo_sum fun A => if v ∈ A then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at this
    rw [cover, sum_filter]
    refine Eq.trans (sum_congr rfl fun A _ => by congr) (this.trans ?_)
    fin_cases v <;> norm_num
  have s := pairTwo_sum fun _ => 1
  simp only [mul_one] at s
  rw [nonnegative_exponent (fun A => by unfold pairTwo; split <;> norm_num)
    (if_neg (by decide)), s]
  simp only [c, inf'_const]
  norm_num

/-- Quasi-uniform tables only give the power three. -/
theorem pairTwo_regular {M : Model (∅ : Schema (Fin 2))} (h : M.Regular) :
    M.power pairTwo ≤ (M.rows : ℝ) ^ (3 : ℝ) := by
  have hm : (0 : ℝ) < M.rows := by exact_mod_cast M.rows_pos
  have s := pairTwo_sum fun _ => 1
  simp only [mul_one] at s
  rw [h.power_eq, Real.rpow_def_of_pos hm, exp_le_exp, s, form, pairTwo_sum]
  have b : M.H univ + M.H ∅ ≤ M.H {0} + M.H {1} := by
    convert M.H_submodular {0} {1} using 3 <;> ext v <;> fin_cases v <;> simp
  rw [M.H_incr.zero, h.H_univ] at b
  linarith

/-- One row and one column of a grid with side `n + 1`. -/
def cross (n : ℕ) : Model (∅ : Schema (Fin 2)) where
  Ω := Fin (n + 1) ⊕ Fin n
  α := ℕ
  fin := inferInstance
  row := Sum.elim (fun i => ![i.val, 0]) fun j => ![0, j.val + 1]
  distinct := by
    rintro (i | i) (j | j) e
    · exact congrArg _ (Fin.ext (congrFun e 0))
    · exact absurd (congrFun e 1) (Nat.succ_ne_zero _).symm
    · exact absurd (congrFun e 1) (Nat.succ_ne_zero _)
    · exact congrArg _ (Fin.ext (Nat.succ_injective (congrFun e 1)))
  obeys _ hd := absurd hd (Set.notMem_empty _)
  p := uniform _
  law := uniform_law _
  pos := uniform_pos

theorem cross_rows (n : ℕ) : (cross n).rows = 2 * (n + 1) - 1 := by
  change Fintype.card (Fin (n + 1) ⊕ Fin n) = _
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The common point alone contributes the fourth power of the side. -/
theorem cross_power (n : ℕ) : ((n : ℝ) + 1) ^ 4 ≤ (cross n).power pairTwo := by
  let o : (cross n).Ω := (Sum.inl 0 : Fin (n + 1) ⊕ Fin n)
  have f0 : (cross n).fib {0} o = n + 1 := by
    unfold Model.fib fiber
    simp only [(cross n).key_eq]
    rw [← Fintype.card_subtype]
    refine (Fintype.card_congr (α := Fin (n + 1)) ?_).symm.trans (Fintype.card_fin _)
    refine Equiv.ofBijective (Fin.cases ⟨o, fun _ _ => rfl⟩ fun j =>
      ⟨(Sum.inr j : Fin (n + 1) ⊕ Fin n), fun v hv => by rw [mem_singleton.mp hv]; rfl⟩) ⟨?_, ?_⟩
    · intro i j
      refine Fin.cases (Fin.cases (fun _ => rfl) (fun j e => ?_) j)
        (fun i => Fin.cases (fun e => ?_) (fun j e => ?_) j) i
      · exact absurd (congrArg Subtype.val e) Sum.inl_ne_inr
      · exact absurd (congrArg Subtype.val e) Sum.inr_ne_inl
      · exact congrArg Fin.succ (Sum.inr_injective (congrArg Subtype.val e))
    · rintro ⟨i | j, h⟩
      · refine ⟨0, Subtype.ext ?_⟩
        have := h 0 (mem_singleton_self 0)
        exact congrArg Sum.inl (Fin.ext this).symm
      · exact ⟨j.succ, rfl⟩
  have f1 : (cross n).fib {1} o = n + 1 := by
    unfold Model.fib fiber
    simp only [(cross n).key_eq]
    rw [← Fintype.card_subtype]
    refine (Fintype.card_congr (α := Fin (n + 1)) ?_).symm.trans (Fintype.card_fin _)
    refine Equiv.ofBijective (fun i => ⟨(Sum.inl i : Fin (n + 1) ⊕ Fin n),
      fun v hv => by rw [mem_singleton.mp hv]; rfl⟩) ⟨?_, ?_⟩
    · exact fun i j e => Sum.inl_injective (congrArg Subtype.val e)
    · rintro ⟨i | j, h⟩
      · exact ⟨i, rfl⟩
      · exact absurd (h 1 (mem_singleton_self 1)) (Nat.succ_ne_zero _)
  refine le_trans (le_of_eq ?_) (single_le_sum
    (f := fun x => ∏ A, ((cross n).fib A x : ℝ) ^ pairTwo A)
    (fun y _ => prod_nonneg fun A _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (mem_univ o))
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [(cross n).prod_fib, form, pairTwo_sum, f0, f1]
  push_cast
  rw [show 2 * log ((n : ℝ) + 1) + 2 * log ((n : ℝ) + 1) = ((4 : ℕ) : ℝ) * log ((n : ℝ) + 1) by
    push_cast; ring, Real.exp_nat_mul, Real.exp_log hn]

/-! ### Validity as a comparison of fiber sizes -/

theorem cost_le_weight (S : Schema V) (a : Finset V → ℝ) : cost S a ≤ weight1 a := by
  refine cost_le fun U _ => ?_
  rw [gain, ← sum_neg_distrib, weight1]
  refine (sum_le_sum fun A _ => neg_le_abs (a A)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _

theorem Model.Table.normalized {M : Model S} (h : M.Table) (a : Finset V → ℝ) (l : ℝ) :
    M.moment a l = (M.rows : ℝ)⁻¹ * ∑ x, ∏ A, ((M.fib A x : ℝ) / M.rows) ^ (l * a A) := by
  have hm : (0 : ℝ) < M.rows := by exact_mod_cast M.rows_pos
  rw [Model.moment, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [h x]
  change (M.rows : ℝ)⁻¹ * _ = _
  congr 1
  rw [form, mul_sum, exp_sum]
  refine prod_congr rfl fun A _ => ?_
  have hf : (0 : ℝ) < M.fib A x := by exact_mod_cast M.fib_pos A x
  rw [Real.rpow_def_of_pos (div_pos hf hm), Real.log_div hf.ne' hm.ne', h.fib_log]
  congr 1
  ring

/-- With a small enough parameter the normalized comparison on tables is
equivalent to validity of the entropy inequality. -/
theorem validity_test (a : Finset V → ℝ) {l : ℝ} (hl : 0 < l) (small : l * weight1 a ≤ 1) :
    Valid S a ↔ ∀ M : Model S, M.Table →
      (M.rows : ℝ)⁻¹ * ∑ x, ∏ A, ((M.fib A x : ℝ) / M.rows) ^ (l * a A) ≤ 1 := by
  have t := (one_observation (S := S) (a := a) hl).out 0 2
  have c : l * cost S a ≤ 1 := (mul_le_mul_of_nonneg_left (cost_le_weight S a) hl.le).trans small
  rw [← and_iff_left (a := Valid S a) c, t]
  exact forall_congr' fun M => imp_congr_right fun h => by rw [h.normalized]

/-- With small coefficients the entropy term decides the exponent. -/
theorem entropy_term_wins (ne : cl S ∅ ≠ univ) (small : weight1 a < 1 / 2) :
    topCost S a < 1 - unitMin S a ∧ exponent S a = (∑ A, a A) + (1 - unitMin S a) := by
  have m : unitMin S a ≤ weight1 a := by
    refine ((unitMin_least ne a).2 ⟨_, share_mem (closed_cl S ∅) ne, share_univ ne, rfl⟩).trans ?_
    refine sum_le_sum fun A _ => ?_
    unfold share
    split
    · simp
    · rw [mul_one]
      exact le_abs_self _
  have t : topCost S a ≤ weight1 a := by
    obtain ⟨⟨U, hU, _, eU⟩, _⟩ := topCost_greatest ne a
    rw [eU]
    exact (gain_le_cost a hU).trans (cost_le_weight S a)
  have lt : topCost S a < 1 - unitMin S a := by linarith
  exact ⟨lt, by rw [exponent, max_eq_left lt.le]⟩

theorem unitMin_smul (ne : cl S ∅ ≠ univ) (a : Finset V → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    unitMin S (l • a) = l * unitMin S a := by
  obtain ⟨⟨h, hh, h1, e⟩, low⟩ := unitMin_least ne a
  refine (unitMin_least ne (l • a)).unique ⟨⟨h, hh, h1, by rw [form_smul_left, e]⟩, ?_⟩
  rintro _ ⟨g, hg, g1, rfl⟩
  rw [form_smul_left]
  exact mul_le_mul_of_nonneg_left (low ⟨g, hg, g1, rfl⟩) hl

end Deviation
