import Several

/-! If every form is valid on its own, the simultaneous price is a finite
linear program over the listed closures, and the lower tail has a constant
prefactor. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Deviation

variable {V : Type} [Fintype V] {S : Schema V}
variable {J : Type} [Fintype J] [Nonempty J] {F : J → Finset V → ℝ}

theorem maxValid_of_valid (h : ∀ j, Valid S (F j)) : MaxValid S F := fun g hg => by
  obtain ⟨j⟩ := ‹Nonempty J›
  exact ⟨j, valid_iff.mp (h j) g hg⟩

/-- With valid forms the entropy part can be taken to be zero. -/
theorem price_valid (h : ∀ j, Valid S (F j)) :
    IsGreatest {b | ∃ d, Incr S d ∧ d univ ≤ 1 ∧ ∀ j, b ≤ -form (F j) d} (price S F) := by
  have lub := (price_formula (maxValid_of_valid h)).2
  have cont : Continuous (common F) := Continuous.finset_inf'_apply _ fun j _ =>
    (continuous_form (F j)).neg
  obtain ⟨d, ⟨hd, d1⟩, mx⟩ := (small_compact S 1).exists_isMaxOn
    ⟨0, incr_zero S, zero_le_one⟩ cont.continuousOn
  have low : common F d ≤ price S F := lub.1 ⟨0, cone_zero S, d, hd, d1, by rw [zero_add]⟩
  have high : price S F ≤ common F d := by
    refine lub.2 ?_
    rintro _ ⟨g, hg, e, he, e1, rfl⟩
    refine le_trans (le_inf' _ _ fun j _ => (inf'_le _ (mem_univ j)).trans ?_) (mx ⟨he, e1⟩)
    rw [form_add]
    linarith [valid_iff.mp (h j) g hg]
  refine ⟨⟨d, hd, d1, fun j => high.trans (inf'_le _ (mem_univ j))⟩, ?_⟩
  rintro b ⟨e, he, e1, hb⟩
  have a : b ≤ common F e := le_inf' _ _ fun j _ => hb j
  exact a.trans (lub.1 ⟨0, cone_zero S, e, he, e1, by rw [zero_add]⟩)

/-- The closures of the listed terms, together with the bottom and the top. -/
def listed (S : Schema V) (F : J → Finset V → ℝ) : Finset (Finset V) :=
  insert (cl S ∅) (insert univ ((univ.filter fun A => ∃ j, F j A ≠ 0).image (cl S)))

/-- Feasible points of the finite linear program. The variables are `b` and
one value `e C` for each listed closure. -/
structure Feasible (S : Schema V) (F : J → Finset V → ℝ) (b : ℝ) (e : listed S F → ℝ) : Prop where
  bottom : ∀ C, C.1 = cl S ∅ → e C = 0
  lower : ∀ C, 0 ≤ e C
  upper : ∀ C, e C ≤ 1
  order : ∀ C D, C.1 ⊆ D.1 → e C ≤ e D
  value : ∀ j, b ≤ -∑ C : listed S F, (∑ A with cl S A = C.1, F j A) * e C

theorem listed_closed {C : Finset V} (h : C ∈ listed S F) : Closed S C := by
  rcases mem_insert.mp h with rfl | h
  · exact closed_cl S ∅
  rcases mem_insert.mp h with rfl | h
  · exact closed_univ'
  · obtain ⟨A, _, rfl⟩ := mem_image.mp h
    exact closed_cl S A

theorem listed_form (j : J) (d : Finset V → ℝ) (hd : ∀ A, d (cl S A) = d A) :
    ∑ C : listed S F, (∑ A with cl S A = C.1, F j A) * d C.1 = form (F j) d := by
  rw [sum_coe_sort (listed S F) fun C => (∑ A with cl S A = C, F j A) * d C, form,
    ← sum_filter_add_sum_filter_not univ (fun A => cl S A ∈ listed S F)]
  have z : ∑ A with ¬cl S A ∈ listed S F, F j A * d A = 0 := by
    refine sum_eq_zero fun A hA => ?_
    have : F j A = 0 := by
      by_contra n
      exact (mem_filter.mp hA).2 (mem_insert_of_mem (mem_insert_of_mem
        (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ A, j, n⟩))))
    rw [this, zero_mul]
  rw [z, add_zero, ← sum_fiberwise_of_maps_to (s := univ.filter fun A => cl S A ∈ listed S F)
    (t := listed S F) (g := cl S) fun A hA => (mem_filter.mp hA).2]
  refine sum_congr rfl fun C hC => ?_
  rw [sum_mul]
  have e : (univ.filter fun A => cl S A ∈ listed S F).filter (fun A => cl S A = C) =
      univ.filter fun A => cl S A = C := by
    ext A
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => h ▸ hC
  rw [e]
  exact sum_congr rfl fun A hA => by rw [← (mem_filter.mp hA).2, hd]

/-- Values on the listed closures extend to an increasing profile. -/
def extend (e : listed S F → ℝ) (A : Finset V) : ℝ :=
  (univ.filter fun C : listed S F => C.1 ⊆ cl S A).sup'
    ⟨⟨cl S ∅, mem_insert_self _ _⟩, mem_filter.mpr ⟨mem_univ _, cl_mono (empty_subset A)⟩⟩ e

theorem extend_listed {b : ℝ} {e : listed S F → ℝ} (h : Feasible S F b e) (C : listed S F) :
    extend e C.1 = e C := by
  refine le_antisymm (sup'_le _ _ fun D hD => h.order D C ?_) (le_sup' e ?_)
  · have := (mem_filter.mp hD).2
    rwa [cl_eq (listed_closed C.2)] at this
  · exact mem_filter.mpr ⟨mem_univ _, subset_cl S _⟩

theorem extend_incr {b : ℝ} {e : listed S F → ℝ} (h : Feasible S F b e) :
    Incr S (extend e) := by
  refine ⟨?_, fun A B s => ?_, fun A => ?_⟩
  · refine le_antisymm (sup'_le _ _ fun D hD => ?_) ?_
    · have s := (mem_filter.mp hD).2
      exact (h.bottom D (s.antisymm (cl_min (listed_closed D.2) (empty_subset _)))).le
    · refine (h.lower ⟨cl S ∅, mem_insert_self _ _⟩).trans (le_sup' e ?_)
      exact mem_filter.mpr ⟨mem_univ _, subset_rfl⟩
  · refine sup'_le _ _ fun D hD => le_sup' e (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    exact (mem_filter.mp hD).2.trans (cl_mono s)
  · unfold extend
    simp only [cl_cl]

/-- **Theorem 4**, last statement: for valid forms the price is the value of a
finite linear program. -/
theorem price_program (h : ∀ j, Valid S (F j)) :
    IsGreatest {b | ∃ e, Feasible S F b e} (price S F) := by
  obtain ⟨⟨d, hd, d1, hb⟩, up⟩ := price_valid h
  constructor
  · refine ⟨fun C => d C.1, ⟨fun C hC => ?_, fun C => hd.nonneg _, fun C => (hd.le_top _).trans d1,
      fun C D s => hd.mono s, fun j => ?_⟩⟩
    · rw [hC, hd.flat, hd.zero]
    · rw [listed_form j d hd.flat]
      exact hb j
  · rintro b ⟨e, he⟩
    refine up ⟨extend e, extend_incr he, ?_, fun j => ?_⟩
    · have := extend_listed he ⟨univ, mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [this]
      exact he.upper _
    · rw [← listed_form j _ (extend_incr he).flat]
      simp only [extend_listed he]
      exact he.value j

/-- The lower tail estimate with a constant prefactor. -/
theorem several_tail_bounds (h : ∀ j, Valid S (F j)) (hc : 0 < price S F) :
    ∃ C > 0, ∀ t > 0, C * exp (-t / price S F) ≤ topTables S F t ∧
      topTables S F t ≤ topLaws S F t ∧ topLaws S F t ≤ exp (-t / price S F) := by
  obtain ⟨⟨d, hd, d1, hb⟩, _⟩ := price_valid h
  let B := ∑ j, weight1 (F j) * slack S
  have hB : 0 ≤ B := sum_nonneg fun j _ => mul_nonneg (weight1_nonneg _) (slack_nonneg S)
  refine ⟨exp (-(B / price S F + slack S)), exp_pos _, fun t ht => ⟨?_, topTables_le_laws t,
    topLaws_le (maxValid_of_valid h) hc t⟩⟩
  let T := (t + B) / price S F
  have hT : 0 ≤ T := div_nonneg (add_nonneg ht.le hB) hc.le
  obtain ⟨M, x, tab, near⟩ := spike (hd.smul hT)
  have event : M.top F x ≤ -t := by
    refine sup'_le _ _ fun j _ => ?_
    have n := (abs_le.mp (form_near (a := F j) near)).2
    rw [form_smul] at n
    have a := mul_le_mul_of_nonneg_left (hb j) hT
    have b : T * price S F = t + B := div_mul_cancel₀ _ hc.ne'
    have c := single_le_sum (f := fun j => weight1 (F j) * slack S)
      (fun j _ => mul_nonneg (weight1_nonneg _) (slack_nonneg S)) (mem_univ j)
    change _ ≤ B at c
    linarith
  refine le_trans ?_ (le_topTables tab t)
  refine le_trans ?_ (M.prob_ge event)
  rw [M.p_eq_exp, ← exp_add, exp_le_exp]
  have u := (abs_le.mp (near univ)).2
  have b : (T • d) univ ≤ T := mul_le_of_le_one_right hT d1
  have e : T = t / price S F + B / price S F := add_div _ _ _
  rw [neg_div]
  linarith

end Deviation
