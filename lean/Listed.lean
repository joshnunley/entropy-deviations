import Flow
import Moment

/-! Section 3: the price needs only the closures of the listed terms. It is
the source capacity minus a minimum cut on them, and a maximum flow gives a
certificate. A minimum cut also gives a small table with one exceptional row. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation

variable {V : Type} [Fintype V] {S : Schema V} {a : Finset V → ℝ}

theorem ite_change {p q : Prop} {i : Decidable p} {j : Decidable q} (h : p ↔ q) {x y z w : ℝ}
    (e : x = y) (f : z = w) : @ite ℝ p i x z = @ite ℝ q j y w := by
  subst e f
  exact if_congr h rfl rfl

/-- The distinct closures of the listed terms, other than the closure of ∅. -/
def terms (S : Schema V) (a : Finset V → ℝ) : Finset (Finset V) :=
  ((univ.filter fun A => a A ≠ 0).image (cl S)).erase (cl S ∅)

/-- Vertices of the network, ordered by inclusion. -/
abbrev Term (S : Schema V) (a : Finset V → ℝ) := {C : Finset V // C ∈ terms S a}

/-- The weight of a closed set: its combined negated coefficient. -/
def heft (S : Schema V) (a : Finset V → ℝ) (C : Term S a) : ℝ := -∑ A with cl S A = C.1, a A

theorem Term.closed (C : Term S a) : Closed S C.1 := by
  obtain ⟨A, _, e⟩ := mem_image.mp (mem_of_mem_erase C.2)
  exact e ▸ closed_cl S A

theorem mem_terms {A : Finset V} (h : a A ≠ 0) (n : cl S A ≠ cl S ∅) : cl S A ∈ terms S a :=
  mem_erase.mpr ⟨n, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ A, h⟩)⟩

theorem mem_terms_iff {C : Finset V} :
    C ∈ terms S a ↔ C ≠ cl S ∅ ∧ ∃ A, a A ≠ 0 ∧ cl S A = C := by
  simp [terms]

/-- A family of closed sets has the weight of its listed members. -/
theorem gain_listed {U : Finset (Finset V)} (hU : cl S ∅ ∉ U) :
    gain S a U = ∑ C with C.1 ∈ U, heft S a C := by
  unfold gain heft
  rw [sum_neg_distrib, neg_inj]
  rw [← sum_filter_add_sum_filter_not (univ.filter fun A => cl S A ∈ U) fun A => a A ≠ 0]
  have z : ∑ A ∈ (univ.filter fun A => cl S A ∈ U).filter (fun A => ¬a A ≠ 0), a A = 0 :=
    sum_eq_zero fun A hA => not_not.mp (mem_filter.mp hA).2
  rw [z, add_zero]
  have r (C : Term S a) : ∑ A with cl S A = C.1, a A =
      ∑ A ∈ (univ.filter fun A => cl S A = C.1).filter (fun A => a A ≠ 0), a A :=
    (sum_filter_ne_zero _).symm
  simp only [r]
  symm
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨C, hC, e, n⟩
      exact ⟨e ▸ hC, n⟩
    · rintro ⟨h, n⟩
      exact ⟨⟨cl S A, mem_terms n fun e => hU (e ▸ h)⟩, h, rfl, n⟩
  · intro C _ D _ ne
    refine disjoint_left.mpr fun A hA hD => ne (Subtype.ext ?_)
    rw [← (mem_filter.mp (mem_filter.mp hA).1).2, (mem_filter.mp (mem_filter.mp hD).1).2]

/-- Upward closure of a listed choice among all closed sets. -/
def spread (U : Finset (Term S a)) : Finset (Finset V) :=
  univ.filter fun D => Closed S D ∧ ∃ C ∈ U, C.1 ⊆ D

theorem spread_family (U : Finset (Term S a)) : UpFamily S (spread U) := by
  refine ⟨fun C hC => (mem_filter.mp hC).2.1, fun C hC D hD s => ?_, fun h => ?_⟩
  · obtain ⟨_, _, E, hE, t⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨mem_univ D, hD, E, hE, t.trans s⟩
  · obtain ⟨_, _, E, _, t⟩ := mem_filter.mp h
    exact (mem_erase.mp E.2).1 (t.antisymm (cl_min E.closed (empty_subset _)))

/-- Upward closure adds no omitted listed set. -/
theorem spread_listed {U : Finset (Term S a)} (hU : Up U) (C : Term S a) :
    C.1 ∈ spread U ↔ C ∈ U := by
  constructor
  · intro h
    obtain ⟨_, _, E, hE, t⟩ := mem_filter.mp h
    exact hU hE t
  · exact fun h => mem_filter.mpr ⟨mem_univ _, C.closed, C, h, subset_rfl⟩

theorem gain_spread {U : Finset (Term S a)} (hU : Up U) :
    gain S a (spread U) = ∑ C ∈ U, heft S a C := by
  rw [gain_listed (spread_family U).bottom]
  refine sum_congr ?_ fun _ _ => rfl
  ext C
  simp [spread_listed hU]

/-- Only the listed sets are needed for the price (3). -/
theorem cost_listed (S : Schema V) (a : Finset V → ℝ) : cost S a = closureMax (heft S a) := by
  obtain ⟨⟨W, hW, eW⟩, up⟩ := closureMax_greatest (heft S a)
  refine le_antisymm (cost_le fun U hU => ?_) ?_
  · rw [gain_listed hU.bottom]
    refine up ⟨_, fun C D hC s => ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ D, hU.up _ (mem_filter.mp hC).2 _ D.closed s⟩
  · rw [eW, ← gain_spread hW]
    exact gain_le_cost a (spread_family W)

/-- **Section 3**: the price is the source capacity minus the minimum cut of
the network on the listed closures. -/
theorem cost_cut (S : Schema V) (a : Finset V → ℝ) :
    IsLeast (Set.range (capacity (heft S a))) (supply0 (heft S a) - cost S a) := by
  rw [cost_listed]
  exact min_cut _

/-- The source side of a minimum cut selects an upward closed family of
listed sets whose weight is the price. -/
theorem cut_selection {U : Finset (Term S a)}
    (h : ∀ W, capacity (heft S a) U ≤ capacity (heft S a) W) :
    Up U ∧ ∑ C ∈ U, heft S a C = cost S a ∧ gain S a (spread U) = cost S a := by
  obtain ⟨hU, e⟩ := min_cut_selects _ h
  rw [cost_listed]
  exact ⟨hU, e, (gain_spread hU).trans e⟩

/-- Every maximum flow gives nonnegative transfers on strict inclusions
which certify the price: the positive residuals add up to it. At a vertex of
positive weight the residual is the unused source capacity and at a vertex
of negative weight minus the unused sink capacity, by `Flow`. -/
theorem flow_certificate {f : Term S a → Term S a → ℝ} (F : Flow (heft S a) f)
    (mx : ∀ g, Flow (heft S a) g → flowValue (heft S a) g ≤ flowValue (heft S a) f) :
    ∑ C, max 0 (rest (heft S a) f C) = cost S a := by
  obtain ⟨U, hU, e⟩ := max_flow_certifies F mx
  rw [cost_listed]
  refine le_antisymm (e ▸ (closureMax_greatest _).2 ⟨U, hU, rfl⟩) ?_
  obtain ⟨W, hW, eW⟩ := (closureMax_greatest (heft S a)).1
  rw [eW]
  exact up_le_positive F.nonneg F.strict hW

theorem exists_certificate (S : Schema V) (a : Finset V → ℝ) :
    ∃ f : Term S a → Term S a → ℝ, Flow (heft S a) f ∧
      ∑ C, max 0 (rest (heft S a) f C) = cost S a := by
  obtain ⟨f, F, mx⟩ := exists_max_flow (heft S a)
  exact ⟨f, F, flow_certificate F mx⟩

/-! ### The table read off from a cut -/

/-- The omitted listed sets together with the closure of ∅. -/
def omitted (U : Finset (Term S a)) : Finset (Finset V) :=
  insert (cl S ∅) ((univ.filter fun C => C ∉ U).image Subtype.val)

/-- The maximal ones among them. -/
def tops (U : Finset (Term S a)) : Finset (Finset V) :=
  (omitted U).filter fun C => ∀ D ∈ omitted U, C ⊆ D → D = C

theorem mem_omitted {U : Finset (Term S a)} {C : Finset V} :
    C ∈ omitted U ↔ C = cl S ∅ ∨ ∃ h : C ∈ terms S a, (⟨C, h⟩ : Term S a) ∉ U := by
  simp [omitted]

theorem mem_tops {U : Finset (Term S a)} {C : Finset V} :
    C ∈ tops U ↔ C ∈ omitted U ∧ ∀ D ∈ omitted U, C ⊆ D → D = C := by
  simp [tops]

theorem omitted_closed {U : Finset (Term S a)} {C : Finset V} (h : C ∈ omitted U) :
    Closed S C := by
  rcases mem_insert.mp h with rfl | h
  · exact closed_cl S ∅
  · obtain ⟨D, _, rfl⟩ := mem_image.mp h
    exact Term.closed D

theorem exists_top {U : Finset (Term S a)} {C : Finset V} (h : C ∈ omitted U) :
    ∃ D ∈ tops U, C ⊆ D := by
  obtain ⟨D, hD, m⟩ := exists_max_image ((omitted U).filter fun D => C ⊆ D) card
    ⟨C, mem_filter.mpr ⟨h, subset_rfl⟩⟩
  obtain ⟨hD, s⟩ := mem_filter.mp hD
  refine ⟨D, mem_filter.mpr ⟨hD, fun E hE t => ?_⟩, s⟩
  exact (eq_of_subset_of_card_le t (m E (mem_filter.mpr ⟨hE, s.trans t⟩))).symm

theorem tops_nonempty (U : Finset (Term S a)) : (tops U).Nonempty := by
  obtain ⟨D, hD, _⟩ := exists_top (mem_insert_self _ _ : cl S ∅ ∈ omitted U)
  exact ⟨D, hD⟩

/-- For a nonempty selection the maximal omitted sets are proper. -/
theorem tops_proper {U : Finset (Term S a)} (hU : Up U) (n : U.Nonempty) {C : Finset V}
    (h : C ∈ tops U) : C ≠ univ := by
  rintro rfl
  obtain ⟨E, hE⟩ := n
  rcases mem_insert.mp (mem_filter.mp h).1 with e | h
  · refine (mem_erase.mp E.2).1 ?_
    exact (e ▸ subset_univ E.1 : E.1 ⊆ cl S ∅).antisymm (cl_min E.closed (empty_subset _))
  · obtain ⟨D, hD, e⟩ := mem_image.mp h
    exact (mem_filter.mp hD).2 (hU hE (show E.1 ⊆ D.1 from e ▸ subset_univ _))

/-- Their downward closure covers exactly the omitted listed sets. -/
theorem tops_cover {U : Finset (Term S a)} (hU : Up U) (C : Term S a) :
    (∃ D ∈ tops U, C.1 ⊆ D) ↔ C ∉ U := by
  constructor
  · rintro ⟨D, hD, s⟩ hC
    rcases mem_insert.mp (mem_filter.mp hD).1 with rfl | h
    · exact (mem_erase.mp C.2).1 (s.antisymm (cl_min C.closed (empty_subset _)))
    · obtain ⟨E, hE, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hE).2 (hU hC s)
  · intro h
    exact exists_top (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ C, h⟩)))

/-! ### One exceptional row -/

/-- The table of Section 2.3: the all-zero row and, for each listed proper
closed set, `M` rows which vanish exactly on it. -/
def comb (T : Finset (Finset V)) (hT : ∀ C ∈ T, Closed S C) (hp : ∀ C ∈ T, C ≠ univ) (M : ℕ) :
    Model S where
  Ω := Option (T × Fin M)
  α := Option (T × Fin M)
  fin := inferInstance
  row x v := x.bind fun z => if v ∈ z.1.1 then none else some z
  distinct := by
    have out (z : T × Fin M) : ∃ v, v ∉ z.1.1 := by
      by_contra h
      push Not at h
      exact hp _ z.1.2 (eq_univ_iff_forall.mpr h)
    rintro (_ | x) (_ | y) e
    · rfl
    · obtain ⟨v, hv⟩ := out y
      simpa [hv] using congrFun e v
    · obtain ⟨v, hv⟩ := out x
      simpa [hv] using congrFun e v
    · obtain ⟨v, hv⟩ := out x
      have := congrFun e v
      simp only [Option.bind_some, if_neg hv] at this
      split at this
      · exact absurd this (by simp)
      · exact this
  obeys := by
    have key : ∀ x y : Option (T × Fin M), x ≠ y → ∃ C, Closed S C ∧ ∀ v,
        ((x.bind fun z => if v ∈ z.1.1 then none else some z) =
          (y.bind fun z => if v ∈ z.1.1 then none else some z)) ↔ v ∈ C := by
      rintro (_ | x) (_ | y) n
      · exact absurd rfl n
      · exact ⟨y.1.1, hT _ y.1.2, fun v => by by_cases h : v ∈ y.1.1 <;> simp [h]⟩
      · exact ⟨x.1.1, hT _ x.1.2, fun v => by by_cases h : v ∈ x.1.1 <;> simp [h]⟩
      · refine ⟨x.1.1 ∩ y.1.1, fun d hd s => subset_inter (hT _ x.1.2 d hd (s.trans inter_subset_left))
          (hT _ y.1.2 d hd (s.trans inter_subset_right)), fun v => ?_⟩
        have ne : x ≠ y := fun e => n (congrArg some e)
        by_cases h : v ∈ x.1.1 <;> by_cases g : v ∈ y.1.1 <;> simp [h, g, ne]
    intro d hd x y h v hv
    by_cases e : x = y
    · rw [e]
    obtain ⟨C, cC, ag⟩ := key x y e
    exact (ag v).mpr (cC d hd (fun u hu => (ag u).mp (h u hu)) hv)
  p := uniform _
  law := uniform_law _
  pos := uniform_pos

variable {T : Finset (Finset V)} {hT : ∀ C ∈ T, Closed S C} {hp : ∀ C ∈ T, C ≠ univ}

theorem comb_card (M : ℕ) : Fintype.card (comb T hT hp M).Ω = 1 + T.card * M := by
  change Fintype.card (Option (T × Fin M)) = _
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, add_comm]

/-- The all-zero row. -/
def comb0 (T : Finset (Finset V)) (hT : ∀ C ∈ T, Closed S C) (hp : ∀ C ∈ T, C ≠ univ) (M : ℕ) :
    (comb T hT hp M).Ω := (none : Option (T × Fin M))

theorem comb_mass (M : ℕ) (A : Finset V) :
    mass (comb T hT hp M).p ((comb T hT hp M).key A) (comb0 T hT hp M) =
      (1 + (T.filter fun C => A ⊆ C).card * M) / (1 + T.card * M : ℝ) := by
  have k (z : T × Fin M) : (comb T hT hp M).key A (some z : Option (T × Fin M)) =
      (comb T hT hp M).key A (comb0 T hT hp M) ↔ A ⊆ z.1.1 := by
    refine ((comb T hT hp M).key_eq).trans (forall_congr' fun v => imp_congr_right fun _ => ?_)
    change ((some z).bind fun z => if v ∈ z.1.1 then none else some z) = none ↔ _
    by_cases h : v ∈ z.1.1 <;> simp [h]
  have pe : ∀ x, (comb T hT hp M).p x = (1 + T.card * M : ℝ)⁻¹ := by
    intro x
    change ((Fintype.card (comb T hT hp M).Ω : ℝ))⁻¹ = _
    rw [comb_card]
    push_cast
    rfl
  have t : mass (comb T hT hp M).p ((comb T hT hp M).key A) (comb0 T hT hp M) =
      (1 + T.card * M : ℝ)⁻¹ +
        ∑ C : T, ∑ _i : Fin M, if A ⊆ C.1 then (1 + T.card * M : ℝ)⁻¹ else 0 := by
    unfold mass
    refine (Fintype.sum_option _).trans (congrArg₂ _ ((if_pos rfl).trans (pe _)) ?_)
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun C _ => sum_congr rfl fun i _ => ite_change (k (C, i)) (pe _) rfl
  rw [t]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_coe_sort T fun C => (M : ℝ) * if A ⊆ C then (1 + T.card * M : ℝ)⁻¹ else 0, ← mul_sum,
    ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  ring

/-- The losses at the exceptional row: all of `log m` if no chosen set
contains `A`, and at most `log k` otherwise. -/
theorem comb_loss {M : ℕ} (hM : 1 ≤ M) (A : Finset V) :
    ((∀ C ∈ T, ¬A ⊆ C) → (comb T hT hp M).s (comb0 T hT hp M) A = log (1 + T.card * M)) ∧
    ((∃ C ∈ T, A ⊆ C) → (comb T hT hp M).s (comb0 T hT hp M) A ∈ Set.Icc 0 (log T.card)) := by
  constructor
  · intro h
    rw [Model.s, loss, comb_mass, filter_false_of_mem h, card_empty]
    simp
  · rintro ⟨C, hC, s⟩
    refine ⟨((comb T hT hp M).s_incr _).nonneg A, ?_⟩
    have k1 : (1 : ℝ) ≤ T.card := by exact_mod_cast card_pos.mpr ⟨C, hC⟩
    have j1 : (1 : ℝ) ≤ (T.filter fun C => A ⊆ C).card := by
      exact_mod_cast card_pos.mpr ⟨C, mem_filter.mpr ⟨hC, s⟩⟩
    have m1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [Model.s, loss, comb_mass, ← Real.log_inv, inv_div]
    refine Real.log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr ?_)
    have : (T.card : ℝ) * M ≤ T.card * ((T.filter fun C => A ⊆ C).card * M) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith

/-- Equation (8) for the small table read off from a minimum cut. Its size
is one plus `M` for every maximal omitted set, and the observed form at the
exceptional row is at most `-c log m + (∑|a|) log k`. -/
theorem cut_table {U : Finset (Term S a)} (hU : Up U) (n : U.Nonempty) {M : ℕ} (hM : 1 ≤ M) :
    ∃ (R : Model S) (x : R.Ω), R.Table ∧ Fintype.card R.Ω = 1 + (tops U).card * M ∧
      (∀ C ∈ U, ∀ A, cl S A = C.1 → R.s x A = log (Fintype.card R.Ω)) ∧
      (∀ A, a A ≠ 0 → (∀ C ∈ U, cl S A ≠ C.1) → R.s x A ∈ Set.Icc 0 (log (tops U).card)) ∧
      form a (R.s x) ≤ -(∑ C ∈ U, heft S a C) * log (Fintype.card R.Ω) +
        weight1 a * log (tops U).card := by
  let R := comb (S := S) (tops U) (fun C hC => omitted_closed (mem_filter.mp hC).1)
    (fun C hC => tops_proper hU n hC) M
  let x : R.Ω := comb0 _ _ _ M
  have card : (Fintype.card R.Ω : ℝ) = 1 + (tops U).card * M := by
    rw [comb_card]
    push_cast
    rfl
  have le (A C : Finset V) (hC : C ∈ tops U) : A ⊆ C ↔ cl S A ⊆ C :=
    ⟨cl_min (omitted_closed (mem_filter.mp hC).1), (subset_cl S A).trans⟩
  have sel : ∀ C ∈ U, ∀ A, cl S A = C.1 → R.s x A = log (Fintype.card R.Ω) := by
    intro C hC A e
    rw [card]
    refine (comb_loss hM A).1 fun D hD s => ?_
    rw [le A D hD, e] at s
    exact (tops_cover hU C).mp ⟨D, hD, s⟩ hC
  have om : ∀ A, a A ≠ 0 → (∀ C ∈ U, cl S A ≠ C.1) →
      R.s x A ∈ Set.Icc 0 (log (tops U).card) := by
    intro A nz h
    refine (comb_loss hM A).2 ?_
    by_cases b : cl S A = cl S ∅
    · obtain ⟨D, hD, s⟩ := exists_top (mem_insert_self _ _ : cl S ∅ ∈ omitted U)
      exact ⟨D, hD, (le A D hD).mpr (b ▸ s)⟩
    · obtain ⟨D, hD, s⟩ := (tops_cover hU ⟨_, mem_terms nz b⟩).mpr fun m => h _ m rfl
      exact ⟨D, hD, (le A D hD).mpr s⟩
  refine ⟨R, x, fun _ => rfl, comb_card M, sel, om, ?_⟩
  have k0 : 0 ≤ log (tops U).card :=
    Real.log_nonneg (by exact_mod_cast card_pos.mpr (tops_nonempty U))
  have near : ∀ A, a A * R.s x A ≤ a A * (level S (spread U) A * log (Fintype.card R.Ω)) +
      |a A| * log (tops U).card := by
    intro A
    by_cases nz : a A = 0
    · simp [nz]
    by_cases h : ∃ C ∈ U, cl S A = C.1
    · obtain ⟨C, hC, e⟩ := h
      rw [sel C hC A e, level, e, if_pos ((spread_listed hU C).mpr hC), one_mul]
      linarith [mul_nonneg (abs_nonneg (a A)) k0]
    · push Not at h
      have b := om A nz h
      have z : cl S A ∉ spread U := by
        intro m
        by_cases o : cl S A = cl S ∅
        · exact (spread_family U).bottom (o ▸ m)
        · have := (spread_listed hU ⟨_, mem_terms nz o⟩).mp m
          exact h _ this rfl
      rw [level, if_neg z, zero_mul, mul_zero, zero_add]
      calc _ ≤ |a A| * R.s x A := mul_le_mul_of_nonneg_right (le_abs_self _) b.1
        _ ≤ _ := mul_le_mul_of_nonneg_left b.2 (abs_nonneg _)
  refine (sum_le_sum fun A _ => near A).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  refine add_le_add (le_of_eq ?_) le_rfl
  rw [← gain_spread hU, ← form_level, neg_neg, form, sum_mul]
  exact sum_congr rfl fun A _ => by ring

/-! ### Binary coordinates -/

/-- Without dependencies, arbitrary probabilities on binary rows: weight `e`
on the zero row and the rest spread evenly over the indicators of the
complements of the chosen sets. -/
def binary (T : Finset (Finset V)) (n : T.Nonempty) (hp : ∀ C ∈ T, C ≠ univ) {e : ℝ}
    (h0 : 0 < e) (h1 : e < 1) : Model (∅ : Schema V) where
  Ω := Option T
  α := Bool
  fin := inferInstance
  row x v := x.elim false fun C => decide (v ∉ C.1)
  distinct := by
    have out (C : T) : ∃ v, v ∉ C.1 := by
      by_contra h
      push Not at h
      exact hp _ C.2 (eq_univ_iff_forall.mpr h)
    rintro (_ | x) (_ | y) e
    · rfl
    · obtain ⟨v, hv⟩ := out y
      simpa [hv] using congrFun e v
    · obtain ⟨v, hv⟩ := out x
      simpa [hv] using congrFun e v
    · refine congrArg some (Subtype.ext (Finset.ext fun v => ?_))
      have := congrFun e v
      simpa [not_iff_not] using this
  obeys _ hd := absurd hd (Set.notMem_empty _)
  p x := x.elim e fun _ => (1 - e) / T.card
  law := by
    have k : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr n
    refine ⟨?_, ?_⟩
    · rintro (_ | _)
      · exact h0.le
      · exact div_nonneg (by linarith) k.le
    · rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, sum_const, card_univ, Fintype.card_coe,
        nsmul_eq_mul]
      rw [mul_div_cancel₀ _ k.ne']
      ring
  pos := by
    have k : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr n
    rintro (_ | _)
    · exact h0
    · exact div_pos (by linarith) k

/-- The selected losses are `log (1/e)` and the others at most `log k`, for
every `e` between zero and one. -/
theorem binary_loss (n : T.Nonempty) (hp : ∀ C ∈ T, C ≠ univ) {e : ℝ} (h0 : 0 < e) (h1 : e < 1)
    (A : Finset V) :
    ((∀ C ∈ T, ¬A ⊆ C) → (binary T n hp h0 h1).s (none : Option T) A = log (1 / e)) ∧
    ((∃ C ∈ T, A ⊆ C) → (binary T n hp h0 h1).s (none : Option T) A ∈ Set.Icc 0 (log T.card)) := by
  let R := binary T n hp h0 h1
  have k : (1 : ℝ) ≤ T.card := by exact_mod_cast card_pos.mpr n
  have q (C : T) : R.key A (some C : Option T) = R.key A (none : Option T) ↔ A ⊆ C.1 := by
    refine (R.key_eq).trans (forall_congr' fun v => imp_congr_right fun _ => ?_)
    change decide (v ∉ C.1) = false ↔ _
    simp
  have m : mass R.p (R.key A) (none : Option T) = e +
      ∑ C : T, if A ⊆ C.1 then (1 - e) / T.card else 0 := by
    unfold mass
    refine (Fintype.sum_option _).trans (congrArg₂ _ (if_pos rfl) ?_)
    exact sum_congr rfl fun C _ => ite_change (q C) rfl rfl
  constructor
  · intro h
    change -log (mass R.p (R.key A) (none : Option T)) = _
    rw [m, sum_eq_zero fun C _ => if_neg (h C.1 C.2), add_zero, one_div, Real.log_inv]
  · rintro ⟨C, hC, s⟩
    refine ⟨(R.s_incr _).nonneg A, ?_⟩
    change -log (mass R.p (R.key A) (none : Option T)) ≤ _
    have pos : 0 ≤ (1 - e) / T.card := div_nonneg (by linarith) (by linarith)
    have b : (1 - e) / T.card ≤ ∑ C : T, if A ⊆ C.1 then (1 - e) / T.card else 0 := by
      refine le_trans (le_of_eq ?_) (single_le_sum
        (f := fun C : T => if A ⊆ C.1 then (1 - e) / T.card else 0)
        (fun D _ => ite_nonneg pos le_rfl) (mem_univ ⟨C, hC⟩))
      exact (if_pos s).symm
    have c : (T.card : ℝ)⁻¹ ≤ e + (1 - e) / T.card := by
      have kp : (0 : ℝ) < T.card := by linarith
      rw [inv_eq_one_div, ← sub_nonneg]
      have : e + (1 - e) / T.card - 1 / T.card = e * ((T.card - 1) / T.card) := by
        field_simp
        ring
      rw [this]
      exact mul_nonneg h0.le (div_nonneg (by linarith) kp.le)
    have l := Real.log_le_log (by positivity) (c.trans (add_le_add_right b e))
    rw [Real.log_inv] at l
    rw [m]
    linarith

end Deviation
