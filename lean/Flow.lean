import Transfers
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Maximum closure in a finite order as a maximum flow. The network has a
source arc of capacity `w i` to every vertex of positive weight, a sink arc
of capacity `-w i` from every vertex of negative weight and unlimited arcs
from smaller to larger vertices. We construct a maximum flow and show that
its transfers certify the value of a best upward closed choice. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace Deviation

variable {I : Type} [Fintype I] [PartialOrder I] {w : I → ℝ} {f h : I → I → ℝ}

/-- An upward closed choice of vertices. -/
def Up (U : Finset I) : Prop := ∀ ⦃i j⦄, i ∈ U → i ≤ j → j ∈ U

/-- What is left of the weight after outgoing and incoming transfers. -/
def rest (w : I → ℝ) (f : I → I → ℝ) (i : I) : ℝ := w i - (∑ j, f i j) + ∑ j, f j i

theorem rest_eq [OrderBot I] (w : I → ℝ) (f : I → I → ℝ) : rest w f = remainder w f := rfl

theorem rest_add (w : I → ℝ) (f h : I → I → ℝ) (e : ℝ) (i : I) :
    rest w (fun i j => f i j + e * h i j) i = rest w f i + e * rest 0 h i := by
  simp only [rest, sum_add_distrib, ← mul_sum, Pi.zero_apply]
  ring

theorem rest_zero_add (f h : I → I → ℝ) (i : I) :
    rest 0 (fun i j => f i j + h i j) i = rest 0 f i + rest 0 h i := by
  have := rest_add 0 f h 1 i
  simpa using this

/-- Transfers along strict inclusions only increase the weight of an upward choice. -/
theorem up_le_rest (nn : ∀ i j, 0 ≤ f i j) (st : ∀ i j, ¬i < j → f i j = 0) {U : Finset I}
    (hU : Up U) : ∑ i ∈ U, w i ≤ ∑ i ∈ U, rest w f i := by
  have out : ∑ i ∈ U, ∑ j, f i j = ∑ i ∈ U, ∑ j ∈ U, f i j := by
    refine sum_congr rfl fun i hi => (sum_subset (subset_univ U) fun j _ hj => ?_).symm
    exact st i j fun l => hj (hU hi l.le)
  have inn : ∑ i ∈ U, ∑ j ∈ U, f i j ≤ ∑ i ∈ U, ∑ j, f j i := by
    rw [sum_comm]
    exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ U) fun j _ _ => nn j i
  simp only [rest, sum_add_distrib, sum_sub_distrib]
  linarith

theorem up_le_positive (nn : ∀ i j, 0 ≤ f i j) (st : ∀ i j, ¬i < j → f i j = 0) {U : Finset I}
    (hU : Up U) : ∑ i ∈ U, w i ≤ ∑ i, max 0 (rest w f i) :=
  (up_le_rest nn st hU).trans ((sum_le_sum fun _ _ => le_max_right _ _).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ => le_max_left _ _))

/-- A feasible flow. The amount entering a vertex from the source is
`w i - rest w f i`, and the amount leaving it to the sink is `rest w f i - w i`. -/
structure Flow (w : I → ℝ) (f : I → I → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ f i j
  strict : ∀ i j, ¬i < j → f i j = 0
  source : ∀ i, 0 ≤ w i → 0 ≤ rest w f i ∧ rest w f i ≤ w i
  sink : ∀ i, w i ≤ 0 → w i ≤ rest w f i ∧ rest w f i ≤ 0

/-- Total amount leaving the source. -/
def flowValue (w : I → ℝ) (f : I → I → ℝ) : ℝ := ∑ i with 0 < w i, (w i - rest w f i)

/-- Total capacity at the source. -/
def supply0 (w : I → ℝ) : ℝ := ∑ i, max 0 (w i)

/-- The positive residuals are the unused source capacity. -/
theorem Flow.unused (F : Flow w f) : ∑ i, max 0 (rest w f i) = supply0 w - flowValue w f := by
  rw [supply0, flowValue, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases p : 0 < w i
  · rw [if_pos p, max_eq_right (F.source i p.le).1, max_eq_right p.le]
    ring
  · rw [if_neg p, max_eq_left (F.sink i (not_lt.mp p)).2, max_eq_left (not_lt.mp p), sub_zero]

theorem flow_zero (w : I → ℝ) : Flow w fun _ _ => 0 := by
  refine ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun i h => ?_, fun i h => ?_⟩ <;>
    simp [rest, h]

/-- Number of smaller vertices. -/
def rank (i : I) : ℕ := (univ.filter fun j => j < i).card

theorem rank_lt {i j : I} (h : i < j) : rank i + 1 ≤ rank j := by
  refine card_lt_card ⟨fun k hk => ?_, fun s => ?_⟩
  · exact mem_filter.mpr ⟨mem_univ k, (mem_filter.mp hk).2.trans h⟩
  · exact lt_irrefl i (mem_filter.mp (s (mem_filter.mpr ⟨mem_univ i, h⟩))).2

theorem Flow.total (F : Flow w f) : ∑ i, ∑ j, f i j ≤ ∑ i, (rank i : ℝ) * |w i| := by
  have a : ∑ i, (rank i : ℝ) * (rest w f i - w i) = ∑ i, ∑ j, f i j * ((rank j : ℝ) - rank i) := by
    have e : ∀ i, (rank i : ℝ) * (rest w f i - w i) =
        (∑ j, f j i * rank i) - ∑ j, f i j * rank i := by
      intro i
      rw [← sum_mul, ← sum_mul, rest]
      ring
    simp only [e, sum_sub_distrib, mul_sub]
    rw [sum_comm]
  have b : ∑ i, ∑ j, f i j ≤ ∑ i, ∑ j, f i j * ((rank j : ℝ) - rank i) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases l : i < j
    · have : (rank i : ℝ) + 1 ≤ rank j := by exact_mod_cast rank_lt l
      nlinarith [F.nonneg i j]
    · rw [F.strict i j l, zero_mul]
  rw [← a] at b
  refine b.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rcases le_total 0 (w i) with p | p
  · have := F.source i p
    rw [abs_of_nonneg p]
    linarith
  · have := F.sink i p
    rw [abs_of_nonpos p]
    linarith

theorem continuous_rest (w : I → ℝ) (i : I) : Continuous fun f : I → I → ℝ => rest w f i := by
  unfold rest
  refine (continuous_const.sub (continuous_finsetSum _ fun j _ => ?_)).add
    (continuous_finsetSum _ fun j _ => ?_) <;>
  exact (continuous_apply _).comp (continuous_apply _)

theorem flow_compact (w : I → ℝ) : IsCompact {f : I → I → ℝ | Flow w f} := by
  have cl : IsClosed {f : I → I → ℝ | Flow w f} := by
    have e : {f : I → I → ℝ | Flow w f} = (⋂ (i) (j), {f | 0 ≤ f i j}) ∩
        (⋂ (i) (j) (_ : ¬i < j), {f | f i j = 0}) ∩
        (⋂ (i) (_ : 0 ≤ w i), {f | 0 ≤ rest w f i} ∩ {f | rest w f i ≤ w i}) ∩
        ⋂ (i) (_ : w i ≤ 0), {f | w i ≤ rest w f i} ∩ {f | rest w f i ≤ 0} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
    have c (i j : I) : Continuous fun f : I → I → ℝ => f i j :=
      (continuous_apply j).comp (continuous_apply i)
    rw [e]
    refine (((isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (c i j)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (c i j) continuous_const)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        (isClosed_le continuous_const (continuous_rest w i)).inter
          (isClosed_le (continuous_rest w i) continuous_const))).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        (isClosed_le continuous_const (continuous_rest w i)).inter
          (isClosed_le (continuous_rest w i) continuous_const))
  refine (isCompact_Icc (a := (0 : I → I → ℝ))
    (b := fun _ _ => ∑ i, (rank i : ℝ) * |w i|)).of_isClosed_subset cl ?_
  intro f F
  refine ⟨F.nonneg, fun i j => ?_⟩
  refine le_trans ?_ F.total
  exact (single_le_sum (f := fun j => f i j) (fun j _ => F.nonneg i j) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, f i j) (fun i _ => sum_nonneg fun j _ => F.nonneg i j)
      (mem_univ i))

theorem exists_max_flow (w : I → ℝ) :
    ∃ f, Flow w f ∧ ∀ g, Flow w g → flowValue w g ≤ flowValue w f := by
  have c : Continuous (flowValue w) :=
    continuous_finsetSum _ fun i _ => continuous_const.sub (continuous_rest w i)
  obtain ⟨f, F, m⟩ := (flow_compact w).exists_isMaxOn ⟨_, flow_zero w⟩ c.continuousOn
  exact ⟨f, F, fun g G => m G⟩

/-- A direction in which a unit moves from `c` to `d` using only arcs with
remaining capacity. -/
def Route (f : I → I → ℝ) (c d : I) : Prop := ∃ h : I → I → ℝ,
  (∀ i j, h i j < 0 → 0 < f i j) ∧ (∀ i j, ¬i < j → h i j = 0) ∧
    ∀ i, rest 0 h i = (if i = d then 1 else 0) - if i = c then 1 else 0

theorem route_self (f : I → I → ℝ) (c : I) : Route f c c :=
  ⟨fun _ _ => 0, fun _ _ h => absurd h (lt_irrefl _), fun _ _ _ => rfl, fun i => by simp [rest]⟩

/-- The unit transfer on one arc. -/
def arc (a b i j : I) : ℝ := if i = a ∧ j = b then 1 else 0

theorem rest_arc (a b i : I) :
    rest 0 (arc a b) i = (if i = b then 1 else 0) - if i = a then 1 else 0 := by
  have h1 : ∑ j, arc a b i j = if i = a then 1 else 0 := by
    by_cases h : i = a <;> simp [arc, h]
  have h2 : ∑ j, arc a b j i = if i = b then 1 else 0 := by
    by_cases h : i = b <;> simp [arc, h]
  rw [rest, h1, h2, Pi.zero_apply]
  ring

theorem Route.forward {c d e : I} (r : Route f c d) (l : d < e) : Route f c e := by
  obtain ⟨h, neg, st, bal⟩ := r
  refine ⟨fun i j => h i j + arc d e i j, fun i j n => neg i j ?_, fun i j n => ?_, fun i => ?_⟩
  · have : 0 ≤ arc d e i j := by unfold arc; split <;> norm_num
    linarith
  · have : ¬(i = d ∧ j = e) := by
      rintro ⟨rfl, rfl⟩
      exact n l
    simp [st i j n, arc, this]
  · rw [rest_zero_add, bal, rest_arc]
    ring

theorem Route.backward {c d e : I} (st' : ∀ i j, ¬i < j → f i j = 0) (r : Route f c d)
    (p : 0 < f e d) : Route f c e := by
  obtain ⟨h, neg, st, bal⟩ := r
  have l : e < d := by
    by_contra n
    exact p.ne' (st' e d n)
  refine ⟨fun i j => h i j + -1 * arc e d i j, fun i j n => ?_, fun i j n => ?_, fun i => ?_⟩
  · by_cases q : i = e ∧ j = d
    · rw [q.1, q.2]
      exact p
    · exact neg i j (by simpa [arc, q] using n)
  · have : ¬(i = e ∧ j = d) := by
      rintro ⟨rfl, rfl⟩
      exact n l
    simp [st i j n, arc, this]
  · rw [rest_add, bal, rest_arc]
    ring

/-- A maximum flow leaves no unused supply on a route to unmet demand. -/
theorem no_route (F : Flow w f) (mx : ∀ g, Flow w g → flowValue w g ≤ flowValue w f) {c d : I}
    (r : Route f c d) (hc : 0 < w c) (rc : 0 < rest w f c) : 0 ≤ rest w f d := by
  by_contra! rd
  have hd : w d < 0 := by
    by_contra! p
    exact absurd (F.source d p).1 (not_le.mpr rd)
  have ne : c ≠ d := fun e => by
    rw [e] at hc
    exact lt_asymm hc hd
  obtain ⟨h, neg, st, bal⟩ := r
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, (∀ i j, 0 ≤ f i j + e * h i j) ∧ e ≤ rest w f c ∧
      e ≤ -rest w f d ∧ 0 < e := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases n : h i j < 0
      · have t : Tendsto (fun e : ℝ => f i j + e * h i j) (𝓝[>] 0) (𝓝 (f i j + 0 * h i j)) :=
          (tendsto_const_nhds.add (tendsto_id.mul_const _)).mono_left nhdsWithin_le_nhds
        rw [zero_mul, add_zero] at t
        filter_upwards [t.eventually (lt_mem_nhds (neg i j n))] with e he
        exact he.le
      · filter_upwards [self_mem_nhdsWithin] with e he
        exact add_nonneg (F.nonneg i j) (mul_nonneg (le_of_lt he) (not_lt.mp n))
    · exact (eventually_le_nhds rc).filter_mono nhdsWithin_le_nhds
    · exact (eventually_le_nhds (neg_pos.mpr rd)).filter_mono nhdsWithin_le_nhds
    · exact self_mem_nhdsWithin
  obtain ⟨e, e1, e2, e3, e0⟩ := small.exists
  have val (i : I) : rest w (fun i j => f i j + e * h i j) i =
      rest w f i + e * ((if i = d then 1 else 0) - if i = c then 1 else 0) := by
    rw [rest_add, bal]
  have G : Flow w fun i j => f i j + e * h i j := by
    refine ⟨e1, fun i j n => by rw [F.strict i j n, st i j n]; ring, fun i p => ?_, fun i p => ?_⟩
    · have b := F.source i p
      have nd : i ≠ d := fun q => by
        rw [q] at p
        exact absurd p (not_le.mpr hd)
      rw [val, if_neg nd]
      by_cases q : i = c
      · subst q
        rw [if_pos rfl]
        constructor <;> linarith
      · rw [if_neg q]
        constructor <;> linarith
    · have b := F.sink i p
      have nc : i ≠ c := fun q => by
        rw [q] at p
        exact absurd p (not_le.mpr hc)
      rw [val, if_neg nc]
      by_cases q : i = d
      · subst q
        rw [if_pos rfl]
        constructor <;> linarith
      · rw [if_neg q]
        constructor <;> linarith
  have m := mx _ G
  have inc : flowValue w (fun i j => f i j + e * h i j) = flowValue w f + e := by
    have t : ∀ i ∈ univ.filter fun i => 0 < w i, w i - rest w (fun i j => f i j + e * h i j) i =
        (w i - rest w f i) + if i = c then e else 0 := by
      intro i hi
      have nd : i ≠ d := fun q => by
        have := (mem_filter.mp hi).2
        rw [q] at this
        exact lt_asymm this hd
      rw [val, if_neg nd]
      split <;> ring
    rw [flowValue, sum_congr rfl t, sum_add_distrib, sum_ite_eq',
      if_pos (mem_filter.mpr ⟨mem_univ c, hc⟩)]
    rfl
  linarith

/-- The transfers of every maximum flow certify the value of a best upward
closed choice: the positive residuals add up to it. -/
theorem max_flow_certifies (F : Flow w f)
    (mx : ∀ g, Flow w g → flowValue w g ≤ flowValue w f) :
    ∃ U : Finset I, Up U ∧ ∑ i ∈ U, w i = ∑ i, max 0 (rest w f i) := by
  let U := univ.filter fun d => ∃ c, 0 < w c ∧ 0 < rest w f c ∧ Route f c d
  have mem {d : I} : d ∈ U ↔ ∃ c, 0 < w c ∧ 0 < rest w f c ∧ Route f c d := by simp [U]
  have up : Up U := fun i j hi l => by
    rcases l.eq_or_lt with rfl | l
    · exact hi
    · obtain ⟨c, a, b, r⟩ := mem.mp hi
      exact mem.mpr ⟨c, a, b, r.forward l⟩
  have back : ∀ i j, j ∈ U → i ∉ U → f i j = 0 := fun i j hj hi => by
    by_contra n
    obtain ⟨c, a, b, r⟩ := mem.mp hj
    exact hi (mem.mpr ⟨c, a, b,
      r.backward F.strict (lt_of_le_of_ne (F.nonneg i j) (Ne.symm n))⟩)
  refine ⟨U, up, ?_⟩
  have s1 : ∑ i ∈ U, w i = ∑ i ∈ U, rest w f i := by
    have out : ∑ i ∈ U, ∑ j, f i j = ∑ i ∈ U, ∑ j ∈ U, f i j := by
      refine sum_congr rfl fun i hi => (sum_subset (subset_univ U) fun j _ hj => ?_).symm
      exact F.strict i j fun l => hj (up hi l.le)
    have inn : ∑ i ∈ U, ∑ j, f j i = ∑ i ∈ U, ∑ j ∈ U, f i j := by
      rw [sum_comm (s := U) (t := U)]
      refine sum_congr rfl fun i hi => (sum_subset (subset_univ U) fun j _ hj => ?_).symm
      exact back j i hi hj
    simp only [rest, sum_add_distrib, sum_sub_distrib]
    linarith
  rw [s1, ← sum_subset (subset_univ U) (f := fun i => max 0 (rest w f i))]
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨c, a, b, r⟩ := mem.mp hi
    exact (max_eq_right (no_route F mx r a b)).symm
  · intro i _ hi
    refine max_eq_left (not_lt.mp fun p => hi (mem.mpr ⟨i, ?_, p, route_self f i⟩))
    by_contra n
    exact absurd (F.sink i (not_lt.mp n)).2 (not_le.mpr p)

/-- Largest total weight of an upward closed choice. -/
def closureMax (w : I → ℝ) : ℝ :=
  (univ.filter fun U : Finset I => Up U).sup' ⟨∅, mem_filter.mpr ⟨mem_univ _,
    fun _ _ h => absurd h (notMem_empty _)⟩⟩ fun U => ∑ i ∈ U, w i

theorem closureMax_greatest (w : I → ℝ) :
    IsGreatest {r | ∃ U : Finset I, Up U ∧ r = ∑ i ∈ U, w i} (closureMax w) := by
  constructor
  · obtain ⟨U, hU, e⟩ := exists_mem_eq_sup' (s := univ.filter fun U : Finset I => Up U)
      ⟨∅, mem_filter.mpr ⟨mem_univ _, fun _ _ h => absurd h (notMem_empty _)⟩⟩
      fun U => ∑ i ∈ U, w i
    exact ⟨U, (mem_filter.mp hU).2, e⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact le_sup' (fun U => ∑ i ∈ U, w i) (mem_filter.mpr ⟨mem_univ U, hU⟩)

/-- Existence of transfers which certify the best value exactly. -/
theorem exact_certificate (w : I → ℝ) : ∃ f, Flow w f ∧
    ∑ i, max 0 (rest w f i) = closureMax w ∧ flowValue w f = supply0 w - closureMax w := by
  obtain ⟨f, F, mx⟩ := exists_max_flow w
  obtain ⟨U, hU, e⟩ := max_flow_certifies F mx
  have eq : ∑ i, max 0 (rest w f i) = closureMax w := by
    refine le_antisymm ?_ ?_
    · rw [← e]
      exact (closureMax_greatest w).2 ⟨U, hU, rfl⟩
    · obtain ⟨W, hW, eW⟩ := (closureMax_greatest w).1
      rw [eW]
      exact up_le_positive F.nonneg F.strict hW
  exact ⟨f, F, eq, by rw [← eq, F.unused]; ring⟩

/-! ### Minimum cuts -/

/-- Capacity of the cut whose source side is `U`. Arcs along the order have
capacity `supply0 w + 1`. -/
def capacity (w : I → ℝ) (U : Finset I) : ℝ :=
  (∑ i with i ∉ U, max 0 (w i)) + (∑ i ∈ U, max 0 (-w i)) +
    ∑ i ∈ U, ∑ j with i < j ∧ j ∉ U, (supply0 w + 1)

theorem supply0_nonneg (w : I → ℝ) : 0 ≤ supply0 w := sum_nonneg fun _ _ => le_max_left _ _

/-- The cut leaving the source alone. -/
theorem capacity_empty (w : I → ℝ) : capacity w ∅ = supply0 w := by simp [capacity, supply0]

theorem capacity_up (w : I → ℝ) {U : Finset I} (hU : Up U) :
    capacity w U = supply0 w - ∑ i ∈ U, w i := by
  have z : ∑ i ∈ U, ∑ j with i < j ∧ j ∉ U, (supply0 w + 1) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    exact absurd (hU hi (mem_filter.mp hj).2.1.le) (mem_filter.mp hj).2.2
  have s : supply0 w = (∑ i with i ∉ U, max 0 (w i)) + ∑ i ∈ U, max 0 (w i) := by
    rw [supply0, ← sum_filter_add_sum_filter_not univ (fun i => i ∉ U)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp
  rw [capacity, z, s, add_zero, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rcases le_total 0 (w i) with p | p
  · rw [max_eq_left (neg_nonpos.mpr p), max_eq_right p, sub_self]
  · rw [max_eq_right (neg_nonneg.mpr p), max_eq_left p, zero_sub]

/-- No minimum cut crosses an arc of the order. -/
theorem min_cut_up (w : I → ℝ) {U : Finset I} (h : ∀ W, capacity w U ≤ capacity w W) : Up U := by
  intro i j hi l
  by_contra n
  have lt : i < j := lt_of_le_of_ne l fun e => n (e ▸ hi)
  have pos : 0 ≤ supply0 w + 1 := by linarith [supply0_nonneg w]
  have big : supply0 w + 1 ≤ ∑ i ∈ U, ∑ j with i < j ∧ j ∉ U, (supply0 w + 1) :=
    (single_le_sum (f := fun _ => supply0 w + 1) (fun _ _ => pos)
      (mem_filter.mpr ⟨mem_univ j, lt, n⟩)).trans
      (single_le_sum (f := fun i => ∑ j with i < j ∧ j ∉ U, (supply0 w + 1))
        (fun _ _ => sum_nonneg fun _ _ => pos) hi)
  have low : supply0 w + 1 ≤ capacity w U := by
    have a : 0 ≤ ∑ i with i ∉ U, max 0 (w i) := sum_nonneg fun _ _ => le_max_left _ _
    have b : 0 ≤ ∑ i ∈ U, max 0 (-w i) := sum_nonneg fun _ _ => le_max_left _ _
    unfold capacity
    linarith
  have := h ∅
  rw [capacity_empty] at this
  linarith

/-- The best weight is the source capacity minus the minimum cut. -/
theorem min_cut (w : I → ℝ) :
    IsLeast (Set.range (capacity w)) (supply0 w - closureMax w) := by
  obtain ⟨⟨U, hU, e⟩, up⟩ := closureMax_greatest w
  refine ⟨⟨U, by rw [capacity_up w hU, e]⟩, ?_⟩
  obtain ⟨W, _, m⟩ := exists_min_image (univ : Finset (Finset I)) (capacity w) univ_nonempty
  rintro _ ⟨X, rfl⟩
  refine le_trans ?_ (m X (mem_univ X))
  have hW := min_cut_up w fun Y => m Y (mem_univ Y)
  rw [capacity_up w hW]
  linarith [up ⟨W, hW, rfl⟩]

/-- The source side of a minimum cut is a best upward closed choice. -/
theorem min_cut_selects (w : I → ℝ) {U : Finset I} (h : ∀ W, capacity w U ≤ capacity w W) :
    Up U ∧ ∑ i ∈ U, w i = closureMax w := by
  have hU := min_cut_up w h
  obtain ⟨⟨W, e⟩, low⟩ := min_cut w
  refine ⟨hU, le_antisymm ((closureMax_greatest w).2 ⟨U, hU, rfl⟩) ?_⟩
  have := h W
  rw [e, capacity_up w hU] at this
  linarith

end Deviation
