import Types
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Tables, regular tables, products, the closed cone of entropy profiles,
the approximation of its members by regular tables (Lemma 2), and a table
with a distinguished row carrying any prescribed increasing profile. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Deviation

variable {V : Type} [Fintype V] {S : Schema V}

/-! ### A diagonal choice -/

/-- If every accuracy is reached at all large scales, one sequence converges. -/
theorem diagonal {W E : Type*} [PseudoMetricSpace E] {U : Set W} (hU : U.Nonempty)
    (g : W → ℕ → E) (h : E) (H : ∀ ε > 0, ∀ᶠ n in atTop, ∃ u ∈ U, dist (g u n) h < ε) :
    ∃ u : ℕ → W, (∀ n, u n ∈ U) ∧ Tendsto (fun n => g (u n) n) atTop (𝓝 h) := by
  let D : ℕ → Set ℝ := fun n => (fun u => dist (g u n) h) '' U
  have ne (n : ℕ) : (D n).Nonempty := hU.image _
  have bd (n : ℕ) : BddBelow (D n) := ⟨0, by rintro _ ⟨u, _, rfl⟩; exact dist_nonneg⟩
  have pick (n : ℕ) : ∃ u ∈ U, dist (g u n) h < sInf (D n) + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨u, hu, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (ne n)
      (lt_add_of_pos_right (sInf (D n)) (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨u, hu, lt⟩
  choose u hu lt using pick
  refine ⟨u, hu, Metric.tendsto_atTop'.mpr fun ε he => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((H (ε / 2) (half_pos he)).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (half_pos he))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨v, hv, hlt⟩, small⟩ := hN n hn.le
  have := csInf_le (bd n) ⟨v, hv, rfl⟩
  have b := lt n
  dsimp only at this
  linarith

/-! ### Tables -/
namespace Model
variable (M : Model S)

/-- A table: the uniform law on its rows. -/
def Table : Prop := ∀ x, M.p x = uniform M.Ω x

/-- A quasi-uniform table: every projected law is uniform on its support. -/
def Regular : Prop := M.Table ∧ ∀ A x y, mass M.p (M.key A) x = mass M.p (M.key A) y

/-- Number of distinct rows of a projection. -/
def size (A : Finset V) : ℕ := (univ.image (M.key A)).card

variable {M}

theorem Table.eq (h : M.Table) : M.p = uniform M.Ω := funext h

theorem Regular.s_eq (h : M.Regular) (x : M.Ω) (A : Finset V) : M.s x A = M.H A := by
  have e : M.s x A = expect M.p (fun _ => M.s x A) := (mean_const M.law _).symm
  rw [e]
  refine congrArg (expect M.p) (funext fun y => ?_)
  change loss _ _ _ = loss _ _ _
  rw [loss, loss, h.2 A x y]

theorem Regular.size_eq (h : M.Regular) (A : Finset V) : M.H A = log (M.size A) := by
  obtain ⟨x⟩ : Nonempty M.Ω := inferInstance
  have tot := (pr_total M.p (M.key A) (T := univ.image (M.key A))
    fun y => mem_image_of_mem _ (mem_univ y)).trans M.law.total
  have all : ∀ b ∈ univ.image (M.key A), pr M.p (M.key A) b = mass M.p (M.key A) x := by
    intro b hb
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    rw [← mass_eq_pr, h.2 A y x]
  rw [sum_congr rfl all, sum_const, nsmul_eq_mul] at tot
  rw [← h.s_eq x, s, loss, eq_inv_of_mul_eq_one_right tot, Real.log_inv, neg_neg]
  rfl

theorem Table.s_univ (h : M.Table) (x : M.Ω) : M.s x univ = log (Fintype.card M.Ω) := by
  rw [Model.s_univ, h x, uniform, Real.log_inv, neg_neg]

theorem H_incr (M : Model S) : Incr S M.H := by
  refine ⟨?_, fun A B s => ?_, fun A => ?_⟩
  · exact (mean_mono M.law.nonneg fun x _ => ((M.s_incr x).zero).le).antisymm
      (mean_mono M.law.nonneg fun x _ => ((M.s_incr x).zero).ge) |>.trans (mean_const M.law 0)
  · exact mean_mono M.law.nonneg fun x _ => (M.s_incr x).mono s
  · exact congrArg (expect M.p) (funext fun x => (M.s_incr x).flat A)

/-- The one-row table. -/
def single (S : Schema V) : Model S where
  Ω := Unit
  α := Unit
  fin := inferInstance
  row _ _ := ()
  distinct _ _ _ := rfl
  obeys _ _ _ _ _ _ _ := rfl
  p := uniform Unit
  law := uniform_law Unit
  pos := uniform_pos

theorem single_regular (S : Schema V) : (single S).Regular := ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- Independent pairs of rows, with paired symbols in each column. -/
def prod (M N : Model S) : Model S where
  Ω := M.Ω × N.Ω
  α := M.α × N.α
  fin := inferInstance
  row z v := (M.row z.1 v, N.row z.2 v)
  distinct x y e := Prod.ext (M.distinct (funext fun v => congrArg Prod.fst (congrFun e v)))
    (N.distinct (funext fun v => congrArg Prod.snd (congrFun e v)))
  obeys d hd x y h v hv := Prod.ext
    (M.obeys d hd x.1 y.1 (fun u hu => congrArg Prod.fst (h u hu)) v hv)
    (N.obeys d hd x.2 y.2 (fun u hu => congrArg Prod.snd (h u hu)) v hv)
  p z := M.p z.1 * N.p z.2
  law := by
    refine ⟨fun z => mul_nonneg (M.law.nonneg _) (N.law.nonneg _), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, N.law.total, mul_one, M.law.total]
  pos z := mul_pos (M.pos _) (N.pos _)

theorem prod_mass (M N : Model S) (z : (M.prod N).Ω) (A : Finset V) :
    mass (M.prod N).p ((M.prod N).key A) z =
      mass M.p (M.key A) z.1 * mass N.p (N.key A) z.2 := by
  have k (w : M.Ω × N.Ω) : (M.prod N).key A w = (M.prod N).key A z ↔
      M.key A w.1 = M.key A z.1 ∧ N.key A w.2 = N.key A z.2 := by
    refine (key_eq _).trans ?_
    rw [M.key_eq, N.key_eq]
    exact ⟨fun h => ⟨fun v hv => congrArg Prod.fst (h v hv),
      fun v hv => congrArg Prod.snd (h v hv)⟩, fun h v hv => Prod.ext (h.1 v hv) (h.2 v hv)⟩
  unfold mass
  change (∑ w : M.Ω × N.Ω, _) = _
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [k]
  by_cases a : M.key A u = M.key A z.1 <;> by_cases b : N.key A v = N.key A z.2 <;>
    simp [a, b, prod]

theorem prod_s (M N : Model S) (z : (M.prod N).Ω) (A : Finset V) :
    (M.prod N).s z A = M.s z.1 A + N.s z.2 A := by
  rw [s, loss, prod_mass, Real.log_mul (mass_pos M.pos _ _).ne' (mass_pos N.pos _ _).ne', neg_add]
  rfl

theorem Table.prod {M N : Model S} (h : M.Table) (g : N.Table) : (M.prod N).Table := by
  intro z
  change M.p z.1 * N.p z.2 = _
  rw [h, g]
  unfold uniform
  rw [← mul_inv, ← Nat.cast_mul]
  congr 2
  exact (Fintype.card_prod M.Ω N.Ω).symm

theorem Regular.prod {M N : Model S} (h : M.Regular) (g : N.Regular) : (M.prod N).Regular :=
  ⟨h.1.prod g.1, fun A x y => by rw [prod_mass, prod_mass, h.2 A x.1 y.1, g.2 A x.2 y.2]⟩

theorem Regular.prod_H {M N : Model S} (h : M.Regular) (g : N.Regular) (A : Finset V) :
    (M.prod N).H A = M.H A + N.H A := by
  obtain ⟨z⟩ : Nonempty (M.prod N).Ω := inferInstance
  rw [← (h.prod g).s_eq z, prod_s, h.s_eq, g.s_eq]

/-- The table of all arrangements of rows with the given counts. -/
def arrange (M : Model S) (k : M.Ω → ℕ) : Model S where
  Ω := Words k
  α := Pos k → M.α
  fin := inferInstance
  row w v i := M.row (w.1 i) v
  distinct _ _ e := Subtype.ext (funext fun i => M.distinct
    (funext fun v => congrFun (congrFun e v) i))
  obeys d hd x y h v hv := funext fun i =>
    M.obeys d hd (x.1 i) (y.1 i) (fun u hu => congrFun (h u hu) i) v hv
  p := uniform (Words k)
  law := uniform_law (Words k)
  pos := uniform_pos

theorem arrange_key (M : Model S) (k : M.Ω → ℕ) (A : Finset V) (w z : Words k) :
    (M.arrange k).key A w = (M.arrange k).key A z ↔ M.key A ∘ w.1 = M.key A ∘ z.1 := by
  refine (key_eq _).trans ?_
  rw [funext_iff]
  simp only [Function.comp, M.key_eq]
  exact ⟨fun h i v hv => congrFun (h v hv) i, fun h v hv => funext fun i => h i v hv⟩

theorem arrange_s (M : Model S) (k : M.Ω → ℕ) (A : Finset V) (w : Words k) :
    (M.arrange k).s w A = typeLoss k (M.key A) :=
  (loss_congr (M.arrange_key k A) _ w).trans (words_loss k (M.key A) w)

theorem arrange_regular (M : Model S) (k : M.Ω → ℕ) : (M.arrange k).Regular := by
  refine ⟨fun _ => rfl, fun A x y => ?_⟩
  have h : (M.arrange k).s x A = (M.arrange k).s y A :=
    (M.arrange_s k A x).trans (M.arrange_s k A y).symm
  exact Real.log_injOn_pos (mass_pos (M.arrange k).pos _ _) (mass_pos (M.arrange k).pos _ _)
    (neg_injective h)

theorem arrange_H (M : Model S) (k : M.Ω → ℕ) (A : Finset V) :
    (M.arrange k).H A = typeLoss k (M.key A) := by
  obtain ⟨w⟩ : Nonempty (Words k) := inferInstance
  rw [← (M.arrange_regular k).s_eq w, arrange_s]

/-- Regular tables follow any nonnegative multiple of an entropy profile. -/
theorem arrange_limit (M : Model S) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (M.arrange (counts M.p c n)).H) atTop (𝓝 (c • M.H)) := by
  refine tendsto_pi_nhds.mpr fun A => ?_
  have h := typeLoss_limit M.law hc (M.key A)
  refine h.congr fun n => ?_
  rw [Pi.smul_apply, smul_eq_mul, arrange_H, div_eq_inv_mul]

end Model

/-! ### The cone of entropy profiles -/

/-- The closure of the positive multiples of entropy profiles. -/
def cone (S : Schema V) : Set (Finset V → ℝ) :=
  closure {h | ∃ (M : Model S) (c : ℝ), 0 < c ∧ h = c • M.H}

theorem cone_closed (S : Schema V) : IsClosed (cone S) := isClosed_closure

theorem H_mem (M : Model S) : M.H ∈ cone S := subset_closure ⟨M, 1, one_pos, (one_smul _ _).symm⟩

theorem scaled_mem (M : Model S) {c : ℝ} (hc : 0 < c) : c • M.H ∈ cone S :=
  subset_closure ⟨M, c, hc, rfl⟩

/-- Lemma 2 on the scale of entropies. -/
theorem regular_sequence {h : Finset V → ℝ} (hh : h ∈ cone S) :
    ∃ T : ℕ → Model S, (∀ n, (T n).Regular) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (T n).H) atTop (𝓝 h) := by
  refine diagonal (U := {M : Model S | M.Regular}) ⟨_, Model.single_regular S⟩
    (fun M n => (n : ℝ)⁻¹ • M.H) h fun ε he => ?_
  obtain ⟨g, ⟨M, c, hc, rfl⟩, near⟩ := Metric.mem_closure_iff.mp hh (ε / 2) (half_pos he)
  filter_upwards [(Metric.tendsto_nhds.mp (M.arrange_limit hc.le)) (ε / 2) (half_pos he)] with n hn
  refine ⟨M.arrange (counts M.p c n), M.arrange_regular _, ?_⟩
  calc _ ≤ _ := dist_triangle _ (c • M.H) _
    _ < ε / 2 + ε / 2 := add_lt_add hn (by rwa [dist_comm])
    _ = ε := by ring

/-- **Lemma 2**, one joint type: quasi-uniform tables obeying the dependencies
with all log projection sizes at the prescribed rates simultaneously. -/
theorem joint_type {h : Finset V → ℝ} (hh : h ∈ cone S) :
    ∃ T : ℕ → Model S, (∀ n, (T n).Regular) ∧
      ∀ A, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log ((T n).size A)) atTop (𝓝 (h A)) := by
  obtain ⟨T, r, l⟩ := regular_sequence hh
  refine ⟨T, r, fun A => (tendsto_pi_nhds.mp l A).congr fun n => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, (r n).size_eq]

theorem isClosed_incr (S : Schema V) : IsClosed {d | Incr S d} := by
  have e : {d : Finset V → ℝ | Incr S d} = {d | d ∅ = 0} ∩
      (⋂ (A) (B) (_ : A ⊆ B), {d | d A ≤ d B}) ∩ ⋂ A, {d | d (cl S A) = d A} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.zero, fun _ _ s => h.mono s⟩, h.flat⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  refine ((isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_iInter fun A => isClosed_iInter fun B => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _))).inter
    (isClosed_iInter fun A => isClosed_eq (continuous_apply _) (continuous_apply _))

theorem cone_incr {h : Finset V → ℝ} (hh : h ∈ cone S) : Incr S h := by
  refine closure_minimal ?_ (isClosed_incr S) hh
  rintro _ ⟨M, c, hc, rfl⟩
  exact M.H_incr.smul hc.le

theorem cone_zero (S : Schema V) : (0 : Finset V → ℝ) ∈ cone S := by
  have h := (Model.single S).arrange_limit (c := 0) le_rfl
  rw [zero_smul] at h
  refine (cone_closed S).mem_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact scaled_mem _ (inv_pos.mpr (by exact_mod_cast hn))

theorem cone_smul {h : Finset V → ℝ} (hh : h ∈ cone S) {c : ℝ} (hc : 0 ≤ c) : c • h ∈ cone S := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul]
    exact cone_zero S
  · refine map_mem_closure (continuous_const_smul c) hh ?_
    rintro _ ⟨M, b, hb, rfl⟩
    exact ⟨M, c * b, mul_pos hc hb, by rw [smul_smul]⟩

theorem cone_add {h g : Finset V → ℝ} (hh : h ∈ cone S) (hg : g ∈ cone S) : h + g ∈ cone S := by
  obtain ⟨T, r, l⟩ := regular_sequence hh
  obtain ⟨T', r', l'⟩ := regular_sequence hg
  refine (cone_closed S).mem_of_tendsto (l.add l') ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : (n : ℝ)⁻¹ • (T n).H + (n : ℝ)⁻¹ • (T' n).H =
      (n : ℝ)⁻¹ • ((T n).prod (T' n)).H := by
    rw [← smul_add]
    congr 1
    exact funext fun A => ((r n).prod_H (r' n) A).symm
  rw [e]
  exact scaled_mem _ (inv_pos.mpr (by exact_mod_cast hn))

theorem cone_convex (S : Schema V) : Convex ℝ (cone S) := fun _ hh _ hg _ _ ha hb _ =>
  cone_add (cone_smul hh ha) (cone_smul hg hb)

/-! ### A distinguished row -/

/-- The additive error in the distinguished row construction. -/
def slack (S : Schema V) : ℝ := log ((Fintype.card (Flat S) : ℝ) + 1)

theorem slack_nonneg (S : Schema V) : 0 ≤ slack S := Real.log_nonneg (by simp)

theorem flat_le {A : Finset V} {C : Flat S} : flat S A ≤ C ↔ A ⊆ C.1 :=
  ⟨fun h => (subset_cl S A).trans h, fun h => cl_min C.2 h⟩

/-- For each increasing profile some table has one row whose losses follow
the profile with a bounded error, in all projections simultaneously. -/
theorem spike {d : Finset V → ℝ} (hd : Incr S d) :
    ∃ (M : Model S) (x : M.Ω), M.Table ∧ ∀ A, |M.s x A - d A| ≤ slack S := by
  let e : Flat S → ℝ := fun C => d C.1
  have he : Monotone e := fun _ _ h => hd.mono h
  have h0 : e ⊥ = 0 := (hd.flat ∅).trans hd.zero
  let m := Pieces.copies e
  have sch : Scheme (Pieces.label m) := Pieces.scheme (by simp [m, Pieces.copies])
  let row : Pieces.Table m → V → Pieces.Table m := fun x v => Pieces.label m (flat S {v}) x
  have ag (A : Finset V) (x y : Pieces.Table m) :
      Agree A (row x) (row y) ↔ Pieces.label m (flat S A) x = Pieces.label m (flat S A) y := by
    refine (Pieces.generated (fun v => flat S {v}) A (flat S A) (fun C => ?_) x y).symm
    rw [flat_le]
    exact ⟨fun h v hv => flat_le.mpr (singleton_subset_iff.mpr (h hv)),
      fun h v hv => singleton_subset_iff.mp (flat_le.mp (h v hv))⟩
  let M : Model S :=
    { Ω := Pieces.Table m
      α := Pieces.Table m
      fin := inferInstance
      row := row
      distinct := by
        intro x y h
        have t := (ag univ x y).mp fun v _ => congrFun h v
        rw [show flat S univ = ⊤ from Subtype.ext cl_univ] at t
        exact sch.top t
      obeys := by
        intro D hD x y h
        have t := (ag D.1 x y).mp h
        intro v hv
        refine sch.nested ?_ t
        exact flat_le.mpr (singleton_subset_iff.mpr
          (closed_cl S D.1 D hD (subset_cl S D.1) hv))
      p := uniform _
      law := uniform_law _
      pos := uniform_pos }
  refine ⟨M, (none : Pieces.Table m), fun _ => rfl, fun A => ?_⟩
  have b := Pieces.origin_loss he h0 (flat S A)
  have l : M.s (none : Pieces.Table m) A =
      loss (uniform (Pieces.Table m)) (Pieces.label m (flat S A)) none :=
    loss_congr (fun x y => (M.key_eq).trans (ag A x y)) _ _
  rw [l, ← hd.flat A]
  exact b

end Deviation
