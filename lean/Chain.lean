import Several
import Examples
import Binary
import Mathlib.Data.ZMod.Basic

/-! Mutual informations along a chain fail together with probability exactly
`exp (-q t)`. The rows are partial sums of independent increments, so the
last symbol is either copied or resampled. The entries of Table 1 follow. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Deviation

/-! ### Product laws -/

section product
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G]

/-- Independent coordinates with weights `w i`. -/
def indep (w : I → G → ℝ) (x : I → G) : ℝ := ∏ i, w i (x i)

theorem indep_box (w : I → G → ℝ) (T : I → Finset G)
    [DecidablePred fun x : I → G => ∀ i, x i ∈ T i] :
    ∑ x : I → G, (if ∀ i, x i ∈ T i then indep w x else 0) = ∏ i, ∑ z ∈ T i, w i z := by
  rw [prod_univ_sum, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp [Fintype.mem_piFinset]

variable {w : I → G → ℝ}

theorem indep_pos (hw : ∀ i z, 0 < w i z) (x : I → G) : 0 < indep w x :=
  prod_pos fun i _ => hw i (x i)

theorem indep_law (hw : ∀ i, Law (w i)) : Law (indep w) := by
  refine ⟨fun x => prod_nonneg fun i _ => (hw i).nonneg _, ?_⟩
  have h := indep_box w fun _ => univ
  simp only [mem_univ, implies_true, if_true] at h
  rw [h]
  exact prod_eq_one fun i _ => (hw i).total

/-- The mass of a set of coordinates is the product of their weights. -/
theorem indep_mass (hw : ∀ i, Law (w i)) {β : Type} (f : (I → G) → β) (A : Finset I) (x : I → G)
    (h : ∀ y, f y = f x ↔ ∀ i ∈ A, y i = x i) : mass (indep w) f x = ∏ i ∈ A, w i (x i) := by
  have k (y : I → G) : f y = f x ↔ ∀ i, y i ∈ (if i ∈ A then {x i} else univ : Finset G) := by
    rw [h]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ A <;> simp [hi]
  rw [mass_iff _ _ _ k, indep_box, ← prod_filter_mul_prod_filter_not univ (· ∈ A)]
  have a : ∏ i ∈ univ.filter (· ∈ A), ∑ z ∈ (if i ∈ A then {x i} else univ : Finset G), w i z =
      ∏ i ∈ A, w i (x i) := by
    rw [filter_mem_eq_inter, univ_inter]
    exact prod_congr rfl fun i hi => by rw [if_pos hi, sum_singleton]
  have b : ∏ i ∈ univ.filter (¬· ∈ A), ∑ z ∈ (if i ∈ A then {x i} else univ : Finset G), w i z =
      1 := prod_eq_one fun i hi => by rw [if_neg (mem_filter.mp hi).2, (hw i).total]
  rw [a, b, mul_one]

end product

/-- A function that is shifted by every group element under some symmetry of
the law is uniform. -/
theorem uniform_of_shift {Ω G : Type} [Fintype Ω] [Fintype G] [AddCommGroup G] {p : Ω → ℝ}
    (hp : Law p) (f : Ω → G) (σ : G → Ω ≃ Ω) (hσ : ∀ g y, p (σ g y) = p y)
    (hf : ∀ g y, f (σ g y) = f y + g) (x : Ω) : mass p f x = (Fintype.card G : ℝ)⁻¹ := by
  let u : G → ℝ := fun c => ∑ y, if f y = c then p y else 0
  have shift (c : G) : u c = u 0 := by
    change ∑ y, _ = _
    rw [← Equiv.sum_comp (σ c)]
    refine sum_congr rfl fun y _ => ?_
    rw [hσ, hf]
    exact if_congr (by simp) rfl rfl
  have tot : ∑ c, u c = 1 := by
    rw [← hp.total, sum_comm]
    exact sum_congr rfl fun y _ => by rw [sum_ite_eq, if_pos (mem_univ _)]
  rw [sum_congr rfl fun c _ => shift c, sum_const, nsmul_eq_mul, card_univ] at tot
  have m : mass p f x = u (f x) := rfl
  rw [m, shift]
  exact eq_inv_of_mul_eq_one_right tot

/-! ### The forms of the chain -/

variable {q : ℕ}

/-- `I(X₀ … X_j ; X_{j+1})` on the columns `X₀, …, X_{q+1}`. -/
def link (j : Fin (q + 1)) : Finset (Fin (q + 2)) → ℝ :=
  Pi.single (Iic j.castSucc) 1 + Pi.single {j.succ} 1 - Pi.single (Iic j.succ) 1

theorem form_link (j : Fin (q + 1)) (h : Finset (Fin (q + 2)) → ℝ) :
    form (link j) h = h (Iic j.castSucc) + h {j.succ} - h (Iic j.succ) := by
  simp [form, link, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, Pi.single_apply]

/-- The sum of the entropies less the joint entropy. -/
def correlation (V : Type) [Fintype V] : Finset V → ℝ := ∑ v, Pi.single {v} 1 - Pi.single univ 1

theorem form_correlation {V : Type} [Fintype V] (h : Finset V → ℝ) :
    form (correlation V) h = ∑ v, h {v} - h univ := by
  have e (A : Finset V) : correlation V A * h A =
      ∑ v, (Pi.single {v} 1 : Finset V → ℝ) A * h A - (Pi.single univ 1 : Finset V → ℝ) A * h A := by
    rw [correlation, Pi.sub_apply, Finset.sum_apply, sub_mul, sum_mul]
  rw [form, sum_congr rfl fun A _ => e A, sum_sub_distrib, sum_comm]
  simp [Pi.single_apply]

/-- The forms of the chain telescope. -/
theorem link_sum (h : Finset (Fin (q + 2)) → ℝ) : ∑ j, form (link j) h = form (correlation _) h := by
  have a := Fin.sum_univ_castSucc fun i : Fin (q + 2) => h (Iic i)
  have b := Fin.sum_univ_succ fun i : Fin (q + 2) => h (Iic i)
  have c := Fin.sum_univ_succ fun i : Fin (q + 2) => h {i}
  have z : Iic (0 : Fin (q + 2)) = {0} := by
    ext i
    simp
  have l : Iic (Fin.last (q + 1)) = univ := by
    ext i
    simp [Fin.le_last]
  rw [z] at b
  rw [l] at a
  simp only [form_link, form_correlation, sum_sub_distrib, sum_add_distrib]
  linarith

theorem correlation_valid (V : Type) [Fintype V] (S : Schema V) : Valid S (correlation V) := by
  intro M
  have step (A : Finset V) : M.H A ≤ ∑ v ∈ A, M.H {v} := by
    induction A using Finset.induction_on with
    | empty => rw [sum_empty, M.H_incr.zero]
    | insert v A hv ih =>
      have s := M.H_submodular {v} A
      rw [singleton_inter_of_notMem hv, M.H_incr.zero, ← insert_eq] at s
      rw [sum_insert hv]
      linarith
  rw [form_correlation]
  linarith [step univ]

/-- The sum has price one. -/
theorem correlation_cost : cost (∅ : Schema (Fin (q + 2))) (correlation _) = 1 := by
  refine cost_eq (fun d hd h1 => ?_) ⟨_, crown_incr, crown_univ.le, ?_⟩
  · rw [form_correlation]
    have := sum_nonneg fun (v : Fin (q + 2)) (_ : v ∈ univ) => hd.nonneg {v}
    linarith
  · have z (v : Fin (q + 2)) : crown ({v} : Finset (Fin (q + 2))) = 0 := crown_ne fun e => by
      have := congrArg card e
      rw [card_singleton, card_univ, Fintype.card_fin] at this
      omega
    rw [form_correlation, sum_eq_zero fun v _ => z v, crown_univ]
    norm_num

theorem top_le {V J : Type} [Fintype V] [Fintype J] [Nonempty J] {S : Schema V} (M : Model S)
    (F : J → Finset V → ℝ) (x : M.Ω) (r : ℝ) : M.top F x ≤ r ↔ ∀ j, form (F j) (M.s x) ≤ r := by
  simp [Model.top]

/-- All `q + 1` forms fail by `t` with probability at most `exp (-(q+1) t)`. -/
theorem chain_upper (M : Model (∅ : Schema (Fin (q + 2)))) (t : ℝ) :
    M.prob (fun x => M.top link x ≤ -t) ≤ exp (-((q + 1) * t)) := by
  have b := upper_tail (correlation_valid (Fin (q + 2)) ∅) (by rw [correlation_cost]; exact one_pos) M
    ((q + 1) * t)
  rw [correlation_cost, div_one] at b
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => M.law.nonneg x) b
  refine mem_filter.mpr ⟨mem_univ x, ?_⟩
  change form (correlation _) (M.s x) ≤ _
  rw [← link_sum]
  refine (sum_le_card_nsmul _ _ _ fun j _ => (top_le M link x _).mp (mem_filter.mp hx).2 j).trans
    (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### The chain that copies or resamples -/

section walk
variable {G : Type} [Fintype G] [AddCommGroup G]

/-- Weights of the increments: the first symbol is uniform, later increments
vanish except with probability `δ`, when they are uniform. -/
def jump (δ : ℝ) (i : Fin (q + 2)) (z : G) : ℝ :=
  if i = 0 then (Fintype.card G : ℝ)⁻¹ else (if z = 0 then 1 - δ else 0) + δ / Fintype.card G

variable {δ : ℝ}

theorem card_group_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)

theorem jump_pos (h0 : 0 < δ) (h1 : δ < 1) (i : Fin (q + 2)) (z : G) : 0 < jump δ i z := by
  have c := card_group_pos (G := G)
  unfold jump
  split
  · positivity
  · refine add_pos_of_nonneg_of_pos ?_ (div_pos h0 c)
    split <;> linarith

theorem jump_law (h0 : 0 < δ) (h1 : δ < 1) (i : Fin (q + 2)) : Law (jump δ i : G → ℝ) := by
  have c := (card_group_pos (G := G)).ne'
  refine ⟨fun z => (jump_pos h0 h1 i z).le, ?_⟩
  unfold jump
  by_cases hi : i = 0
  · simp only [if_pos hi, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ c
  · simp only [if_neg hi, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
      nsmul_eq_mul]
    field_simp
    ring

/-- Partial sums of the increments. -/
def walk (x : Fin (q + 2) → G) (j : Fin (q + 2)) : G := ∑ k ∈ Iic j, x k

theorem walk_agree (x y : Fin (q + 2) → G) (j : Fin (q + 2)) :
    Agree (Iic j) (walk x) (walk y) ↔ ∀ i ∈ Iic j, x i = y i := by
  constructor
  · intro h i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      have e := h i hi
      have s : Iic i = insert i (Iio i) := by
        ext k
        simp [le_iff_eq_or_lt]
      unfold walk at e
      rw [s, sum_insert (by simp), sum_insert (by simp), sum_congr rfl fun k hk =>
        ih k (mem_Iio.mp hk) (mem_Iic.mpr ((mem_Iio.mp hk).le.trans (mem_Iic.mp hi)))] at e
      exact add_right_cancel e
  · intro h i hi
    exact sum_congr rfl fun k hk => h k (mem_Iic.mpr ((mem_Iic.mp hk).trans (mem_Iic.mp hi)))

theorem walk_injective : Function.Injective (walk (q := q) (G := G)) := by
  intro x y e
  funext i
  exact (walk_agree x y i).mp (fun v _ => congrFun e v) i (mem_Iic.mpr le_rfl)

/-- The law of the chain. -/
def chain (q : ℕ) (G : Type) [Fintype G] [AddCommGroup G] {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    Model (∅ : Schema (Fin (q + 2))) where
  Ω := Fin (q + 2) → G
  α := G
  fin := inferInstance
  row := walk
  distinct := walk_injective
  obeys _ hd := absurd hd (Set.notMem_empty _)
  p := indep (jump δ)
  law := indep_law (w := jump δ) (jump_law h0 h1)
  pos := indep_pos (w := jump δ) (jump_pos h0 h1)

variable (h0 : 0 < δ) (h1 : δ < 1)

theorem chain_prefix (x : Fin (q + 2) → G) (j : Fin (q + 2)) :
    (chain q G h0 h1).s x (Iic j) = -log (∏ i ∈ Iic j, jump δ i (x i)) := by
  have m := indep_mass (jump_law (q := q) (G := G) h0 h1) ((chain q G h0 h1).key (Iic j)) (Iic j) x
    fun y => ((chain q G h0 h1).key_eq).trans (walk_agree y x j)
  exact congrArg (fun r => -log r) m

theorem chain_single (x : Fin (q + 2) → G) (j : Fin (q + 2)) :
    (chain q G h0 h1).s x {j} = log (Fintype.card G) := by
  have k (y z : Fin (q + 2) → G) : (chain q G h0 h1).key {j} y = (chain q G h0 h1).key {j} z ↔
      walk y j = walk z j :=
    ((chain q G h0 h1).key_eq).trans ⟨fun h => h j (mem_singleton_self j), fun h v hv => by
      rw [mem_singleton.mp hv]
      exact h⟩
  have u := uniform_of_shift (indep_law (jump_law (q := q) (G := G) h0 h1)) (fun y => walk y j)
    (fun g => Equiv.addRight (Pi.single 0 g)) (fun g y => ?_) (fun g y => ?_) x
  · have l : (chain q G h0 h1).s x {j} = loss (indep (jump δ)) (fun y => walk y j) x :=
      loss_congr k _ x
    rw [l, loss, u, Real.log_inv, neg_neg]
  · refine prod_congr rfl fun i _ => ?_
    unfold jump
    by_cases hi : i = 0
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi]
      simp [hi]
  · unfold walk
    simp only [Equiv.coe_addRight, Pi.add_apply, sum_add_distrib]
    congr 1
    rw [sum_eq_single 0 (fun k _ hk => by rw [Pi.single_eq_of_ne hk])
      fun h => absurd (mem_Iic.mpr (Fin.zero_le j)) h, Pi.single_eq_same]

/-- A nonzero increment makes the observed information equal to `log δ`. -/
theorem chain_link (x : Fin (q + 2) → G) (j : Fin (q + 1)) (hx : x j.succ ≠ 0) :
    form (link j) ((chain q G h0 h1).s x) = log δ := by
  have s : Iic j.succ = insert j.succ (Iic j.castSucc) := by
    ext k
    simp only [mem_insert, mem_Iic]
    rw [le_iff_eq_or_lt, Fin.le_castSucc_iff]
  have n : j.succ ∉ Iic j.castSucc := by
    rw [mem_Iic, not_le]
    exact Fin.castSucc_lt_succ
  have p : ∏ i ∈ Iic j.castSucc, jump δ i (x i) ≠ 0 :=
    (prod_pos fun i _ => jump_pos h0 h1 i (x i)).ne'
  have c := card_group_pos (G := G)
  have w : jump δ j.succ (x j.succ) = δ / Fintype.card G := by
    rw [jump, if_neg (Fin.succ_ne_zero j), if_neg hx, zero_add]
  refine (form_link j _).trans ?_
  rw [chain_prefix, chain_prefix, chain_single, s, prod_insert n, w,
    Real.log_mul (div_pos h0 c).ne' p, Real.log_div h0.ne' c.ne']
  ring

/-- The chance that every step changes the symbol. -/
theorem chain_event : ((Fintype.card G - 1) / Fintype.card G * δ) ^ (q + 1) ≤
    (chain q G h0 h1).prob fun x => (chain q G h0 h1).top link x ≤ log δ := by
  let T : Fin (q + 2) → Finset G := fun i => if i = 0 then univ else univ.erase 0
  have c := card_group_pos (G := G)
  have e : ∑ x : Fin (q + 2) → G, (if ∀ i, x i ∈ T i then indep (jump δ) x else 0) =
      ((Fintype.card G - 1) / Fintype.card G * δ) ^ (q + 1) := by
    rw [indep_box, Fin.prod_univ_succ]
    have a : ∑ z ∈ T 0, jump δ (0 : Fin (q + 2)) z = 1 := (jump_law h0 h1 0).total
    have b (i : Fin (q + 1)) : ∑ z ∈ T i.succ, jump δ i.succ z =
        (Fintype.card G - 1) / Fintype.card G * δ := by
      have t : T i.succ = univ.erase 0 := if_neg (Fin.succ_ne_zero i)
      rw [t, sum_congr rfl (g := fun _ => δ / Fintype.card G) fun z hz => by
        rw [jump, if_neg (Fin.succ_ne_zero i), if_neg (mem_erase.mp hz).1, zero_add], sum_const,
        card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      ring
    rw [a, one_mul, prod_congr rfl fun i _ => b i, prod_const, card_univ, Fintype.card_fin]
  rw [← e, ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ =>
    (chain q G h0 h1).law.nonneg x
  refine mem_filter.mpr ⟨mem_univ x, (top_le _ _ _ _).mpr fun j => ?_⟩
  have m := (mem_filter.mp hx).2 j.succ
  rw [show T j.succ = univ.erase 0 from if_neg (Fin.succ_ne_zero j)] at m
  exact (chain_link h0 h1 x j (mem_erase.mp m).1).le

end walk

/-- For every `t > 0` the largest probability that all `q + 1` mutual
informations fail by `t` is exactly `exp (-(q+1) t)`. -/
theorem chain_exact (q : ℕ) {t : ℝ} (ht : 0 < t) :
    topLaws (∅ : Schema (Fin (q + 2))) link t = exp (-((q + 1) * t)) := by
  refine le_antisymm (csSup_le ⟨_, Model.single _, rfl⟩ ?_) ?_
  · rintro _ ⟨M, rfl⟩
    exact chain_upper M t
  have h0 : 0 < exp (-t) := exp_pos _
  have h1 : exp (-t) < 1 := by
    rw [← Real.exp_zero]
    exact exp_lt_exp.mpr (neg_neg_of_pos ht)
  have f : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  have l := (f.mul_const (exp (-t))).pow (q + 1)
  rw [sub_zero, one_mul, ← Real.exp_nat_mul] at l
  have e : ((q + 1 : ℕ) : ℝ) * -t = -((q + 1) * t) := by
    push_cast
    ring
  rw [e] at l
  refine le_of_tendsto' l fun n => ?_
  have b := chain_event (q := q) (G := ZMod (n + 1)) h0 h1
  rw [Real.log_exp, ZMod.card] at b
  refine le_trans (le_of_eq ?_) (b.trans (le_csSup (topLaws_bdd t) ⟨_, rfl⟩))
  congr 2
  push_cast
  field_simp

/-! ### Table 1 -/

section fill
variable {V W : Type} [Fintype V] [Fintype W]

/-- Repeated and constant columns: column `w` is the column `c w`, or constant. -/
def Model.fill (M : Model (∅ : Schema V)) (c : W → Option V) (hc : ∀ v, ∃ w, c w = some v) :
    Model (∅ : Schema W) where
  Ω := M.Ω
  α := Option M.α
  fin := M.fin
  row x w := (c w).map (M.row x)
  distinct x y e := M.distinct (funext fun v => by
    obtain ⟨w, hw⟩ := hc v
    have := congrFun e w
    simpa [hw] using this)
  obeys _ hd := absurd hd (Set.notMem_empty _)
  p := M.p
  law := M.law
  pos := M.pos

theorem Model.fill_s (M : Model (∅ : Schema V)) {c : W → Option V} (hc : ∀ v, ∃ w, c w = some v)
    (x : M.Ω) {A : Finset W} {B : Finset V} (h : ∀ v, v ∈ B ↔ ∃ w ∈ A, c w = some v) :
    (M.fill c hc).s x A = M.s x B := by
  refine loss_congr (fun x y => ((M.fill c hc).key_eq).trans (Iff.trans ?_ M.key_eq.symm)) M.p x
  change (∀ w ∈ A, (c w).map (M.row x) = (c w).map (M.row y)) ↔ ∀ v ∈ B, M.row x v = M.row y v
  constructor
  · intro e v hv
    obtain ⟨w, hw, cw⟩ := (h v).mp hv
    have := e w hw
    simpa [cw] using this
  · intro e w hw
    cases cw : c w with
    | none => rfl
    | some v => exact congrArg some (e v ((h v).mpr ⟨w, hw, cw⟩))

end fill

/-- The conditional entropy `H(X | Y)`. -/
def condEntropy : Finset (Fin 2) → ℝ := Pi.single univ 1 - Pi.single {1} 1

/-- First row of Table 1: the observed conditional entropy is never negative. -/
theorem table_conditional_entropy {t : ℝ} (ht : 0 < t) : supLaws ∅ condEntropy t = 0 := by
  have z (M : Model (∅ : Schema (Fin 2))) :
      M.prob (fun x => form condEntropy (M.s x) ≤ -t) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have h : form condEntropy (M.s x) ≤ -t := (mem_filter.mp hx).2
    have e : form condEntropy (M.s x) = M.s x univ - M.s x {1} := by
      simp [form, condEntropy, sub_mul, sum_sub_distrib, Pi.single_apply]
    have := (M.s_incr x).mono (subset_univ {1})
    rw [e] at h
    linarith
  refine le_antisymm (csSup_le ⟨_, Model.single _, rfl⟩ ?_)
    (le_csSup ⟨1, ?_⟩ ⟨Model.single _, (z _).symm⟩)
  · rintro _ ⟨M, rfl⟩
    exact (z M).le
  · rintro _ ⟨M, rfl⟩
    exact M.prob_le_one _

theorem condInfo_valid (S : Schema (Fin 3)) : Valid S condInfo := by
  intro M
  have s : M.H univ + M.H {2} ≤ M.H {0, 2} + M.H {1, 2} := by
    convert M.H_submodular {0, 2} {1, 2} using 3 <;> ext v <;> fin_cases v <;> simp
  rw [form_condInfo]
  linarith

/-- Second row of Table 1, an equality for every `t > 0`. -/
theorem table_conditional_information {t : ℝ} (ht : 0 < t) : supLaws ∅ condInfo t = exp (-t) := by
  refine le_antisymm (csSup_le ⟨_, Model.single _, rfl⟩ ?_) ?_
  · rintro _ ⟨M, rfl⟩
    have b := upper_tail (condInfo_valid ∅) (by rw [cost_condInfo]; exact one_pos) M t
    rwa [cost_condInfo, div_one] at b
  · have e : topLaws (∅ : Schema (Fin 2)) (link (q := 0)) t = exp (-t) :=
      (chain_exact 0 ht).trans (by rw [Nat.cast_zero, zero_add, one_mul])
    rw [← e]
    refine csSup_le ⟨_, Model.single _, rfl⟩ ?_
    rintro _ ⟨M, rfl⟩
    have hc : ∀ v : Fin 2, ∃ w : Fin 3, (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) w =
        some v := by decide
    refine le_csSup_of_le ⟨1, ?_⟩ ⟨M.fill _ hc, rfl⟩ (sum_le_sum_of_subset_of_nonneg
      (fun x hx => ?_) fun x _ _ => M.law.nonneg x)
    · rintro _ ⟨N, rfl⟩
      exact N.prob_le_one _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have l := (top_le M link x _).mp (mem_filter.mp hx).2 0
    rw [form_link] at l
    refine le_trans (le_of_eq ?_) l
    rw [form_condInfo, M.fill_s hc x (A := {0, 2}) (B := Iic (Fin.castSucc 0)) (by decide),
      M.fill_s hc x (A := {1, 2}) (B := {Fin.succ 0}) (by decide),
      M.fill_s hc x (A := univ) (B := Iic (Fin.succ 0)) (by decide),
      M.fill_s hc x (A := {2}) (B := ∅) (by decide), (M.s_incr x).zero, sub_zero]

/-- `I(X;Y)` and `I(XY;Z)` on the columns `X, Y, Z`. -/
def pairForms : Fin 2 → Finset (Fin 3) → ℝ :=
  ![Pi.single {0} 1 + Pi.single {1} 1 - Pi.single {0, 1} 1,
    Pi.single {0, 1} 1 + Pi.single {2} 1 - Pi.single univ 1]

theorem pairForms_eq : pairForms = link (q := 1) := by
  funext j
  fin_cases j
  · change Pi.single {0} 1 + Pi.single {1} 1 - Pi.single {0, 1} 1 =
      Pi.single (Iic (Fin.castSucc 0)) 1 + Pi.single {Fin.succ 0} 1 - Pi.single (Iic (Fin.succ 0)) 1
    rw [show Iic (Fin.castSucc 0 : Fin 3) = {0} by decide,
      show Iic (Fin.succ 0 : Fin 3) = {0, 1} by decide]
    rfl
  · change Pi.single {0, 1} 1 + Pi.single {2} 1 - Pi.single univ 1 =
      Pi.single (Iic (Fin.castSucc 1)) 1 + Pi.single {Fin.succ 1} 1 - Pi.single (Iic (Fin.succ 1)) 1
    rw [show Iic (Fin.castSucc 1 : Fin 3) = {0, 1} by decide,
      show Iic (Fin.succ 1 : Fin 3) = univ by decide]
    rfl

/-- Third row of Table 1, an equality for every `t > 0`. -/
theorem table_pair {t : ℝ} (ht : 0 < t) : topLaws ∅ pairForms t = exp (-(2 * t)) := by
  rw [pairForms_eq, chain_exact 1 ht]
  norm_num

/-- Fourth row of Table 1: the Zhang–Yeung form, up to a constant factor. -/
theorem table_zhang_yeung : ∃ C > 0, ∀ t > 0,
    C * exp (-t / 6) ≤ supLaws ∅ zy t ∧ supLaws ∅ zy t ≤ exp (-t / 6) := by
  obtain ⟨C, hC, h⟩ := tail_bounds (zhang_yeung ∅) (by rw [cost_zy]; norm_num)
  rw [cost_zy] at h
  exact ⟨C, hC, fun t ht => ⟨(h t ht).1.trans (h t ht).2.1, (h t ht).2.2⟩⟩

end Deviation
