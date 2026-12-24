import Degrees

/-! The degree statistics as a function of the order on the closed unit
interval, including both extremes, and the test for uniform convergence of
finitely many such functions along one sequence of tables. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ENNReal
open Finset Real Filter Topology
namespace Deviation

/-! ### Counting projections -/

section counts
variable {Ω α β : Type} [Fintype Ω] [Nonempty Ω]

/-- With a single key every order counts the values. -/
theorem orderStat_const {f : Ω → α} (hf : ∀ x y, f x = f y) (g : Ω → β) {p : ℝ≥0∞} (h0 : p ≠ 0) :
    orderStat f g p = (keys g).card := by
  have d (x : Ω) : degree f g (f x) = (keys g).card := by
    have : block f (f x) = univ := filter_true_of_mem fun y _ => hf y x
    unfold degree choices keys
    rw [this]
  obtain ⟨x⟩ := ‹Nonempty Ω›
  by_cases hp : p = ⊤
  · subst hp
    obtain ⟨y, e⟩ := maxDegree_attained f g
    rw [orderStat_top, ← e, d]
  · have k : keys f = {f x} := by
      ext a
      rw [mem_keys, mem_singleton]
      exact ⟨fun ⟨y, e⟩ => e ▸ hf y x, fun e => ⟨x, e.symm⟩⟩
    rw [orderStat, if_neg hp, k, sum_singleton, d, one_div,
      Real.rpow_rpow_inv (Nat.cast_nonneg _) (ENNReal.toReal_pos h0 hp).ne']

theorem keys_pos (f : Ω → α) : 0 < (keys f).card := card_pos.mpr (univ_nonempty.image _)

theorem keys_inj {f : Ω → α} (h : Function.Injective f) : (keys f).card = Fintype.card Ω :=
  (card_image_of_injective _ h).trans card_univ

theorem degree_inj (f : Ω → α) {g : Ω → β} (h : Function.Injective g) (x : Ω) :
    degree f g (f x) = fiber f x := card_image_of_injective _ h

theorem entropy_le_both {q : Ω → ℝ} (hq : Law q) (f : Ω → α) (g : Ω → β) :
    entropy q f ≤ entropy q (both f g) := by
  refine mean_mono hq.nonneg fun x hx => neg_le_neg ?_
  exact Real.log_le_log (hx.trans_le (mass_ge hq.nonneg _ x))
    (mass_mono hq.nonneg x fun _ _ e => congrArg Prod.fst e)

end counts

variable {V : Type} [Fintype V] {S : Schema V}

namespace Model
variable (M : Model S)

/-- The empty key counts the projection at every order. -/
theorem stat_empty (B : Finset V) {p : ℝ≥0∞} (h0 : p ≠ 0) :
    M.stat ∅ B p = (keys (M.key B)).card := orderStat_const M.key_empty _ h0

theorem stat_size {p : ℝ≥0∞} (h0 : p ≠ 0) : M.stat ∅ univ p = Fintype.card M.Ω := by
  rw [M.stat_empty univ h0, keys_inj M.key_univ]

variable {M}

/-- A local query with all columns prescribes the loss. -/
theorem Table.degLog_loss (t : M.Table) (A : Finset V) (x : M.Ω) :
    M.degLog A univ x = log (Fintype.card M.Ω) - M.s x A := by
  refine Eq.trans ?_ (t.fib_log A x)
  rw [degLog, localLog, degree_inj _ M.key_univ]
  rfl

variable (M)

/-! ### The function of the order -/

/-- `p = τ / (1 - τ)`, infinite at one. -/
def _root_.Deviation.tauOrder (τ : ℝ) : ℝ≥0∞ := ENNReal.ofReal τ / ENNReal.ofReal (1 - τ)

theorem _root_.Deviation.tauOrder_ne {τ : ℝ} (h : 0 < τ) : tauOrder τ ≠ 0 :=
  (ENNReal.div_pos (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top).ne'

theorem _root_.Deviation.tauOrder_one : tauOrder 1 = ⊤ := by
  simp [tauOrder]

theorem _root_.Deviation.tauOrder_mid {τ : ℝ} (h1 : τ < 1) :
    tauOrder τ = ENNReal.ofReal (τ / (1 - τ)) :=
  (ENNReal.ofReal_div_of_pos (sub_pos.mpr h1)).symm

theorem _root_.Deviation.tauOrder_inv {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    ((tauOrder τ)⁻¹).toReal = (1 - τ) / τ := by
  rw [tauOrder, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
    (Or.inr (ENNReal.ofReal_pos.mpr h0).ne'), ENNReal.toReal_div,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1), ENNReal.toReal_ofReal h0.le]

/-- `G_{A,B}(τ)`. -/
def curve (A B : Finset V) (τ : ℝ) : ℝ :=
  if τ = 0 then log (keys (M.key A)).card else τ * log (M.stat A B (tauOrder τ))

theorem curve_zero (A B : Finset V) : M.curve A B 0 = log (keys (M.key A)).card := if_pos rfl

theorem curve_one (A B : Finset V) : M.curve A B 1 = log (M.stat A B ⊤) := by
  rw [curve, if_neg one_ne_zero, one_mul, tauOrder_one]

theorem curve_mid (A B : Finset V) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    M.curve A B τ = τ * log (M.stat A B (ENNReal.ofReal (τ / (1 - τ)))) := by
  rw [curve, if_neg h0.ne', tauOrder_mid h1]

/-- The linear function of `τ` attached to a law. -/
def value (q : M.Ω → ℝ) (A B : Finset V) (τ : ℝ) : ℝ :=
  τ * gap q (M.key A) (M.key B) + (1 - τ) * entropy q (M.key A)

/-- `G` is the maximum of `τ H(Y_B | Y_A) + (1 - τ) H(Y_A)` over the laws of
a row, at both endpoints as well. -/
theorem curve_greatest (A B : Finset V) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {r | ∃ q, Law q ∧ r = M.value q A B τ} (M.curve A B τ) := by
  rcases hτ.1.eq_or_lt with e | h0
  · subst e
    have z : powerSum (M.key A) (M.key B) 0 = (keys (M.key A)).card := by
      simp [powerSum]
    have v (q : M.Ω → ℝ) : M.value q A B 0 = entropy q (M.key A) := by simp [value]
    rw [curve_zero, ← z]
    constructor
    · obtain ⟨q, hq, e⟩ := order_attained (M.key A) (M.key B) 0
      exact ⟨q, hq, by rw [v, ← e]; ring⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [v]
      have := order_bound (M.key A) (M.key B) le_rfl hq
      linarith
  · have k (q : M.Ω → ℝ) : M.value q A B τ = τ * (gap q (M.key A) (M.key B) +
        ((tauOrder τ)⁻¹).toReal * entropy q (M.key A)) := by
      rw [value, tauOrder_inv h0 hτ.2]
      field_simp
    rw [curve, if_neg h0.ne']
    constructor
    · obtain ⟨q, hq, e⟩ := stat_attained (M.key A) (M.key B) (tauOrder_ne h0)
      exact ⟨q, hq, by rw [k, e]; rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [k]
      exact mul_le_mul_of_nonneg_left (stat_bound _ _ (tauOrder_ne h0) hq) h0.le

theorem curve_convex (A B : Finset V) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (M.curve A B) := by
  refine ⟨convex_Icc 0 1, fun σ hσ τ hτ a b ha hb hab => ?_⟩
  have mem := (convex_Icc (0 : ℝ) 1) hσ hτ ha hb hab
  obtain ⟨⟨q, hq, e⟩, _⟩ := M.curve_greatest A B mem
  have s := (M.curve_greatest A B hσ).2 ⟨q, hq, rfl⟩
  have t := (M.curve_greatest A B hτ).2 ⟨q, hq, rfl⟩
  rw [e]
  simp only [smul_eq_mul] at *
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left s ha)
    (mul_le_mul_of_nonneg_left t hb))
  obtain rfl : b = 1 - a := by linarith
  simp only [value]
  ring

/-- `G` is Lipschitz with constant `log |R|`. -/
theorem curve_lipschitz (A B : Finset V) {σ τ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |M.curve A B σ - M.curve A B τ| ≤ log (Fintype.card M.Ω) * |σ - τ| := by
  have one {σ τ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
      M.curve A B σ - M.curve A B τ ≤ log (Fintype.card M.Ω) * |σ - τ| := by
    obtain ⟨⟨q, hq, e⟩, _⟩ := M.curve_greatest A B hσ
    have t := (M.curve_greatest A B hτ).2 ⟨q, hq, rfl⟩
    have a := entropy_le_both hq (M.key A) (M.key B)
    have b := entropy_le_card hq (both (M.key A) (M.key B))
    have c : 0 ≤ entropy q (M.key A) := by
      refine (mean_const hq 0).symm.trans_le (mean_mono hq.nonneg fun x hx => ?_)
      exact neg_nonneg.mpr (Real.log_nonpos (hx.le.trans (mass_ge hq.nonneg _ x))
        (mass_le_one hq _ x))
    have g : |gap q (M.key A) (M.key B) - entropy q (M.key A)| ≤ log (Fintype.card M.Ω) := by
      rw [abs_le, gap]
      constructor <;> linarith
    calc _ ≤ M.value q A B σ - M.value q A B τ := by rw [e]; exact sub_le_sub_left t _
      _ = (gap q (M.key A) (M.key B) - entropy q (M.key A)) * (σ - τ) := by
          simp only [value]
          ring
      _ ≤ _ := (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right g (abs_nonneg _))
  rw [abs_le]
  constructor
  · have := one hτ hσ
    rw [abs_sub_comm] at this
    linarith
  · exact one hσ hτ

end Model

/-- The query which computes `G` at one parameter: the projection count at
zero and the statistic of order `τ / (1 - τ)` elsewhere. -/
def tauQuery (A B : Finset V) (τ : ℝ) : Global V :=
  if h : 0 < τ then ⟨A, B, tauOrder τ, tauOrder_ne h⟩ else ⟨∅, A, ⊤, ENNReal.top_ne_zero⟩

/-- The factor between the two. -/
def tauScale (τ : ℝ) : ℝ := if 0 < τ then τ else 1

theorem tauScale_pos (τ : ℝ) : 0 < tauScale τ := by
  unfold tauScale
  split
  · assumption
  · exact one_pos

theorem tauScale_le {τ : ℝ} (h : τ ≤ 1) : tauScale τ ≤ 1 := by
  unfold tauScale
  split
  · exact h
  · exact le_rfl

theorem curve_query (M : Model S) (A B : Finset V) {τ : ℝ} (h : 0 ≤ τ) :
    M.curve A B τ = tauScale τ * log (M.stat (tauQuery A B τ).key (tauQuery A B τ).val
      (tauQuery A B τ).order) := by
  rcases h.eq_or_lt with e | h0
  · subst e
    rw [tauQuery, dif_neg (lt_irrefl _), tauScale, if_neg (lt_irrefl _), one_mul,
      M.stat_empty A ENNReal.top_ne_zero, M.curve_zero]
  · rw [tauQuery, dif_pos h0, tauScale, if_pos h0, Model.curve, if_neg h0.ne']

/-! ### Unions of arbitrary tables -/

section cover
variable {Λ T α β : Type} [Fintype Λ] [Fintype T] [Nonempty Λ] [Nonempty T] {Ω : T → Type}
  [∀ s, Fintype (Ω s)] [∀ s, Nonempty (Ω s)] (F : Λ → α) (G : Λ → β) (pl : ∀ s, Ω s → Λ)

theorem cover_lower (s : T) (a : α) :
    degree (fun x => F (pl s x)) (fun x => G (pl s x)) a ≤ degree F G a :=
  union_lower F G (fun (_ : Unit) x => pl s x) () a

theorem cover_keys (s : T) {a : α} (h : a ∈ keys fun x => F (pl s x)) : a ∈ keys F := by
  obtain ⟨x, rfl⟩ := mem_keys.mp h
  exact key_mem F _

/-- Every statistic of a part is at most that of the union. -/
theorem order_mono (s : T) {p : ℝ≥0∞} (h0 : p ≠ 0) :
    log (orderStat (fun x => F (pl s x)) (fun x => G (pl s x)) p) ≤ log (orderStat F G p) := by
  by_cases hp : p = ⊤
  · subst hp
    refine Real.log_le_log (orderStat_pos _ _ _) ?_
    rw [orderStat_top, orderStat_top]
    obtain ⟨x, e⟩ := maxDegree_attained (fun x => F (pl s x)) fun x => G (pl s x)
    rw [← e]
    exact_mod_cast (cover_lower F G pl s _).trans (maxDegree_ge F G (pl s x))
  · have pos : 0 < p.toReal := ENNReal.toReal_pos h0 hp
    rw [log_orderStat _ _ hp, log_orderStat _ _ hp]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (power_pos _ _ _) ?_) ENNReal.toReal_nonneg
    refine (sum_le_sum fun a ha => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun a ha => cover_keys F pl s ha) fun _ _ _ => (exp_pos _).le)
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) pos.le)
    · exact_mod_cast degree_pos _ ha
    · exact_mod_cast cover_lower F G pl s a

variable {pl}

theorem cover_upper (surj : ∀ w, ∃ s x, w = pl s x) (a : α) :
    degree F G a ≤ ∑ s, degree (fun x => F (pl s x)) (fun x => G (pl s x)) a := by
  refine (card_le_card fun b hb => ?_).trans card_biUnion_le
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
  obtain ⟨s, x, rfl⟩ := surj w
  exact mem_biUnion.mpr ⟨s, mem_univ _,
    mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩⟩

/-- At each key one part has at least a `1/k` share of the values. -/
theorem cover_share (surj : ∀ w, ∃ s x, w = pl s x) {a : α} (ha : a ∈ keys F) :
    ∃ s, a ∈ keys (fun x => F (pl s x)) ∧ log (degree F G a) ≤ log (Fintype.card T) +
      log (degree (fun x => F (pl s x)) (fun x => G (pl s x)) a) := by
  obtain ⟨s, _, mx⟩ := exists_max_image (univ : Finset T)
    (fun s => degree (fun x => F (pl s x)) (fun x => G (pl s x)) a) univ_nonempty
  have b : degree F G a ≤ Fintype.card T * degree (fun x => F (pl s x)) (fun x => G (pl s x)) a := by
    refine (cover_upper F G surj a).trans ((sum_le_sum fun t ht => mx t ht).trans (le_of_eq ?_))
    rw [sum_const, smul_eq_mul, card_univ]
  have pos := degree_pos G ha
  have d : 0 < degree (fun x => F (pl s x)) (fun x => G (pl s x)) a :=
    Nat.pos_of_ne_zero fun z => by
      rw [z, mul_zero] at b
      exact absurd pos (not_lt.mpr b)
  refine ⟨s, by_contra fun n => d.ne' (degree_none n), ?_⟩
  rw [← Real.log_mul (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast d.ne')]
  exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast b)

theorem order_cover (surj : ∀ w, ∃ s x, w = pl s x) {p : ℝ≥0∞} (h0 : p ≠ 0) {m : ℝ}
    (hm : ∀ s, log (orderStat (fun x => F (pl s x)) (fun x => G (pl s x)) p) ≤ m) :
    log (orderStat F G p) ≤ (1 + (p⁻¹).toReal) * log (Fintype.card T) + m := by
  by_cases hp : p = ⊤
  · subst hp
    rw [ENNReal.inv_top, ENNReal.toReal_zero, add_zero, one_mul, orderStat_top]
    obtain ⟨w, e⟩ := maxDegree_attained F G
    obtain ⟨s, hs, b⟩ := cover_share F G surj (key_mem F w)
    obtain ⟨x, k⟩ := mem_keys.mp hs
    rw [← e]
    refine b.trans (add_le_add le_rfl (le_trans ?_ (hm s)))
    rw [orderStat_top, ← k]
    exact Real.log_le_log (by
      exact_mod_cast degree_pos' (fun x => F (pl s x)) (fun x => G (pl s x)) x)
      (by exact_mod_cast maxDegree_ge (fun x => F (pl s x)) (fun x => G (pl s x)) x)
  · have pos : 0 < p.toReal := ENNReal.toReal_pos h0 hp
    simp only [log_orderStat _ _ hp, ENNReal.toReal_inv] at hm ⊢
    set r := p.toReal
    have rr : r⁻¹ * r = 1 := inv_mul_cancel₀ pos.ne'
    have card : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
    have each (s : T) : powerSum (fun x => F (pl s x)) (fun x => G (pl s x)) r ≤ exp (r * m) := by
      rw [← Real.log_le_iff_le_exp (power_pos _ _ _), ← inv_mul_le_iff₀ pos]
      exact hm s
    have b : powerSum F G r ≤ exp (r * log (Fintype.card T) + (log (Fintype.card T) + r * m)) := by
      calc powerSum F G r
          ≤ ∑ a ∈ keys F, ∑ s : T, if a ∈ keys fun x => F (pl s x) then
              exp (r * log (Fintype.card T)) * exp (r *
                log (degree (fun x => F (pl s x)) (fun x => G (pl s x)) a)) else 0 := by
            refine sum_le_sum fun a ha => ?_
            obtain ⟨s, hs, b⟩ := cover_share F G surj ha
            refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left b pos.le)).trans ?_
            rw [mul_add, Real.exp_add]
            refine (le_of_eq (if_pos hs).symm).trans (single_le_sum (f := fun s => if a ∈
              keys fun x => F (pl s x) then exp (r * log (Fintype.card T)) * exp (r *
                log (degree (fun x => F (pl s x)) (fun x => G (pl s x)) a)) else 0)
              (fun t _ => ?_) (mem_univ s))
            split
            · exact (mul_pos (exp_pos _) (exp_pos _)).le
            · exact le_rfl
        _ = ∑ s : T, ∑ a ∈ (keys F).filter (fun a => a ∈ keys fun x => F (pl s x)),
              exp (r * log (Fintype.card T)) * exp (r *
                log (degree (fun x => F (pl s x)) (fun x => G (pl s x)) a)) := by
            rw [sum_comm]
            exact sum_congr rfl fun s _ => (sum_filter _ _).symm
        _ ≤ ∑ _s : T, exp (r * log (Fintype.card T)) * exp (r * m) := by
            refine sum_le_sum fun s _ => ?_
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left (le_trans ?_ (each s)) (exp_pos _).le
            exact sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
              fun _ _ _ => (exp_pos _).le
        _ = _ := by
            rw [sum_const, nsmul_eq_mul, card_univ, Real.exp_add, Real.exp_add,
              Real.exp_log card]
            ring
    have := mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (power_pos F G r)).mpr b)
      (inv_nonneg.mpr pos.le)
    rw [mul_add, mul_add, ← mul_assoc r⁻¹ r, ← mul_assoc r⁻¹ r, rr, one_mul, one_mul] at this
    linarith

theorem keys_cover (surj : ∀ w, ∃ s x, w = pl s x) {m : ℝ}
    (hm : ∀ s, log ((keys fun x => F (pl s x)).card) ≤ m) :
    log ((keys F).card) ≤ log (Fintype.card T) + m := by
  have card : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have pos (s : T) : 0 < (keys fun x => F (pl s x)).card := card_pos.mpr (univ_nonempty.image _)
  have c : (keys F).card ≤ ∑ s, (keys fun x => F (pl s x)).card := by
    refine (card_le_card fun a ha => ?_).trans card_biUnion_le
    obtain ⟨w, rfl⟩ := mem_keys.mp ha
    obtain ⟨s, x, rfl⟩ := surj w
    exact mem_biUnion.mpr ⟨s, mem_univ _, key_mem (fun x => F (pl s x)) x⟩
  rw [Real.log_le_iff_le_exp (by exact_mod_cast card_pos.mpr (univ_nonempty.image _)),
    Real.exp_add, Real.exp_log card]
  calc ((keys F).card : ℝ) ≤ ∑ s, ((keys fun x => F (pl s x)).card : ℝ) := by exact_mod_cast c
    _ ≤ ∑ _s : T, exp m := sum_le_sum fun s _ =>
        (Real.log_le_iff_le_exp (by exact_mod_cast pos s)).mp (hm s)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]

end cover

/-- The table of the rows in a nonempty set. -/
def Model.only (M : Model S) (E : Finset M.Ω) (ne : E.Nonempty) : Model S where
  Ω := {x // x ∈ E}
  α := M.α
  fin := inferInstance
  row x := M.row x.1
  distinct _ _ e := Subtype.ext (M.distinct e)
  obeys d hd x y := M.obeys d hd x.1 y.1
  p := uniform _
  law := @uniform_law _ _ ne.to_subtype
  pos := @uniform_pos _ _ ne.to_subtype

/-- For a table which is the union of `k` tables, `G` exceeds the largest
individual function by at most `log k`, uniformly in the parameter. -/
theorem curve_union (M : Model S) {T : Type} [Fintype T] [Nonempty T] (U : T → Finset M.Ω)
    (ne : ∀ s, (U s).Nonempty) (cover : ∀ x, ∃ s, x ∈ U s) (A B : Finset V) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (univ.sup' univ_nonempty fun s => (M.only (U s) (ne s)).curve A B τ) ≤ M.curve A B τ ∧
      M.curve A B τ ≤ log (Fintype.card T) +
        univ.sup' univ_nonempty fun s => (M.only (U s) (ne s)).curve A B τ := by
  have (s : T) : Nonempty {x // x ∈ U s} := (ne s).to_subtype
  let pl : ∀ s, {x // x ∈ U s} → M.Ω := fun s x => x.1
  have surj : ∀ w, ∃ s x, w = pl s x := fun w => by
    obtain ⟨s, h⟩ := cover w
    exact ⟨s, ⟨w, h⟩, rfl⟩
  have top (s : T) := le_sup' (fun s => (M.only (U s) (ne s)).curve A B τ) (mem_univ s)
  rcases hτ.1.eq_or_lt with e | h0
  · subst e
    simp only [Model.curve_zero] at top ⊢
    refine ⟨sup'_le _ _ fun s _ => Real.log_le_log ?_ ?_, keys_cover (M.key A) surj top⟩
    · exact_mod_cast keys_pos fun x => M.key A (pl s x)
    · exact_mod_cast card_le_card fun a ha => cover_keys (M.key A) pl s ha
  · have o := tauOrder_ne h0
    simp only [Model.curve, if_neg h0.ne'] at top ⊢
    constructor
    · exact sup'_le _ _ fun s _ => mul_le_mul_of_nonneg_left
        (order_mono (M.key A) (M.key B) pl s o) h0.le
    · have b := order_cover (M.key A) (M.key B) surj o (m := τ⁻¹ * univ.sup' univ_nonempty
        fun s => τ * log ((M.only (U s) (ne s)).stat A B (tauOrder τ))) fun s => by
          rw [← div_eq_inv_mul, le_div_iff₀ h0, mul_comm]
          exact top s
      have t := mul_le_mul_of_nonneg_left b h0.le
      rw [tauOrder_inv h0 hτ.2, mul_add, ← mul_assoc, ← mul_assoc τ τ⁻¹, mul_inv_cancel₀ h0.ne',
        one_mul, show τ * (1 + (1 - τ) / τ) = 1 by field_simp; ring, one_mul] at t
      exact t

end Deviation
