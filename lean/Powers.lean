import Shannon
import FiberPower

/-! Theorem 5: the least exponent for signed products of full fiber sizes. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Deviation

variable {V : Type} [Fintype V] {S : Schema V} {a : Finset V → ℝ} {u : ℝ}

namespace Model
variable (M : Model S)

/-- The number of rows. -/
def rows : ℕ := Fintype.card M.Ω

/-- The number of rows which agree with `x` on `A`. -/
def fib (A : Finset V) (x : M.Ω) : ℕ := fiber (M.key A) x

/-- The sum over rows of the signed product of fiber sizes. -/
def power (a : Finset V → ℝ) : ℝ := ∑ x, ∏ A, (M.fib A x : ℝ) ^ a A

theorem rows_pos : 0 < M.rows := Fintype.card_pos

theorem fib_pos (A : Finset V) (x : M.Ω) : 0 < M.fib A x := by
  unfold fib fiber
  exact card_pos.mpr ⟨x, by simp⟩

theorem prod_fib (a : Finset V → ℝ) (x : M.Ω) :
    ∏ A, (M.fib A x : ℝ) ^ a A = exp (form a fun A => log (M.fib A x)) := by
  rw [form, exp_sum]
  refine prod_congr rfl fun A _ => ?_
  rw [Real.rpow_def_of_pos (by exact_mod_cast M.fib_pos A x), mul_comm]

variable {M}

theorem Table.fib_log (h : M.Table) (A : Finset V) (x : M.Ω) :
    log (M.fib A x) = log M.rows - M.s x A := by
  have e : M.s x A = loss (uniform M.Ω) (M.key A) x := by rw [s, h.eq]
  rw [e]
  exact fiber_log (M.key A) x

end Model

/-- The form whose moment prices the exponent `∑ a + u`. -/
def lift (a : Finset V → ℝ) (u : ℝ) : Finset V → ℝ := a + Pi.single univ (u - 1)

theorem form_lift (a v : Finset V → ℝ) (u : ℝ) : form (lift a u) v = form a v + (u - 1) * v univ := by
  simp [form, lift, add_mul, sum_add_distrib, Pi.single_apply, ite_mul]

theorem moment_lift {M : Model S} (h : M.Table) (a : Finset V → ℝ) (u : ℝ) :
    M.moment (lift a u) 1 = M.power a / (M.rows : ℝ) ^ ((∑ A, a A) + u) := by
  have hm : (0 : ℝ) < M.rows := by exact_mod_cast M.rows_pos
  unfold Model.moment Model.power
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  have e : form a (fun A => log (M.fib A x)) = (∑ A, a A) * log M.rows - form a (M.s x) := by
    simp only [h.fib_log, form, mul_sub, sum_sub_distrib, sum_mul]
  rw [M.prod_fib, M.p_eq_exp, h.s_univ, form_lift, h.s_univ, e,
    Real.rpow_def_of_pos hm, ← exp_add, ← exp_sub]
  congr 1
  change -log (M.rows : ℝ) + -1 * (_ + (u - 1) * log (M.rows : ℝ)) = _
  ring

/-! ### The largest contribution of a nonempty family -/

/-- The cost with the full set required; it can be negative. -/
def topCost (S : Schema V) (a : Finset V → ℝ) : ℝ :=
  sSup {r | ∃ U, UpFamily S U ∧ univ ∈ U ∧ r = gain S a U}

theorem topCost_greatest (ne : cl S ∅ ≠ univ) (a : Finset V → ℝ) :
    IsGreatest {r | ∃ U, UpFamily S U ∧ univ ∈ U ∧ r = gain S a U} (topCost S a) := by
  have fin : {r | ∃ U, UpFamily S U ∧ univ ∈ U ∧ r = gain S a U}.Finite := by
    refine (Set.finite_range (gain S a)).subset ?_
    rintro _ ⟨U, _, _, rfl⟩
    exact ⟨U, rfl⟩
  refine ⟨Set.Nonempty.csSup_mem ⟨_, {univ}, ⟨?_, ?_, ?_⟩, mem_singleton_self _, rfl⟩ fin,
    fun r hr => le_csSup fin.bddAbove hr⟩
  · intro C hC
    rw [mem_singleton.mp hC]
    exact closed_univ'
  · intro C hC C' _ s
    rw [mem_singleton.mp hC] at s
    exact mem_singleton.mpr (univ_subset_iff.mp s)
  · exact fun h => ne (mem_singleton.mp h)

theorem UpFamily.top_mem {U : Finset (Finset V)} (h : UpFamily S U) (n : U.Nonempty) :
    univ ∈ U := by
  obtain ⟨C, hC⟩ := n
  exact h.up C hC univ closed_univ' (subset_univ C)

theorem gain_lift (a : Finset V → ℝ) (u : ℝ) {U : Finset (Finset V)} (h : univ ∈ U) :
    gain S (lift a u) U = gain S a U + 1 - u := by
  have : (∑ A with cl S A ∈ U, (Pi.single univ (u - 1) : Finset V → ℝ) A) = u - 1 := by
    simp [Pi.single_apply, h]
  simp only [gain, lift, Pi.add_apply, sum_add_distrib, this]
  ring

theorem cost_lift (ne : cl S ∅ ≠ univ) (a : Finset V → ℝ) (u : ℝ) :
    cost S (lift a u) = max 0 (topCost S a + 1 - u) := by
  obtain ⟨⟨U, hU, tU, eU⟩, up⟩ := topCost_greatest ne a
  refine le_antisymm (cost_le fun W hW => ?_) (max_le (cost_nonneg _ _) ?_)
  · rcases W.eq_empty_or_nonempty with rfl | n
    · exact le_max_of_le_left (by simp [gain])
    · have t := hW.top_mem n
      rw [gain_lift a u t]
      refine le_max_of_le_right ?_
      linarith [up ⟨W, hW, t, rfl⟩]
  · rw [eU, ← gain_lift a u tU]
    exact gain_le_cost _ hU

/-! ### Entropy profiles of unit joint entropy -/

/-- One random bit shared by all columns outside a proper closed set. -/
def bit {D : Finset V} (hD : Closed S D) (ne : D ≠ univ) : Model S where
  Ω := Bool
  α := Bool
  fin := inferInstance
  row b v := if v ∈ D then false else b
  distinct b c e := by
    obtain ⟨v, hv⟩ : ∃ v, v ∉ D := by
      by_contra h
      push Not at h
      exact ne (eq_univ_iff_forall.mpr h)
    simpa [hv] using congrFun e v
  obeys d hd b c h v hv := by
    by_cases e : b = c
    · rw [e]
    have s : d.1 ⊆ D := fun w hw => by
      by_contra n
      exact e (by simpa [n] using h w hw)
    simp [hD d hd s hv]
  p := uniform Bool
  law := uniform_law Bool
  pos := uniform_pos

theorem bit_H {D : Finset V} (hD : Closed S D) (ne : D ≠ univ) (A : Finset V) :
    (bit hD ne).H A = if A ⊆ D then 0 else log 2 := by
  split
  · rename_i s
    have : ∀ x, (bit hD ne).s x A = 0 := loss_const (bit hD ne).law fun x y => by
      refine ((bit hD ne).key_eq).mpr fun v hv => ?_
      simp [bit, s hv]
    change expect _ (fun x => (bit hD ne).s x A) = _
    simp only [this]
    exact mean_const (bit hD ne).law _
  · rename_i s
    obtain ⟨v, hv, n⟩ := not_subset.mp s
    have : ∀ x, (bit hD ne).s x A = log 2 := by
      intro x
      have k : ∀ x y, (bit hD ne).key A x = (bit hD ne).key A y ↔ id x = id y := by
        refine fun x y => ((bit hD ne).key_eq).trans ⟨fun h => ?_, fun h => ?_⟩
        · have := h v hv
          change x = y
          simpa [bit, n] using this
        · exact fun _ _ => by rw [show x = y from h]
      rw [Model.s, loss_congr k, loss, mass_id]
      change -log (uniform Bool x) = _
      simp [uniform]
    change expect _ (fun x => (bit hD ne).s x A) = _
    simp only [this]
    exact mean_const (bit hD ne).law _

/-- The profile of a shared bit in units of its entropy. -/
def share (D A : Finset V) : ℝ := if A ⊆ D then 0 else 1

theorem share_in {D A : Finset V} (h : A ⊆ D) : share D A = 0 := if_pos h

theorem share_out {D A : Finset V} (h : ¬A ⊆ D) : share D A = 1 := if_neg h

theorem share_mem {D : Finset V} (hD : Closed S D) (ne : D ≠ univ) : share D ∈ cone S := by
  have h := scaled_mem (bit hD ne) (inv_pos.mpr (Real.log_pos one_lt_two))
  convert h using 1
  funext A
  rw [Pi.smul_apply, bit_H, share, smul_eq_mul]
  split
  · simp
  · exact (inv_mul_cancel₀ (Real.log_pos one_lt_two).ne').symm

theorem share_univ {D : Finset V} (ne : D ≠ univ) : share D univ = 1 :=
  if_neg fun h => ne (univ_subset_iff.mp h)

/-- The least value of the form at unit joint entropy. -/
def unitMin (S : Schema V) (a : Finset V → ℝ) : ℝ :=
  sInf {r | ∃ h ∈ cone S, h univ = 1 ∧ r = form a h}

theorem unitMin_least (ne : cl S ∅ ≠ univ) (a : Finset V → ℝ) :
    IsLeast {r | ∃ h ∈ cone S, h univ = 1 ∧ r = form a h} (unitMin S a) := by
  have cpt : IsCompact {h | h ∈ cone S ∧ h univ = 1} := by
    refine (isCompact_Icc (a := (0 : Finset V → ℝ)) (b := fun _ => 1)).of_isClosed_subset
      ((cone_closed S).inter (isClosed_eq (continuous_apply univ) continuous_const)) ?_
    rintro h ⟨hh, h1⟩
    exact ⟨fun A => (cone_incr hh).nonneg A, fun A => h1 ▸ (cone_incr hh).le_top A⟩
  obtain ⟨h, ⟨hh, h1⟩, mn⟩ := cpt.exists_isMinOn ⟨share (cl S ∅), share_mem (closed_cl S ∅) ne, share_univ ne⟩
    (continuous_form a).continuousOn
  have l : IsLeast {r | ∃ h ∈ cone S, h univ = 1 ∧ r = form a h} (form a h) := by
    refine ⟨⟨h, hh, h1, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, g1, rfl⟩
    exact mn ⟨hg, g1⟩
  rwa [unitMin, l.csInf_eq]

theorem cone_eq_zero {h : Finset V → ℝ} (hh : h ∈ cone S) (h0 : h univ = 0) : h = 0 :=
  funext fun A => le_antisymm (((cone_incr hh).le_top A).trans_eq h0) ((cone_incr hh).nonneg A)

theorem valid_lift (ne : cl S ∅ ≠ univ) (a : Finset V → ℝ) (u : ℝ) :
    Valid S (lift a u) ↔ 1 - unitMin S a ≤ u := by
  obtain ⟨⟨g, hg, g1, eg⟩, low⟩ := unitMin_least ne a
  rw [valid_iff]
  constructor
  · intro v
    have := v g hg
    rw [form_lift, g1, ← eg] at this
    linarith
  · intro b h hh
    rcases (cone_incr hh).nonneg univ |>.eq_or_lt with e | e
    · rw [cone_eq_zero hh e.symm, form_zero]
    · have := low ⟨(h univ)⁻¹ • h, cone_smul hh (inv_pos.mpr e).le, by
        simp [inv_mul_cancel₀ e.ne'], rfl⟩
      rw [form_smul, le_inv_mul_iff₀ e] at this
      rw [form_lift]
      nlinarith

/-- The exponent of equation (15). -/
def exponent (S : Schema V) (a : Finset V → ℝ) : ℝ :=
  (∑ A, a A) + max (1 - unitMin S a) (topCost S a)

/-- **Theorem 5**: the inequality holds on every nonempty permitted table
exactly when the exponent is at least the value (15). -/
theorem full_fibers (ne : cl S ∅ ≠ univ) (a : Finset V → ℝ) (θ : ℝ) :
    (∀ M : Model S, M.Table → M.power a ≤ (M.rows : ℝ) ^ θ) ↔ exponent S a ≤ θ := by
  obtain ⟨u, rfl⟩ : ∃ u, θ = (∑ A, a A) + u := ⟨θ - ∑ A, a A, by ring⟩
  have t := (one_observation (S := S) (a := lift a u) one_pos).out 0 2
  rw [valid_lift ne, one_mul, cost_lift ne] at t
  have e : exponent S a ≤ (∑ A, a A) + u ↔
      1 - unitMin S a ≤ u ∧ max 0 (topCost S a + 1 - u) ≤ 1 := by
    rw [exponent, add_le_add_iff_left, max_le_iff, max_le_iff]
    refine and_congr_right fun _ => ⟨fun h => ⟨zero_le_one, by linarith⟩, fun h => by linarith [h.2]⟩
  rw [e, t]
  refine forall_congr' fun M => imp_congr_right fun h => ?_
  rw [moment_lift h, div_le_one (Real.rpow_pos_of_pos (by exact_mod_cast M.rows_pos) _)]

/-- No finite multiplicative constant permits a smaller exponent. -/
theorem fibers_unbounded (ne : cl S ∅ ≠ univ) (a : Finset V → ℝ) {θ : ℝ} (h : θ < exponent S a)
    (L : ℝ) : ∃ M : Model S, M.Table ∧ L * (M.rows : ℝ) ^ θ < M.power a := by
  obtain ⟨u, rfl⟩ : ∃ u, θ = (∑ A, a A) + u := ⟨θ - ∑ A, a A, by ring⟩
  have bad : ¬(Valid S (lift a u) ∧ 1 * cost S (lift a u) ≤ 1) := by
    intro g
    have t := (one_observation (S := S) (a := lift a u) one_pos).out 0 2
    refine absurd ((full_fibers ne a _).mp fun M tab => ?_) (not_le.mpr h)
    have b := t.mp g M tab
    rwa [moment_lift tab, div_le_one (Real.rpow_pos_of_pos (by exact_mod_cast M.rows_pos) _)] at b
  obtain ⟨M, tab, b⟩ := moment_unbounded one_pos bad L
  refine ⟨M, tab, ?_⟩
  rwa [moment_lift tab, lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast M.rows_pos) _)] at b

end Deviation
