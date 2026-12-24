import Joint
import Boxes

/-! Theorem 3 with bounds on the alphabets of the columns. For arbitrary laws
the bound restricts only the entropy part. For uniform tables this fails. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Deviation

namespace Pieces
variable {I : Type} [PartialOrder I] [OrderTop I] [Fintype I]

/-- One private row for every proper closed set. -/
def once (j : I) : ℕ := if j = ⊤ then 0 else 1

/-- Weight `exp (-d)` on every row. -/
def weigh (d : I → ℝ) (x : Table (once (I := I))) : ℝ := exp (-d (zeroOn _ x))

/-- The weights in the origin fiber at `i` sum to `exp (-d i)` up to the
number of closed sets. -/
theorem weigh_fiber {d : I → ℝ} (h : Monotone d) (i : I) :
    let b := mass (weigh d) (label once i) none
    exp (-d i) ≤ b ∧ b ≤ ((Fintype.card I : ℝ) + 1) * exp (-d i) := by
  have e : mass (weigh d) (label once i) none =
      exp (-d ⊤) + ∑ j : I, if i ≤ j then (once j : ℝ) * exp (-d j) else 0 := by
    unfold mass
    rw [Fintype.sum_option, Fintype.sum_sigma, if_pos rfl]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : i ≤ j
    · simp [label, zeroOn, weigh, hj]
    · simp [label, zeroOn, hj]
  dsimp only
  rw [e]
  have nn (j : I) : (0 : ℝ) ≤ if i ≤ j then (once j : ℝ) * exp (-d j) else 0 := by
    split
    · positivity
    · exact le_rfl
  constructor
  · by_cases hi : i = ⊤
    · rw [hi]
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => by rw [← hi]; exact nn j)
    · have s := single_le_sum (f := fun j : I => if i ≤ j then (once j : ℝ) * exp (-d j) else 0)
        (fun j _ => nn j) (mem_univ i)
      simp only [le_refl, if_true, once, if_neg hi, Nat.cast_one, one_mul] at s
      have := exp_pos (-d ⊤)
      simp only [once]
      linarith
  · have a : exp (-d ⊤) ≤ exp (-d i) := exp_le_exp.mpr (neg_le_neg (h le_top))
    have b : ∑ j : I, (if i ≤ j then (once j : ℝ) * exp (-d j) else 0) ≤
        ∑ _j : I, exp (-d i) := by
      refine sum_le_sum fun j _ => ?_
      split
      · rename_i hj
        have o : (once j : ℝ) ≤ 1 := by
          unfold once
          split <;> simp
        exact (mul_le_of_le_one_left (exp_pos _).le o).trans (exp_le_exp.mpr (neg_le_neg (h hj)))
      · exact (exp_pos _).le
    rw [sum_const, card_univ, nsmul_eq_mul] at b
    linarith

end Pieces

variable {V : Type} [Fintype V] {S : Schema V}

theorem keys_le {Ω α : Type} [Fintype Ω] (f : Ω → α) : (keys f).card ≤ Fintype.card Ω :=
  card_image_le.trans_eq card_univ

theorem mass_div {Ω α : Type} [Fintype Ω] (p : Ω → ℝ) (Z : ℝ) (f : Ω → α) (x : Ω) :
    mass (fun y => p y / Z) f x = mass p f x / Z := by
  unfold mass
  rw [sum_div]
  exact sum_congr rfl fun y _ => by rw [ite_div, zero_div]

theorem mass_all {Ω α : Type} [Fintype Ω] (p : Ω → ℝ) {f : Ω → α} {x : Ω}
    (h : ∀ y, f y = f x) : mass p f x = ∑ y, p y := sum_congr rfl fun y _ => if_pos (h y)

/-- Number of symbols in the support of column `i`. -/
def Model.alphabet (M : Model S) (i : V) : ℕ := (keys (M.key {i})).card

theorem Model.alphabet_pos (M : Model S) (i : V) : 0 < M.alphabet i := keys_pos _

/-- A law with a bounded number of rows, one of which has losses following
any prescribed increasing profile. -/
theorem weighted_spike {d : Finset V → ℝ} (hd : Incr S d) :
    ∃ (M : Model S) (x : M.Ω), (∀ A, |M.s x A - d A| ≤ slack S) ∧
      Fintype.card M.Ω ≤ Fintype.card (Flat S) + 1 := by
  let e : Flat S → ℝ := fun C => d C.1
  have he : Monotone e := fun _ _ h => hd.mono h
  have h0 : e ⊥ = 0 := (hd.flat ∅).trans hd.zero
  let m : Flat S → ℕ := Pieces.once
  have sch : Scheme (Pieces.label m) := Pieces.scheme (by simp [m, Pieces.once])
  let row : Pieces.Table m → V → Pieces.Table m := fun x v => Pieces.label m (flat S {v}) x
  have ag (A : Finset V) (x y : Pieces.Table m) :
      Agree A (row x) (row y) ↔ Pieces.label m (flat S A) x = Pieces.label m (flat S A) y := by
    refine (Pieces.generated (fun v => flat S {v}) A (flat S A) (fun C => ?_) x y).symm
    rw [flat_le]
    exact ⟨fun h v hv => flat_le.mpr (singleton_subset_iff.mpr (h hv)),
      fun h v hv => singleton_subset_iff.mp (flat_le.mp (h v hv))⟩
  let Z : ℝ := ∑ x : Pieces.Table m, Pieces.weigh e x
  have Z0 : 0 < Z := sum_pos (fun _ _ => exp_pos _) univ_nonempty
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
      p := fun x => Pieces.weigh e x / Z
      law := ⟨fun x => (div_pos (exp_pos _) Z0).le, by rw [← sum_div, div_self Z0.ne']⟩
      pos := fun x => div_pos (exp_pos _) Z0 }
  let b : Flat S → ℝ := fun i => mass (Pieces.weigh e) (Pieces.label m i) none
  have hb (i : Flat S) : exp (-e i) ≤ b i ∧ b i ≤ ((Fintype.card (Flat S) : ℝ) + 1) * exp (-e i) :=
    Pieces.weigh_fiber he i
  have hZ : b ⊥ = Z := mass_all _ fun x => sch.bottom x none
  have lo := hb ⊥
  rw [hZ, h0, neg_zero, Real.exp_zero, mul_one] at lo
  have logs (i : Flat S) : -e i ≤ log (b i) ∧ log (b i) ≤ slack S - e i := by
    have p := (exp_pos (-e i)).trans_le (hb i).1
    refine ⟨(Real.le_log_iff_exp_le p).mpr (hb i).1, ?_⟩
    refine (Real.log_le_log p (hb i).2).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp, slack]
    ring
  have logZ : 0 ≤ log Z ∧ log Z ≤ slack S :=
    ⟨Real.log_nonneg lo.1, Real.log_le_log Z0 lo.2⟩
  refine ⟨M, (none : Pieces.Table m), fun A => ?_, ?_⟩
  · have l : M.s (none : Pieces.Table m) A =
        loss M.p (Pieces.label m (flat S A)) (none : Pieces.Table m) :=
      loss_congr (fun x y => (M.key_eq).trans (ag A x y)) _ _
    have q : mass M.p (Pieces.label m (flat S A)) (none : Pieces.Table m) = b (flat S A) / Z :=
      mass_div _ _ _ _
    have p := (exp_pos _).trans_le (hb (flat S A)).1
    rw [l, loss, q, Real.log_div p.ne' Z0.ne', ← hd.flat A, abs_le]
    have t := logs (flat S A)
    change -e (flat S A) ≤ _ ∧ _ ≤ slack S - e (flat S A) at t
    change -slack S ≤ -(log (b (flat S A)) - log Z) - e (flat S A) ∧
      -(log (b (flat S A)) - log Z) - e (flat S A) ≤ slack S
    constructor <;> linarith [t.1, t.2, logZ.1, logZ.2]
  · change Fintype.card (Pieces.Table m) ≤ _
    rw [Fintype.card_option, Fintype.card_sigma]
    refine Nat.add_le_add_right ((sum_le_sum fun j _ => ?_).trans_eq
      (by rw [sum_const, card_univ, smul_eq_mul, mul_one] : ∑ _j : Flat S, 1 = _)) 1
    rw [Fintype.card_fin]
    change Pieces.once j ≤ 1
    unfold Pieces.once
    split <;> simp

/-- The upper limit of `log |supp (P n) i| / n` is at most `b i` for every column. -/
def Alphabets (P : ℕ → Model S) (b : V → ℝ) : Prop :=
  ∀ i, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, log ((P n).alphabet i) / n ≤ b i + ε

/-- The pair `(v, r)` occurs along laws whose alphabets satisfy the bounds. -/
def OccursWithin (S : Schema V) (b : V → ℝ) (v : Finset V → ℝ) (r : ℝ) : Prop :=
  ∃ (P : ℕ → Model S) (E : ∀ n, Finset (P n).Ω), Alphabets P b ∧ (∀ n, (E n).Nonempty) ∧
    Tendsto (fun n : ℕ => -log ((P n).mass (E n)) / n) atTop (𝓝 r) ∧
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n, ‖(n : ℝ)⁻¹ • (P n).s x - v‖ ≤ ε

theorem keys_factor {Ω α β : Type} [Fintype Ω] {f : Ω → α} {g : Ω → β}
    (h : ∀ x y, g x = g y → f x = f y) : (keys f).card ≤ (keys g).card := by
  have e : (keys (both f g)).image Prod.fst = keys f := by
    ext a
    rw [mem_image, mem_keys]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, rfl⟩ := mem_keys.mp hz
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, key_mem (both f g) x, rfl⟩
  rw [← e]
  refine card_image_le.trans (card_le_card_of_injOn Prod.snd (fun z hz => ?_) ?_)
  · obtain ⟨x, rfl⟩ := mem_keys.mp hz
    exact key_mem g x
  · intro z hz w hw t
    obtain ⟨x, rfl⟩ := mem_keys.mp hz
    obtain ⟨y, rfl⟩ := mem_keys.mp hw
    exact Prod.ext (h x y t) t

theorem keys_pair {Ω Λ α β : Type} [Fintype Ω] [Fintype Λ] (f : Ω → α) (g : Λ → β) :
    (keys fun z : Ω × Λ => (f z.1, g z.2)).card ≤ (keys f).card * (keys g).card := by
  rw [← card_product]
  refine card_le_card fun z hz => ?_
  obtain ⟨x, rfl⟩ := mem_keys.mp hz
  exact mem_product.mpr ⟨key_mem f x.1, key_mem g x.2⟩

theorem prod_alphabet (M N : Model S) (i : V) :
    (M.prod N).alphabet i ≤ M.alphabet i * N.alphabet i := by
  refine (keys_factor (g := fun z : M.Ω × N.Ω => (M.key {i} z.1, N.key {i} z.2)) ?_).trans
    (keys_pair _ _)
  intro x y e
  obtain ⟨a, b⟩ := Prod.mk.inj e
  exact (Model.key_eq _).mpr fun v hv => Prod.ext (M.key_eq.mp a v hv) (N.key_eq.mp b v hv)

/-- Bounds on the alphabets add exactly the condition `h i ≤ b i` to (8). -/
theorem joint_losses_within (b : V → ℝ) (v : Finset V → ℝ) (r : ℝ) :
    OccursWithin S b v r ↔
      ∃ h ∈ cone S, (∀ i, h {i} ≤ b i) ∧ ∃ d, Incr S d ∧ v = h + d ∧ d univ = r := by
  constructor
  · rintro ⟨P, E, small, ne, rate, unif⟩
    obtain ⟨g, hg, d, φ, mono, conv⟩ := events_split ne rate unif
    refine ⟨g, hg, fun i => le_of_forall_pos_le_add fun ε he => ?_, d⟩
    refine le_of_tendsto (conv {i}) ?_
    filter_upwards [mono.tendsto_atTop.eventually (small i ε he)] with k hk
    refine le_trans ?_ hk
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact entropy_le_keys (event_law (P (φ k)).law _ ((P (φ k)).mass_pos (ne (φ k)))) _
  · rintro ⟨h, hh, hb, d, hd, rfl, rfl⟩
    obtain ⟨T, reg, lim⟩ := regular_sequence hh
    choose N x near few using fun n : ℕ =>
      weighted_spike (hd.smul (Nat.cast_nonneg (α := ℝ) n))
    obtain ⟨E, ne, rate, unif, _⟩ := product_event reg lim (x := x) near
    refine ⟨_, E, fun i ε he => ?_, ne, rate, unif⟩
    have l : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (T n).H {i} + slack S / n) atTop
        (𝓝 (h {i} + 0)) := (tendsto_pi_nhds.mp lim {i}).add (const_div_limit _)
    rw [add_zero] at l
    filter_upwards [l.eventually (gt_mem_nhds (lt_add_of_pos_right (h {i}) he))] with n hn
    refine (le_trans ?_ hn.le).trans (add_le_add_left (hb i) ε)
    have t0 : (0 : ℝ) < (T n).alphabet i := by exact_mod_cast (T n).alphabet_pos i
    have n0 : (0 : ℝ) < (N n).alphabet i := by exact_mod_cast (N n).alphabet_pos i
    have p0 : (0 : ℝ) < ((T n).prod (N n)).alphabet i := by
      exact_mod_cast ((T n).prod (N n)).alphabet_pos i
    have a : log (((T n).prod (N n)).alphabet i) ≤ log ((T n).alphabet i) + log ((N n).alphabet i) := by
      rw [← Real.log_mul t0.ne' n0.ne']
      exact Real.log_le_log p0 (by exact_mod_cast prod_alphabet (T n) (N n) i)
    have t : log ((T n).alphabet i) = (T n).H {i} := by
      have e := flat_keys (T n).law (f := (T n).key {i}) (c := (T n).H {i}) fun y => by
        rw [← (reg n).s_eq y]
        exact (by rw [Model.s, loss, neg_neg, Real.exp_log (mass_pos (T n).pos _ _)])
      rw [Model.alphabet, e, Real.log_exp]
    have m : log ((N n).alphabet i) ≤ slack S := by
      refine Real.log_le_log n0 ?_
      exact_mod_cast (keys_le _).trans (few n)
    rw [← div_eq_inv_mul, ← add_div]
    exact div_le_div_of_nonneg_right (a.trans (by rw [t]; exact add_le_add le_rfl m))
      (Nat.cast_nonneg n)

/-- An event of one row has the rate of its full loss, so in uniform tables of
this scale it costs `v V`. -/
theorem single_row_rate {v : Finset V → ℝ} {r : ℝ} {P : ℕ → Model S} (x : ∀ n, (P n).Ω)
    (rate : Tendsto (fun n : ℕ => -log ((P n).mass {x n}) / n) atTop (𝓝 r))
    (unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ‖(n : ℝ)⁻¹ • (P n).s (x n) - v‖ ≤ ε) : r = v univ := by
  refine tendsto_nhds_unique rate (Metric.tendsto_nhds.mpr fun ε he => ?_)
  filter_upwards [unif (ε / 2) (half_pos he)] with n hn
  have b := (norm_le_pi_norm _ univ).trans hn
  rw [Pi.sub_apply, Pi.smul_apply, (P n).s_univ, smul_eq_mul, ← div_eq_inv_mul] at b
  rw [Real.dist_eq, Model.mass, sum_singleton]
  exact lt_of_le_of_lt b (half_lt_self he)

/-! ### One column -/

/-- The profile with value one on the only column. -/
def unitOne (A : Finset (Fin 1)) : ℝ := if A = ∅ then 0 else 1

theorem unitOne_incr : Incr (∅ : Schema (Fin 1)) unitOne := by
  refine ⟨if_pos rfl, fun A B s => ?_, fun A => by rw [cl_empty_schema]⟩
  unfold unitOne
  by_cases hB : B = ∅
  · rw [if_pos hB, if_pos (subset_empty.mp (hB ▸ s))]
  · rw [if_neg hB]
    split <;> norm_num

/-- With arbitrary laws a column of a subexponential alphabet can lose at
rate one on an event of rate one. -/
theorem one_column_laws : OccursWithin (∅ : Schema (Fin 1)) (fun _ => 0) unitOne 1 :=
  (joint_losses_within _ _ _).mpr ⟨0, cone_zero _, fun _ => le_rfl, unitOne, unitOne_incr,
    (zero_add _).symm, if_neg univ_nonempty.ne_empty⟩

/-- Uniform tables need `exp (n + o(n))` symbols for the same losses. -/
theorem one_column_tables {P : ℕ → Model (∅ : Schema (Fin 1))} {E : ∀ n, Finset (P n).Ω}
    (tab : ∀ n, (P n).Table) (ne : ∀ n, (E n).Nonempty)
    (unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n, ‖(n : ℝ)⁻¹ • (P n).s x - unitOne‖ ≤ ε) :
    Tendsto (fun n : ℕ => log ((P n).alphabet 0) / n) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [unif (ε / 2) (half_pos he)] with n hn
  obtain ⟨z, hz⟩ := ne n
  have b := (norm_le_pi_norm _ univ).trans (hn z hz)
  have u : unitOne univ = 1 := if_neg univ_nonempty.ne_empty
  have k : (P n).alphabet 0 = Fintype.card (P n).Ω :=
    keys_inj (show Function.Injective ((P n).key {0}) from
      (univ_unique (α := Fin 1)) ▸ (P n).key_univ)
  rw [Pi.sub_apply, Pi.smul_apply, (tab n).s_univ, smul_eq_mul, ← div_eq_inv_mul, u, ← k] at b
  rw [Real.dist_eq]
  exact lt_of_le_of_lt b (half_lt_self he)

/-- So no alphabet bound below one is compatible with uniform tables here. -/
theorem one_column_bound {P : ℕ → Model (∅ : Schema (Fin 1))} {E : ∀ n, Finset (P n).Ω}
    (tab : ∀ n, (P n).Table) (ne : ∀ n, (E n).Nonempty)
    (unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n, ‖(n : ℝ)⁻¹ • (P n).s x - unitOne‖ ≤ ε)
    {b : Fin 1 → ℝ} (h : Alphabets P b) : 1 ≤ b 0 :=
  le_of_forall_pos_le_add fun ε he =>
    le_of_tendsto (one_column_tables tab ne unif) (h 0 ε he)

end Deviation
