import Moment
import Mathlib.Topology.Algebra.Group.Pointwise

/-! Theorem 3: which normalized losses occur together on an event of a given
exponential probability. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Deviation

variable {V : Type} [Fintype V] {S : Schema V}

/-- Probability of a finite event. -/
def Model.mass (M : Model S) (E : Finset M.Ω) : ℝ := ∑ x ∈ E, M.p x

theorem Model.mass_pos (M : Model S) {E : Finset M.Ω} (h : E.Nonempty) : 0 < M.mass E :=
  sum_pos (fun x _ => M.pos x) h

/-- Equation (3): a change of law splits the mean losses into the entropy
profile of the new law and an increasing profile. -/
theorem change_split (M : Model S) {q : M.Ω → ℝ} (hq : Law q) :
    ∃ d, Incr S d ∧ d univ = divergence q M.p id ∧
      ∀ A, expect q (fun x => M.s x A) = (M.reweight q hq).H A + d A := by
  refine ⟨fun A => divergence q M.p (M.key A), ⟨?_, fun A B s => ?_, fun A => ?_⟩, ?_, fun A => ?_⟩
  · exact flat_divergence M.law hq M.key_empty
  · exact data_processing M.pos hq.nonneg (M.key_refines s)
  · unfold divergence expect
    refine sum_congr rfl fun x _ => ?_
    change q x * (loss _ _ _ - loss _ _ _) = q x * (loss _ _ _ - loss _ _ _)
    rw [loss_congr (M.key_cl A) M.p, loss_congr (M.key_cl A) q]
  · exact divergence_full M.key_univ _ _
  · rw [M.reweight_H]
    exact cross_entropy M.p q (M.key A)

/-- The same for conditioning on an event. -/
theorem event_split (M : Model S) {E : Finset M.Ω} (h : E.Nonempty) :
    ∃ N : Model S, (∀ A, N.H A = entropy (restrictLaw M.p E) (M.key A)) ∧
      ∃ d, Incr S d ∧ d univ = -log (M.mass E) ∧
        ∀ A, expect (restrictLaw M.p E) (fun x => M.s x A) = N.H A + d A := by
  have hq := event_law M.law E (M.mass_pos h)
  obtain ⟨d, hd, t, e⟩ := change_split M hq
  exact ⟨_, M.reweight_H _ hq, d, hd, t.trans (event_cost M.law M.pos E (M.mass_pos h)), e⟩

theorem restrict_mean_near (M : Model S) {E : Finset M.Ω} (h : E.Nonempty) {f : M.Ω → ℝ}
    {c e : ℝ} (b : ∀ x ∈ E, |f x - c| ≤ e) : |expect (restrictLaw M.p E) f - c| ≤ e := by
  have hq := event_law M.law E (M.mass_pos h)
  have zero : ∀ x, x ∉ E → restrictLaw M.p E x = 0 := fun x hx => if_neg hx
  have on : ∀ x, 0 < restrictLaw M.p E x → x ∈ E := fun x hx => by
    by_contra n
    exact hx.ne' (zero x n)
  rw [abs_le]
  constructor
  · have := mean_mono hq.nonneg (f := fun _ => c - e) (g := f) fun x hx => by
      linarith [(abs_le.mp (b x (on x hx))).1]
    rw [mean_const hq] at this
    linarith
  · have := mean_mono hq.nonneg (f := f) (g := fun _ => c + e) fun x hx => by
      linarith [(abs_le.mp (b x (on x hx))).2]
    rw [mean_const hq] at this
    linarith

/-- The pair `(v, r)` occurs: events of probability `exp (-n r + o(n))` on
which the losses, divided by `n`, tend to `v` uniformly. -/
def Occurs (S : Schema V) (v : Finset V → ℝ) (r : ℝ) : Prop :=
  ∃ (P : ℕ → Model S) (E : ∀ n, Finset (P n).Ω), (∀ n, (E n).Nonempty) ∧
    Tendsto (fun n : ℕ => -log ((P n).mass (E n)) / n) atTop (𝓝 r) ∧
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n, ‖(n : ℝ)⁻¹ • (P n).s x - v‖ ≤ ε

/-- The splitting of the limit. Its first part is a limit of normalized
entropies of the conditioned laws along a subsequence. -/
theorem events_split {v : Finset V → ℝ} {r : ℝ} {P : ℕ → Model S} {E : ∀ n, Finset (P n).Ω}
    (ne : ∀ n, (E n).Nonempty)
    (rate : Tendsto (fun n : ℕ => -log ((P n).mass (E n)) / n) atTop (𝓝 r))
    (unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n, ‖(n : ℝ)⁻¹ • (P n).s x - v‖ ≤ ε) :
    ∃ g ∈ cone S, (∃ d, Incr S d ∧ v = g + d ∧ d univ = r) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ A, Tendsto (fun k => ((φ k : ℕ) : ℝ)⁻¹ *
        entropy (restrictLaw (P (φ k)).p (E (φ k))) ((P (φ k)).key A)) atTop (𝓝 (g A)) := by
  choose N hN d hd top split using fun n => event_split (P n) (ne n)
  let g : ℕ → Finset V → ℝ := fun n => (n : ℝ)⁻¹ • (N n).H
  let e : ℕ → Finset V → ℝ := fun n => (n : ℝ)⁻¹ • d n
  have lim : Tendsto (fun n => g n + e n) atTop (𝓝 v) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [unif (ε / 2) (half_pos he)] with n hn
    refine lt_of_le_of_lt ?_ (half_lt_self he)
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (half_pos he).le).mpr fun A => ?_
    have b := restrict_mean_near (P n) (ne n) (f := fun x => (n : ℝ)⁻¹ * (P n).s x A)
      (c := v A) (e := ε / 2) fun x hx => by
        have := (pi_norm_le_iff_of_nonneg (half_pos he).le).mp (hn x hx) A
        simpa using this
    rw [scale_mean, split] at b
    simpa [g, e, mul_add] using b
  have gmem (n : ℕ) : g n ∈ cone S := cone_smul (H_mem _) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have einc (n : ℕ) : Incr S (e n) := (hd n).smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  have box : ∃ᶠ n in atTop, g n ∈ Set.Icc 0 (v + 1) := by
    refine Eventually.frequently ?_
    filter_upwards [Metric.tendsto_nhds.mp lim 1 one_pos] with n hn
    refine ⟨fun A => (cone_incr (gmem n)).nonneg A, fun A => ?_⟩
    have := (dist_le_pi_dist (g n + e n) v A).trans hn.le
    rw [Real.dist_eq, abs_le] at this
    have pos := (einc n).nonneg A
    simp only [Pi.add_apply, Pi.one_apply] at this ⊢
    linarith [this.2]
  obtain ⟨w, _, φ, mono, conv⟩ := isCompact_Icc.tendsto_subseq' box
  have conv2 : Tendsto (e ∘ φ) atTop (𝓝 (v - w)) := by
    refine ((lim.comp mono.tendsto_atTop).sub conv).congr fun n => ?_
    simp
  refine ⟨w, (cone_closed S).mem_of_tendsto conv (Eventually.of_forall fun n => gmem _),
    ⟨v - w, (isClosed_incr S).mem_of_tendsto conv2 (Eventually.of_forall fun n => einc _),
      by simp, ?_⟩, φ, mono, fun A => (tendsto_pi_nhds.mp conv A).congr fun k =>
        congrArg (((φ k : ℕ) : ℝ)⁻¹ * ·) (hN (φ k) A)⟩
  refine tendsto_nhds_unique (tendsto_pi_nhds.mp conv2 univ)
    ((rate.comp mono.tendsto_atTop).congr fun n => ?_)
  simp [e, top, div_eq_inv_mul]

theorem occurs_split {v : Finset V → ℝ} {r : ℝ} (h : Occurs S v r) :
    ∃ g ∈ cone S, ∃ d, Incr S d ∧ v = g + d ∧ d univ = r := by
  obtain ⟨P, E, ne, rate, unif⟩ := h
  obtain ⟨g, hg, d, _⟩ := events_split ne rate unif
  exact ⟨g, hg, d⟩

theorem near_limit {u : ℕ → ℝ} {c e : ℝ} (h : ∀ n : ℕ, |u n - n * c| ≤ e) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * u n) atTop (𝓝 c) := by
  have z := const_div_limit e
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ?_ z)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : (n : ℝ)⁻¹ * u n - c = (u n - n * c) / n := by field_simp
  rw [Real.dist_eq, e1, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right (h n) hn'.le

/-- All pairs with a fixed second entry. -/
def slice {A B : Type} [Fintype A] (b : B) : Finset (A × B) :=
  univ.map ⟨fun a => (a, b), fun _ _ e => congrArg Prod.fst e⟩

theorem mem_slice {A B : Type} [Fintype A] {b : B} {z : A × B} (h : z ∈ slice b) :
    ∃ a, z = (a, b) := by
  obtain ⟨a, _, rfl⟩ := mem_map.mp h
  exact ⟨a, rfl⟩

theorem slice_sum {A B : Type} [Fintype A] (b : B) (f : A × B → ℝ) :
    ∑ z ∈ slice b, f z = ∑ a, f (a, b) := sum_map _ _ _

theorem slice_card {A B : Type} [Fintype A] (b : B) :
    (slice b : Finset (A × B)).card = Fintype.card A := (card_map _).trans card_univ

/-- In the product of regular tables and laws with one distinguished row,
the rows over the distinguished one form an event with the summed losses. -/
theorem product_event {h d : Finset V → ℝ} {T N : ℕ → Model S} (reg : ∀ n, (T n).Regular)
    (lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (T n).H) atTop (𝓝 h)) {x : ∀ n, (N n).Ω} {e : ℝ}
    (near : ∀ (n : ℕ) A, |(N n).s (x n) A - n * d A| ≤ e) :
    ∃ E : ∀ n, Finset ((T n).prod (N n)).Ω, (∀ n, (E n).Nonempty) ∧
      Tendsto (fun n : ℕ => -log (((T n).prod (N n)).mass (E n)) / n) atTop (𝓝 (d univ)) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z ∈ E n,
        ‖(n : ℝ)⁻¹ • ((T n).prod (N n)).s z - (h + d)‖ ≤ ε) ∧
      Tendsto (fun n : ℕ => log ((E n).card) / n) atTop (𝓝 (h univ)) := by
  let P : ℕ → Model S := fun n => (T n).prod (N n)
  let E : ∀ n, Finset (P n).Ω := fun n => (slice (x n) : Finset ((T n).Ω × (N n).Ω))
  have part (A : Finset V) :
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (N n).s (x n) A) atTop (𝓝 (d A)) :=
    near_limit fun n => near n A
  have loss (n : ℕ) (z : (P n).Ω) (hz : z ∈ E n) :
      (P n).s z = (T n).H + (N n).s (x n) := by
    obtain ⟨y, rfl⟩ := mem_slice hz
    funext A
    exact (Model.prod_s (T n) (N n) (y, x n) A).trans (by rw [(reg n).s_eq]; rfl)
  have ne (n : ℕ) : (E n).Nonempty := univ_nonempty.map
  have all : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ((T n).H + (N n).s (x n))) atTop (𝓝 (h + d)) := by
    refine (lim.add (tendsto_pi_nhds.mpr part)).congr fun n => ?_
    funext A
    simp [mul_add]
  refine ⟨E, ne, ?_, ?_, ?_⟩
  · refine (part univ).congr fun n => ?_
    have m : (P n).mass (E n) = (N n).p (x n) := by
      refine (slice_sum (x n) (P n).p).trans ?_
      change ∑ y, (T n).p y * (N n).p (x n) = _
      rw [← sum_mul, (T n).law.total, one_mul]
    change _ = -log ((P n).mass (E n)) / n
    rw [m, (N n).s_univ, div_eq_inv_mul]
  · intro ε he
    filter_upwards [Metric.tendsto_nhds.mp all ε he] with n hn z hz
    change ‖(n : ℝ)⁻¹ • (P n).s z - (h + d)‖ ≤ ε
    rw [loss n z hz, ← dist_eq_norm]
    exact hn.le
  · refine (tendsto_pi_nhds.mp lim univ).congr fun n => ?_
    have c : (E n).card = Fintype.card (T n).Ω := slice_card (x n)
    obtain ⟨y⟩ : Nonempty (T n).Ω := inferInstance
    rw [c, ← (reg n).1.s_univ y, (reg n).s_eq, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- **Theorem 3**, realization. Every decomposition is attained by uniform
tables of `exp (n v_V + o(n))` rows, of which `exp (n h_V + o(n))` are in
the event. -/
theorem realize {h d : Finset V → ℝ} (hh : h ∈ cone S) (hd : Incr S d) :
    ∃ (P : ℕ → Model S) (E : ∀ n, Finset (P n).Ω), (∀ n, (P n).Table) ∧
      (∀ n, (E n).Nonempty) ∧
      Tendsto (fun n : ℕ => -log ((P n).mass (E n)) / n) atTop (𝓝 (d univ)) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n, ‖(n : ℝ)⁻¹ • (P n).s x - (h + d)‖ ≤ ε) ∧
      Tendsto (fun n : ℕ => log (Fintype.card (P n).Ω) / n) atTop (𝓝 ((h + d) univ)) ∧
      Tendsto (fun n : ℕ => log ((E n).card) / n) atTop (𝓝 (h univ)) := by
  obtain ⟨T, reg, lim⟩ := regular_sequence hh
  choose N x tab near using fun n : ℕ => spike (hd.smul (Nat.cast_nonneg (α := ℝ) n))
  obtain ⟨E, ne, rate, unif, size⟩ := product_event reg lim (x := x) near
  have ptab (n : ℕ) : ((T n).prod (N n)).Table := (reg n).1.prod (tab n)
  refine ⟨_, E, ptab, ne, rate, unif, ?_, size⟩
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [unif (ε / 2) (half_pos he)] with n hn
  obtain ⟨z, hz⟩ := ne n
  have b := (norm_le_pi_norm _ univ).trans (hn z hz)
  rw [Pi.sub_apply, Pi.smul_apply, (ptab n).s_univ, smul_eq_mul, ← div_eq_inv_mul] at b
  rw [Real.dist_eq]
  exact lt_of_le_of_lt b (half_lt_self he)

/-- **Theorem 3**: the pairs that occur are exactly the sums (8). -/
theorem joint_losses (v : Finset V → ℝ) (r : ℝ) :
    Occurs S v r ↔ ∃ h ∈ cone S, ∃ d, Incr S d ∧ v = h + d ∧ d univ = r := by
  refine ⟨occurs_split, ?_⟩
  rintro ⟨h, hh, d, hd, rfl, rfl⟩
  obtain ⟨P, E, _, ne, a, b, _⟩ := realize hh hd
  exact ⟨P, E, ne, a, b⟩

/-- The same pairs occur along uniform tables. -/
theorem joint_losses_tables (v : Finset V → ℝ) (r : ℝ) : Occurs S v r ↔
    ∃ (P : ℕ → Model S) (E : ∀ n, Finset (P n).Ω), (∀ n, (P n).Table) ∧ (∀ n, (E n).Nonempty) ∧
      Tendsto (fun n : ℕ => -log ((P n).mass (E n)) / n) atTop (𝓝 r) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n, ‖(n : ℝ)⁻¹ • (P n).s x - v‖ ≤ ε := by
  constructor
  · intro h
    obtain ⟨g, hg, d, hd, rfl, rfl⟩ := occurs_split h
    obtain ⟨P, E, t, ne, a, b, _⟩ := realize hg hd
    exact ⟨P, E, t, ne, a, b⟩
  · rintro ⟨P, E, _, ne, a, b⟩
    exact ⟨P, E, ne, a, b⟩

end Deviation
