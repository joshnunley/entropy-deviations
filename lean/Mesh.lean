import Curves

/-! Uniform convergence of finitely many order functions on the closed unit
interval is decided by the finite restrictions to rational parameters. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ENNReal
open Finset Real Filter Topology
namespace Deviation

/-- One choice per scale meets every accuracy, if each accuracy can be met
at all large scales. -/
theorem diagonal_choice {W : Type*} [Nonempty W] (P : W → ℕ → ℝ → Prop)
    (mono : ∀ u n δ ε, δ ≤ ε → P u n δ → P u n ε)
    (H : ∀ ε > 0, ∀ᶠ n in atTop, ∃ u, P u n ε) :
    ∃ u : ℕ → W, ∀ ε > 0, ∀ᶠ n in atTop, P (u n) n ε := by
  let D : W → ℕ → Set ℝ := fun u n => {δ | 0 ≤ δ ∧ (P u n δ ∨ δ = 1)}
  have ne (u : W) (n : ℕ) : (D u n).Nonempty := ⟨1, zero_le_one, Or.inr rfl⟩
  have bd (u : W) (n : ℕ) : BddBelow (D u n) := ⟨0, fun _ h => h.1⟩
  have nn (u : W) (n : ℕ) : 0 ≤ sInf (D u n) := le_csInf (ne u n) fun _ h => h.1
  obtain ⟨u, _, lim⟩ := diagonal (U := (Set.univ : Set W)) Set.univ_nonempty
    (fun u n => sInf (D u n)) 0 fun ε he => by
      filter_upwards [H (ε / 2) (half_pos he)] with n hn
      obtain ⟨u, hu⟩ := hn
      refine ⟨u, Set.mem_univ u, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (nn u n)]
      exact (csInf_le (bd u n) ⟨(half_pos he).le, Or.inl hu⟩).trans_lt (half_lt_self he)
  refine ⟨u, fun ε he => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp lim (min ε 1) (lt_min he one_pos)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nn _ n)] at hn
  obtain ⟨δ, ⟨_, h⟩, lt⟩ := exists_lt_of_csInf_lt (ne _ n) hn
  rcases h with h | h
  · exact mono _ _ _ _ (lt.le.trans (min_le_left _ _)) h
  · exact absurd h (lt.trans_le (min_le_right _ _)).ne

variable {V : Type} [Fintype V] {S : Schema V} {I J : Type} [Fintype I] [Fintype J]

/-- Tables with a size rate, an event rate, uniform local limits and
uniform convergence of the scaled functions `G / n` on `[0, 1]`. -/
def CurveRealizes (S : Schema V) (l : I → Local V) (P : J → Finset V × Finset V) (ρ e : ℝ)
    (z : I → ℝ) (φ : J → ℝ → ℝ) : Prop :=
  ∃ (R : ℕ → Model S) (E : ∀ n, Finset (R n).Ω), (∀ n, (R n).Table) ∧ (∀ n, (E n).Nonempty) ∧
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log (Fintype.card (R n).Ω)) atTop (𝓝 ρ) ∧
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log ((E n).card)) atTop (𝓝 e) ∧
    (∀ i, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n,
      |(n : ℝ)⁻¹ * (R n).degLog (l i).key (l i).val x - z i| ≤ ε) ∧
    ∀ j, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |(n : ℝ)⁻¹ * (R n).curve (P j).1 (P j).2 τ - φ j τ| ≤ ε

/-- The table size and the queries at finitely many rational parameters. -/
def meshQuery (P : J → Finset V × Finset V) (F : Finset ℚ) : Option (J × {t // t ∈ F}) → Global V
  | none => ⟨∅, univ, ⊤, ENNReal.top_ne_zero⟩
  | some q => tauQuery (P q.1).1 (P q.1).2 ((q.2.1 : ℚ) : ℝ)

/-- Their prescribed rates: the target divided by the parameter. -/
def meshTarget (ρ : ℝ) (φ : J → ℝ → ℝ) (F : Finset ℚ) : Option (J × {t // t ∈ F}) → ℝ
  | none => ρ
  | some q => φ q.1 ((q.2.1 : ℚ) : ℝ) / tauScale ((q.2.1 : ℚ) : ℝ)

/-- The finite restriction passes the test of Theorem 6. -/
def Passes (S : Schema V) (l : I → Local V) (P : J → Finset V × Finset V) (ρ e : ℝ) (z : I → ℝ)
    (φ : J → ℝ → ℝ) (F : Finset ℚ) : Prop :=
  ∃ h ∈ coupled S (queryContact S l : I ⊕ Option (J × {t // t ∈ F}) → Finset V),
    e = h (strip none univ) ∧
      (∀ i, z i = localRate (queryContact S l) h (l i).key (l i).val) ∧
      ∀ q, meshTarget ρ φ F q = globalRate h (meshQuery P F q).key (meshQuery P F q).val
        (meshQuery P F q).order

/-- A table with a nonempty event. -/
structure Marked (S : Schema V) where
  M : Model S
  table : M.Table
  E : Finset M.Ω
  ne : E.Nonempty

instance : Nonempty (Marked S) :=
  ⟨⟨Model.single S, (Model.single_regular S).1, univ, univ_nonempty⟩⟩

/-- **Corollary 8.** -/
theorem uniform_curves (l : I → Local V) (P : J → Finset V × Finset V) (ρ e : ℝ) (z : I → ℝ)
    {φ : J → ℝ → ℝ} (hφ : ∀ j, ContinuousOn (φ j) (Set.Icc 0 1)) :
    CurveRealizes S l P ρ e z φ ↔
      ∀ F : Finset ℚ, (∀ t ∈ F, 0 ≤ t ∧ t ≤ 1) → Passes S l P ρ e z φ F := by
  constructor
  · rintro ⟨R, E, tab, ne, size, he, loc, cur⟩ F hF
    refine (degree_profiles_exact l (meshQuery P F) e z (meshTarget ρ φ F)).mp
      ⟨R, E, tab, ne, ⟨ρ + 1, ?_⟩, he, loc, ?_, fun k => k.elim⟩
    · filter_upwards [Metric.tendsto_nhds.mp size 1 one_pos, eventually_gt_atTop 0] with n hn pos
      have pos' : (0 : ℝ) < n := by exact_mod_cast pos
      rw [Real.dist_eq, abs_lt] at hn
      have : (n : ℝ)⁻¹ * log (Fintype.card (R n).Ω) ≤ ρ + 1 := by linarith [hn.2]
      rw [inv_mul_le_iff₀ pos'] at this
      linarith
    · rintro (_ | ⟨j, t, ht⟩)
      · refine size.congr fun n => ?_
        change _ = (n : ℝ)⁻¹ * log ((R n).stat ∅ univ ⊤)
        rw [(R n).stat_size ENNReal.top_ne_zero]
      · have t0 : (0 : ℝ) ≤ ((t : ℚ) : ℝ) := by exact_mod_cast (hF t ht).1
        have t1 : ((t : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (hF t ht).2
        have lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (R n).curve (P j).1 (P j).2 (t : ℝ)) atTop
            (𝓝 (φ j (t : ℝ))) := by
          refine Metric.tendsto_nhds.mpr fun ε hε => ?_
          filter_upwards [cur j (ε / 2) (half_pos hε)] with n hn
          exact (hn _ ⟨t0, t1⟩).trans_lt (half_lt_self hε)
        refine (lim.div_const (tauScale (t : ℝ))).congr fun n => ?_
        rw [curve_query _ _ _ t0]
        have := (tauScale_pos (t : ℝ)).ne'
        change _ = (n : ℝ)⁻¹ * log ((R n).stat (tauQuery (P j).1 (P j).2 (t : ℝ)).key
          (tauQuery (P j).1 (P j).2 (t : ℝ)).val (tauQuery (P j).1 (P j).2 (t : ℝ)).order)
        field_simp
  · intro H
    let Q : Marked S → ℕ → ℝ → Prop := fun u n δ =>
      |(n : ℝ)⁻¹ * log (Fintype.card u.M.Ω) - ρ| ≤ δ ∧
      |(n : ℝ)⁻¹ * log (u.E.card) - e| ≤ δ ∧
      (∀ i, ∀ x ∈ u.E, |(n : ℝ)⁻¹ * u.M.degLog (l i).key (l i).val x - z i| ≤ δ) ∧
      ∀ j, ∀ τ ∈ Set.Icc (0 : ℝ) 1, |(n : ℝ)⁻¹ * u.M.curve (P j).1 (P j).2 τ - φ j τ| ≤ δ
    obtain ⟨u, hu⟩ := diagonal_choice Q
      (fun u n δ ε h ⟨a, b, c, d⟩ => ⟨a.trans h, b.trans h, fun i x hx => (c i x hx).trans h,
        fun j τ hτ => (d j τ hτ).trans h⟩) fun ε hε => by
      have h3 : 0 < ε / 3 := by positivity
      -- a mesh for the targets and for the Lipschitz constant
      have fine : ∀ j, ∀ᶠ N : ℕ in atTop, ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          |σ - τ| ≤ 1 / N → |φ j σ - φ j τ| ≤ ε / 3 := by
        intro j
        obtain ⟨δ, hδ, uc⟩ := Metric.uniformContinuousOn_iff.mp
          (isCompact_Icc.uniformContinuousOn_of_continuous (hφ j)) (ε / 3) h3
        filter_upwards [Metric.tendsto_nhds.mp (const_div_limit 1) δ hδ] with N hN σ hσ τ hτ d
        rw [Real.dist_eq, sub_zero] at hN
        exact (uc σ hσ τ hτ (d.trans_lt ((le_abs_self _).trans_lt hN))).le
      obtain ⟨N, hN, lip, pos⟩ := ((eventually_all.mpr fine).and
        ((Metric.tendsto_nhds.mp (const_div_limit (|ρ| + 1)) (ε / 3) h3).and
          (eventually_gt_atTop 0))).exists
      have pos' : (0 : ℝ) < N := by exact_mod_cast pos
      rw [Real.dist_eq, sub_zero] at lip
      let F : Finset ℚ := (range (N + 1)).image fun i : ℕ => (i : ℚ) / N
      have hF : ∀ t ∈ F, 0 ≤ t ∧ t ≤ 1 := by
        intro t ht
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
        have : (i : ℚ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
        exact ⟨by positivity, div_le_one_of_le₀ this (Nat.cast_nonneg N)⟩
      obtain ⟨R, E, tab, ne, _, he, loc, glo, _⟩ :=
        (degree_profiles_exact l (meshQuery P F) e z (meshTarget ρ φ F)).mpr (H F hF)
      have size : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log (Fintype.card (R n).Ω)) atTop (𝓝 ρ) := by
        refine (glo none).congr fun n => ?_
        change (n : ℝ)⁻¹ * log ((R n).stat ∅ univ ⊤) = _
        rw [(R n).stat_size ENNReal.top_ne_zero]
      have mesh : ∀ᶠ n : ℕ in atTop, ∀ q : J × {t // t ∈ F},
          |(n : ℝ)⁻¹ * log ((R n).stat (meshQuery P F (some q)).key (meshQuery P F (some q)).val
            (meshQuery P F (some q)).order) - meshTarget ρ φ F (some q)| ≤ ε / 3 :=
        eventually_all.mpr fun q => (Metric.tendsto_nhds.mp (glo (some q)) (ε / 3) h3).mono
          fun n hn => le_of_lt hn
      filter_upwards [Metric.tendsto_nhds.mp size ε hε, Metric.tendsto_nhds.mp size 1 one_pos,
        Metric.tendsto_nhds.mp he ε hε, eventually_all.mpr fun i => loc i ε hε, mesh]
        with n a1 a2 a3 a4 a5
      refine ⟨⟨R n, tab n, E n, ne n⟩, le_of_lt a1, le_of_lt a3, a4, fun j τ hτ => ?_⟩
      -- the mesh point below τ
      let i := ⌊τ * N⌋₊
      have i1 : (i : ℝ) ≤ τ * N := Nat.floor_le (mul_nonneg hτ.1 pos'.le)
      have i2 : τ * N < i + 1 := Nat.lt_floor_add_one _
      have iN : i ≤ N := by
        have : (i : ℝ) ≤ N := i1.trans (mul_le_of_le_one_left pos'.le hτ.2)
        exact_mod_cast this
      let t : ℚ := (i : ℚ) / N
      have ht : t ∈ F := mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le iN), rfl⟩
      have cast : ((t : ℚ) : ℝ) = i / N := by simp [t]
      have t0 : (0 : ℝ) ≤ ((t : ℚ) : ℝ) := by exact_mod_cast (hF t ht).1
      have t1 : ((t : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (hF t ht).2
      have near : |((t : ℚ) : ℝ) - τ| ≤ 1 / N := by
        rw [cast, abs_le]
        constructor
        · rw [neg_le_sub_iff_le_add, ← add_div, le_div_iff₀ pos']
          linarith
        · have : (i : ℝ) / N ≤ τ := (div_le_iff₀ pos').mpr i1
          have : (0 : ℝ) ≤ 1 / N := by positivity
          linarith
      have b1 := hN j _ ⟨t0, t1⟩ τ hτ near
      have b2 : |(n : ℝ)⁻¹ * (R n).curve (P j).1 (P j).2 (t : ℝ) -
          (n : ℝ)⁻¹ * (R n).curve (P j).1 (P j).2 τ| ≤ ε / 3 := by
        have i0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
        rw [← mul_sub, abs_mul, abs_of_nonneg i0]
        rw [Real.dist_eq, abs_lt] at a2
        have c := (R n).curve_lipschitz (P j).1 (P j).2 ⟨t0, t1⟩ hτ
        calc _ ≤ (n : ℝ)⁻¹ * (log (Fintype.card (R n).Ω) * |((t : ℚ) : ℝ) - τ|) :=
              mul_le_mul_of_nonneg_left c i0
          _ = ((n : ℝ)⁻¹ * log (Fintype.card (R n).Ω)) * |((t : ℚ) : ℝ) - τ| := by ring
          _ ≤ (|ρ| + 1) * (1 / N) := by
              refine mul_le_mul ?_ near (abs_nonneg _) (by positivity)
              linarith [a2.2, le_abs_self ρ]
          _ = (|ρ| + 1) / N := by ring
          _ ≤ ε / 3 := (le_abs_self _).trans lip.le
      have b3 : |(n : ℝ)⁻¹ * (R n).curve (P j).1 (P j).2 (t : ℝ) - φ j (t : ℝ)| ≤ ε / 3 := by
        have sp := tauScale_pos (t : ℝ)
        have c := a5 (j, ⟨t, ht⟩)
        rw [curve_query _ _ _ t0]
        have d : (n : ℝ)⁻¹ * (tauScale (t : ℝ) * log ((R n).stat
            (tauQuery (P j).1 (P j).2 (t : ℝ)).key (tauQuery (P j).1 (P j).2 (t : ℝ)).val
            (tauQuery (P j).1 (P j).2 (t : ℝ)).order)) - φ j (t : ℝ) = tauScale (t : ℝ) *
            ((n : ℝ)⁻¹ * log ((R n).stat (tauQuery (P j).1 (P j).2 (t : ℝ)).key
              (tauQuery (P j).1 (P j).2 (t : ℝ)).val (tauQuery (P j).1 (P j).2 (t : ℝ)).order) -
              φ j (t : ℝ) / tauScale (t : ℝ)) := by
          field_simp
        rw [d, abs_mul, abs_of_pos sp]
        exact (mul_le_of_le_one_left (abs_nonneg _) (tauScale_le t1)).trans c
      rw [abs_le] at b1 b2 b3 ⊢
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
    refine ⟨fun n => (u n).M, fun n => (u n).E, fun n => (u n).table, fun n => (u n).ne, ?_, ?_,
      fun i ε hε => ?_, fun j ε hε => ?_⟩
    · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [hu (ε / 2) (half_pos hε)] with n hn
      exact hn.1.trans_lt (half_lt_self hε)
    · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [hu (ε / 2) (half_pos hε)] with n hn
      exact hn.2.1.trans_lt (half_lt_self hε)
    · filter_upwards [hu ε hε] with n hn
      exact hn.2.2.1 i
    · filter_upwards [hu ε hε] with n hn
      exact hn.2.2.2 j

end Deviation
