import Examples
import Powers

/-! Two least cost computations from Section 4. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Deviation

/-! ### Two least costs -/

theorem least_eq {V : Type} [Fintype V] {S : Schema V} {v : Finset V → ℝ} {r : ℝ}
    (h : IsLeast (rates S v) r) : least S v = r := by
  refine le_antisymm (sInf_le ⟨r, h.1, rfl⟩) (le_sInf ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (h.2 ht)

/-- Two columns with losses 1/5 each and joint loss one. -/
def fifths (A : Finset (Fin 2)) : ℝ := if A = ∅ then 0 else if A = univ then 1 else 1 / 5

theorem fifths_rate : IsLeast (rates ∅ fifths) (3 / 5) := by
  have n0 : ({0}ᶜ : Finset (Fin 2)) ≠ univ := by decide
  have n1 : ({1}ᶜ : Finset (Fin 2)) ≠ univ := by decide
  have f0 : fifths {0} = 1 / 5 := (if_neg (by decide)).trans (if_neg (by decide))
  have f1 : fifths {1} = 1 / 5 := (if_neg (by decide)).trans (if_neg (by decide))
  have f2 : fifths univ = 1 := (if_neg (by decide)).trans (if_pos rfl)
  constructor
  · refine ⟨(1 / 5 : ℝ) • (share {0}ᶜ + share {1}ᶜ), cone_smul (cone_add
      (share_mem (fun _ h => absurd h (Set.notMem_empty _)) n0)
      (share_mem (fun _ h => absurd h (Set.notMem_empty _)) n1)) (by norm_num),
      (3 / 5 : ℝ) • crown, crown_incr.smul (by norm_num), ?_, ?_⟩
    · funext A
      have c : A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = univ := by
        revert A
        decide
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases c with rfl | rfl | rfl | rfl
      · rw [share_in (by decide), share_in (by decide), crown_ne (by decide)]
        simp [fifths]
      · rw [share_out (by decide), share_in (by decide), crown_ne (by decide), f0]
        norm_num
      · rw [share_in (by decide), share_out (by decide), crown_ne (by decide), f1]
        norm_num
      · rw [share_out (by decide), share_out (by decide), crown_univ, f2]
        norm_num
    · rw [Pi.smul_apply, crown_univ, smul_eq_mul, mul_one]
  · rintro r ⟨h, hh, d, hd, e, rfl⟩
    have s : h univ + h ∅ ≤ h {0} + h {1} := by
      convert cone_submodular hh {0} {1} using 3 <;> ext v <;> fin_cases v <;> simp
    rw [(cone_incr hh).zero] at s
    have a := congrFun e {0}
    have b := congrFun e {1}
    have c := congrFun e univ
    rw [Pi.add_apply] at a b c
    rw [f0] at a
    rw [f1] at b
    rw [f2] at c
    have := hd.nonneg {0}
    have := hd.nonneg {1}
    linarith

theorem fifths_least : least ∅ fifths = ((3 / 5 : ℝ) : EReal) := least_eq fifths_rate

/-- The event can have `exp (2n/5 + o(n))` rows of a uniform table. -/
theorem fifths_rows : ∃ (P : ℕ → Model (∅ : Schema (Fin 2))) (E : ∀ n, Finset (P n).Ω),
    (∀ n, (P n).Table) ∧ (∀ n, (E n).Nonempty) ∧
      Tendsto (fun n : ℕ => -log ((P n).mass (E n)) / n) atTop (𝓝 (3 / 5)) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ E n, ‖(n : ℝ)⁻¹ • (P n).s x - fifths‖ ≤ ε) ∧
      Tendsto (fun n : ℕ => log ((E n).card) / n) atTop (𝓝 (2 / 5)) := by
  obtain ⟨h, hh, d, hd, e, t⟩ := fifths_rate.1
  obtain ⟨P, E, tab, ne, rate, unif, _, size⟩ := realize hh hd
  have f : fifths univ = 1 := (if_neg (by decide)).trans (if_pos rfl)
  have u : h univ = 2 / 5 := by
    have := congrFun e univ
    rw [f, Pi.add_apply, t] at this
    linarith
  rw [t] at rate
  rw [u] at size
  rw [← e] at unif
  exact ⟨P, E, tab, ne, rate, unif, size⟩

/-- An increasing submodular vector which is not an entropy profile. -/
def fourInt (A : Finset (Fin 4)) : ℤ :=
  if A = ∅ then 0 else if A.card = 1 then 2 else if A = {0, 1} then 4
  else if A.card = 2 then 3 else 4

def four (A : Finset (Fin 4)) : ℝ := fourInt A

theorem four_mono {A B : Finset (Fin 4)} (h : A ⊆ B) : four A ≤ four B := by
  have : ∀ A B : Finset (Fin 4), A ⊆ B → fourInt A ≤ fourInt B := by decide +kernel
  exact Int.cast_le.mpr (this A B h)

theorem four_submodular (A B : Finset (Fin 4)) :
    four (A ∪ B) + four (A ∩ B) ≤ four A + four B := by
  have k : ∀ A B : Finset (Fin 4),
      fourInt (A ∪ B) + fourInt (A ∩ B) ≤ fourInt A + fourInt B := by decide +kernel
  unfold four
  exact_mod_cast k A B

theorem four_incr : Incr ∅ four :=
  ⟨by simp [four, fourInt], fun _ _ h => four_mono h, fun A => by rw [cl_empty_schema]⟩

theorem four_form : form zy four = -1 := by
  have v : 3 * (fourInt {2, 3} + fourInt {0, 2} + fourInt {0, 3}) +
      (fourInt {1, 2} + fourInt {1, 3}) - (fourInt {0} + fourInt {0, 1} + fourInt {1, 2, 3}) -
      2 * (fourInt {2} + fourInt {3}) - 4 * fourInt {0, 2, 3} = -1 := by decide +kernel
  rw [form_zy]
  unfold four
  exact_mod_cast v

/-- Its least cost is at least 1/6. -/
theorem four_least : ((1 / 6 : ℝ) : EReal) ≤ least ∅ four := by
  rw [least_dual]
  have c : cost ∅ ((1 / 6 : ℝ) • zy) ≤ 1 := by
    rw [cost_smul _ (by norm_num), cost_zy]
    norm_num
  refine le_trans ?_ (le_iSup _ ⟨(1 / 6 : ℝ) • zy, (zhang_yeung ∅).smul (by norm_num), c⟩)
  refine EReal.coe_le_coe_iff.mpr (le_of_eq ?_)
  rw [form_smul_left, four_form]
  norm_num

/-- It occurs, with the zero entropy part. -/
theorem four_occurs : Occurs ∅ four 4 := by
  rw [joint_losses]
  refine ⟨0, cone_zero _, four, four_incr, (zero_add _).symm, ?_⟩
  have : fourInt univ = 4 := by decide +kernel
  rw [four, this]
  norm_num

/-- The classical outer bound: increasing submodular vectors. -/
def classical (V : Type) [Fintype V] : Set (Finset V → ℝ) :=
  {h | h ∅ = 0 ∧ Monotone h ∧ ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B}

theorem cone_classical {V : Type} [Fintype V] {S : Schema V} : cone S ⊆ classical V := fun _ hh =>
  ⟨(cone_incr hh).zero, fun _ _ s => (cone_incr hh).mono s, cone_submodular hh⟩

/-- With the classical bound in place of the entropy cone the cost would be zero. -/
theorem four_classical : IsLeast {r | ∃ h ∈ classical (Fin 4), ∃ d, Incr ∅ d ∧
    four = h + d ∧ d univ = r} 0 := by
  refine ⟨⟨four, ⟨four_incr.zero, fun _ _ s => four_mono s,
    fun A B => by convert four_submodular A B⟩, 0, incr_zero _,
    (add_zero _).symm, rfl⟩, ?_⟩
  rintro r ⟨_, _, d, hd, _, rfl⟩
  exact hd.nonneg _

end Deviation
