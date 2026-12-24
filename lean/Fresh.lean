import Extract
import Alphabets
import Chain
import Exponents
import Mathlib.Data.Finset.Option

/-! Conditioning on a fresh common column. Validity of a form without
dependencies is equivalent to validity of a form whose coefficients sum to
zero and whose sets all contain the new column. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation

/-- Conditional entropy as an average over the conditional laws. -/
theorem kernel_entropy {Ω α β : Type} [Fintype Ω] {p : Ω → ℝ} (pp : ∀ x, 0 < p x)
    {f : Ω → α} {g : Ω → β} (h : Refines g f) :
    entropy p g - entropy p f = ∑ x, p x * entropy (kernel p f x) g := by
  have inner (x : Ω) : entropy (kernel p f x) g =
      ∑ y, kernel p f x y * (loss p g y - loss p f y) := by
    refine sum_congr rfl fun y _ => ?_
    by_cases e : f y = f x
    · have m : mass (kernel p f x) g y = mass p g y / mass p f y := by
        rw [← mass_div]
        refine sum_congr rfl fun z _ => ?_
        by_cases k : g z = g y
        · rw [if_pos k, if_pos k, kernel, if_pos ((h k).trans e), mass_same p e]
        · rw [if_neg k, if_neg k]
      rw [loss, m, Real.log_div (mass_pos pp g y).ne' (mass_pos pp f y).ne', loss, loss]
      ring
    · rw [kernel, if_neg e, zero_mul, zero_mul]
  rw [sum_congr rfl fun x _ => by rw [inner x],
    kernel_mean (fun x => (pp x).le) (fun _ => rfl) fun y => loss p g y - loss p f y]
  simp only [mul_sub, sum_sub_distrib]
  rfl

variable {V : Type} [Fintype V]

/-- Every entropy `H(A)` is replaced by `H(A Z) - H(Z)`, where `Z` is the new
column `none`. -/
def fresh (a : Finset V → ℝ) : Finset (Option V) → ℝ :=
  ∑ A, a A • (Pi.single (insertNone A) 1 - Pi.single {none} 1)

theorem form_fresh (a : Finset V → ℝ) (h : Finset (Option V) → ℝ) :
    form (fresh a) h = form a fun A => h (insertNone A) - h {none} := by
  have e (B : Finset (Option V)) : fresh a B * h B = ∑ A, a A *
      ((Pi.single (insertNone A) 1 : Finset (Option V) → ℝ) B * h B -
        (Pi.single {none} 1 : Finset (Option V) → ℝ) B * h B) := by
    rw [fresh, Finset.sum_apply, sum_mul]
    refine sum_congr rfl fun A _ => ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [form, sum_congr rfl fun B _ => e B, sum_comm, form]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_sum, sum_sub_distrib]
  simp [Pi.single_apply]

/-- The coefficients sum to zero. -/
theorem fresh_sum (a : Finset V → ℝ) : ∑ B, fresh a B = 0 := by
  have h := form_fresh a fun _ => 1
  simpa [form] using h

/-- Every set with a nonzero coefficient contains the new column. -/
theorem fresh_mem {a : Finset V → ℝ} {B : Finset (Option V)} (h : fresh a B ≠ 0) : none ∈ B := by
  by_contra n
  refine h ?_
  rw [fresh, Finset.sum_apply]
  refine sum_eq_zero fun A _ => ?_
  have e1 : B ≠ insertNone A := fun e => n (e ▸ none_mem_insertNone)
  have e2 : B ≠ {none} := fun e => n (e ▸ mem_singleton_self none)
  rw [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne e1, Pi.single_eq_of_ne e2, sub_zero,
    smul_zero]

/-- Removal of a constant column. -/
def Model.forget (N : Model (∅ : Schema (Option V))) (h : ∀ x y, N.row x none = N.row y none) :
    Model (∅ : Schema V) where
  Ω := N.Ω
  α := N.α
  fin := N.fin
  row x v := N.row x (some v)
  distinct x y e := N.distinct (funext fun v => match v with
    | none => h x y
    | some v => congrFun e v)
  obeys _ hd := absurd hd (Set.notMem_empty _)
  p := N.p
  law := N.law
  pos := N.pos

theorem Model.forget_H (N : Model (∅ : Schema (Option V)))
    (h : ∀ x y, N.row x none = N.row y none) (A : Finset V) :
    (N.forget h).H A = N.H (insertNone A) := by
  refine entropy_partition (fun x y => ((N.forget h).key_eq).trans (Iff.trans ?_ N.key_eq.symm)) N.p
  constructor
  · intro e v hv
    cases v with
    | none => exact h x y
    | some v => exact e v (some_mem_insertNone.mp hv)
  · exact fun e v hv => e (some v) (some_mem_insertNone.mpr hv)

/-- Validity is unchanged. -/
theorem valid_fresh (a : Finset V → ℝ) :
    Valid (∅ : Schema (Option V)) (fresh a) ↔ Valid (∅ : Schema V) a := by
  constructor
  · intro v M
    have hc : ∀ u : V, ∃ w : Option V, id w = some u := fun u => ⟨some u, rfl⟩
    have b := v (M.fill id hc)
    rw [form_fresh] at b
    have e : (fun A => (M.fill id hc).H (insertNone A) - (M.fill id hc).H {none}) = M.H := by
      funext A
      have one : (M.fill id hc).H (insertNone A) = M.H A :=
        congrArg (expect M.p) (funext fun x => M.fill_s hc x fun u => by simp)
      have two : (M.fill id hc).H {none} = M.H ∅ :=
        congrArg (expect M.p) (funext fun x => M.fill_s hc x fun u => by simp)
      rw [one, two, M.H_incr.zero, sub_zero]
    rwa [e] at b
  · intro v N
    have ref (A : Finset V) : Refines (N.key (insertNone A)) (N.key {none}) :=
      N.key_refines (singleton_subset_iff.mpr none_mem_insertNone)
    have split : (fun A => N.H (insertNone A) - N.H {none}) =
        fun A => ∑ x, N.p x * entropy (kernel N.p (N.key {none}) x) (N.key (insertNone A)) :=
      funext fun A => kernel_entropy N.pos (ref A)
    have swap : form a (fun A => ∑ x, N.p x *
        entropy (kernel N.p (N.key {none}) x) (N.key (insertNone A))) =
        ∑ x, N.p x * form a fun A =>
          entropy (kernel N.p (N.key {none}) x) (N.key (insertNone A)) := by
      simp only [form, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun A _ => by ring
    rw [form_fresh, split, swap]
    refine sum_nonneg fun x _ => mul_nonneg (N.pos x).le ?_
    have law : Law (kernel N.p (N.key {none}) x) :=
      ⟨kernel_nonneg (fun y => (N.pos y).le) _ x, kernel_total (mass_pos N.pos _ x).ne'⟩
    have same (y : (N.reweight _ law).Ω) : N.key {none} y.1 = N.key {none} x := by
      by_contra n
      exact y.2.ne' (if_neg n)
    have const (y z : (N.reweight _ law).Ω) :
        (N.reweight _ law).row y none = (N.reweight _ law).row z none :=
      N.key_eq.mp ((same y).trans (same z).symm) none (mem_singleton_self none)
    have b := v ((N.reweight _ law).forget const)
    have e : ((N.reweight _ law).forget const).H = fun A =>
        entropy (kernel N.p (N.key {none}) x) (N.key (insertNone A)) :=
      funext fun A => (Model.forget_H _ const A).trans (N.reweight_H _ law _)
    rwa [e] at b

/-- Validity of any form is equivalent to the normalized comparison on tables
for a form whose coefficients sum to zero and whose sets share a column. -/
theorem fresh_test (a : Finset V → ℝ) {l : ℝ} (hl : 0 < l) (small : l * weight1 (fresh a) ≤ 1) :
    Valid (∅ : Schema V) a ↔ ∀ M : Model (∅ : Schema (Option V)), M.Table →
      (M.rows : ℝ)⁻¹ * ∑ x, ∏ B, ((M.fib B x : ℝ) / M.rows) ^ (l * fresh a B) ≤ 1 :=
  (valid_fresh a).symm.trans (validity_test (fresh a) hl small)

end Deviation
