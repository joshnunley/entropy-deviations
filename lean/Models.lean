import Schema
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Permitted finite laws, their surprisal and entropy profiles, and uniform
tables. Rows are distinct and every listed row has positive probability. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation

/-! ### Entropy from the law of a single map -/

section laws
variable {Ω Λ β γ : Type} [Fintype Ω] [Fintype Λ] {q : Ω → ℝ}

/-- Probability that `f` takes the value `b`. -/
def pr (q : Ω → ℝ) (f : Ω → β) (b : β) : ℝ := ∑ x with f x = b, q x

theorem mass_eq_pr (q : Ω → ℝ) (f : Ω → β) (x : Ω) : mass q f x = pr q f (f x) := by
  unfold mass pr
  rw [sum_filter]

theorem pr_nonneg (h : ∀ x, 0 ≤ q x) (f : Ω → β) (b : β) : 0 ≤ pr q f b :=
  sum_nonneg fun x _ => h x

theorem pr_eq_zero (q : Ω → ℝ) {f : Ω → β} {b : β} (h : ∀ x, f x ≠ b) : pr q f b = 0 := by
  unfold pr
  rw [filter_false_of_mem fun x _ => h x, sum_empty]

theorem pr_total (q : Ω → ℝ) (f : Ω → β) {T : Finset β} (hT : ∀ x, f x ∈ T) :
    ∑ b ∈ T, pr q f b = ∑ x, q x :=
  sum_fiberwise_of_maps_to (fun x _ => hT x) q

theorem mean_pr (q : Ω → ℝ) (f : Ω → β) (g : β → ℝ) {T : Finset β} (hT : ∀ x, f x ∈ T) :
    ∑ x, q x * g (f x) = ∑ b ∈ T, pr q f b * g b := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (fun x _ => hT x)]
  refine sum_congr rfl fun b _ => ?_
  rw [pr, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

/-- Entropy as a sum over the values of the map. -/
theorem entropy_eq (q : Ω → ℝ) (f : Ω → β) {T : Finset β} (hT : ∀ x, f x ∈ T) :
    entropy q f = ∑ b ∈ T, negMulLog (pr q f b) := by
  unfold entropy expect loss
  simp_rw [mass_eq_pr]
  rw [mean_pr q f (fun b => -log (pr q f b)) hT]
  exact sum_congr rfl fun b _ => by rw [negMulLog]; ring

/-- Two maps with the same law have the same entropy. -/
theorem entropy_congr {q : Ω → ℝ} {r : Λ → ℝ} {f : Ω → β} {g : Λ → β}
    (h : ∀ b, pr q f b = pr r g b) : entropy q f = entropy r g := by
  have a : ∀ x, f x ∈ univ.image f ∪ univ.image g := fun x =>
    mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  have b : ∀ x, g x ∈ univ.image f ∪ univ.image g := fun x =>
    mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  rw [entropy_eq q f a, entropy_eq r g b]
  exact sum_congr rfl fun b _ => by rw [h]

/-- Entropy depends only on the partition into fibers. -/
theorem mass_congr {f : Ω → β} {g : Ω → γ} (h : ∀ x y, f x = f y ↔ g x = g y) (q : Ω → ℝ)
    (x : Ω) : mass q f x = mass q g x := by
  unfold mass
  exact sum_congr rfl fun y _ => by simp only [h]

theorem loss_congr {f : Ω → β} {g : Ω → γ} (h : ∀ x y, f x = f y ↔ g x = g y) (q : Ω → ℝ)
    (x : Ω) : loss q f x = loss q g x := by
  rw [loss, loss, mass_congr h]

theorem entropy_partition {f : Ω → β} {g : Ω → γ} (h : ∀ x y, f x = f y ↔ g x = g y)
    (q : Ω → ℝ) : entropy q f = entropy q g := by
  unfold entropy expect
  exact sum_congr rfl fun x _ => by rw [loss_congr h]

/-- Entropy sees the partition on the support only. -/
theorem entropy_support {f : Ω → β} {g : Ω → γ}
    (h : ∀ x y, q x ≠ 0 → q y ≠ 0 → (f x = f y ↔ g x = g y)) : entropy q f = entropy q g := by
  unfold entropy expect
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : q x = 0
  · simp [hx]
  have e : mass q f x = mass q g x := by
    unfold mass
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : q y = 0
    · simp [hy]
    · simp only [h y x hy hx]
  rw [loss, loss, e]

theorem pr_comp (q : Ω → ℝ) (f : Ω → β) (g : β → γ) (c : γ) {T : Finset β} (hT : ∀ x, f x ∈ T) :
    pr q (g ∘ f) c = ∑ b ∈ T with g b = c, pr q f b := by
  unfold pr
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun x => (g ∘ f) x = c)
    (t := T.filter fun b => g b = c) (g := f)]
  · refine sum_congr rfl fun b hb => sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter, mem_univ, true_and, Function.comp]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.mp hb).2, h⟩⟩
  · intro x hx
    exact mem_filter.mpr ⟨hT x, (mem_filter.mp hx).2⟩

theorem loss_nonneg (hq : Law q) (pp : ∀ x, 0 < q x) (f : Ω → β) (x : Ω) : 0 ≤ loss q f x :=
  neg_nonneg.mpr (Real.log_nonpos (mass_pos pp f x).le (mass_le_one hq f x))

theorem loss_mono (pp : ∀ x, 0 < q x) {f : Ω → β} {g : Ω → γ} (h : Refines g f) (x : Ω) :
    loss q f x ≤ loss q g x :=
  neg_le_neg (Real.log_le_log (mass_pos pp _ x) (mass_mono (fun y => (pp y).le) x h))

theorem loss_const (hq : Law q) {f : Ω → β} (h : ∀ x y, f x = f y) (x : Ω) : loss q f x = 0 := by
  have hm : mass q f x = 1 := by
    apply Eq.trans _ hq.total
    exact sum_congr rfl fun y _ => if_pos (h y x)
  simp [loss, hm]

theorem mean_const (hq : Law q) (c : ℝ) : expect q (fun _ => c) = c := by
  rw [expect, ← sum_mul, hq.total, one_mul]

theorem mean_mono (hq : ∀ x, 0 ≤ q x) {f g : Ω → ℝ} (h : ∀ x, 0 < q x → f x ≤ g x) :
    expect q f ≤ expect q g := by
  refine sum_le_sum fun x _ => ?_
  rcases (hq x).eq_or_lt with e | e
  · simp [← e]
  · exact mul_le_mul_of_nonneg_left (h x e) e.le

theorem mean_add (q f g : Ω → ℝ) : expect q (fun x => f x + g x) = expect q f + expect q g := by
  simp [expect, mul_add, sum_add_distrib]

theorem mean_sum {ι : Type} (T : Finset ι) (q : Ω → ℝ) (f : ι → Ω → ℝ) :
    expect q (fun x => ∑ i ∈ T, f i x) = ∑ i ∈ T, expect q (f i) := by
  unfold expect
  simp_rw [mul_sum]
  exact sum_comm

theorem sum_support (hq : ∀ x, 0 ≤ q x) (g : Ω → ℝ) :
    ∑ x : {x // 0 < q x}, q x.1 * g x.1 = ∑ x, q x * g x := by
  rw [← sum_subtype (univ.filter fun x => 0 < q x) (by simp) fun x => q x * g x]
  refine sum_subset (filter_subset _ _) fun x _ hx => ?_
  have h : ¬0 < q x := fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
  rw [le_antisymm (not_lt.mp h) (hq x), zero_mul]

theorem pr_support (hq : ∀ x, 0 ≤ q x) (f : Ω → β) (b : β) :
    pr (fun x : {x // 0 < q x} => q x.1) (fun x => f x.1) b = pr q f b := by
  have h := sum_support hq fun x => if f x = b then 1 else 0
  simpa [pr, sum_filter, mul_ite] using h

theorem entropy_support_type (hq : ∀ x, 0 ≤ q x) (f : Ω → β) :
    entropy (fun x : {x // 0 < q x} => q x.1) (fun x => f x.1) = entropy q f :=
  entropy_congr (pr_support hq f)

end laws

/-! ### Models -/

/-- A finite law on distinct rows, all of positive probability, whose
support obeys the dependencies. -/
structure Model {V : Type} (S : Schema V) where
  Ω : Type
  α : Type
  fin : Fintype Ω
  row : Ω → V → α
  distinct : Function.Injective row
  obeys : Obeys S row
  p : Ω → ℝ
  law : Law p
  pos : ∀ x, 0 < p x

attribute [instance] Model.fin

variable {V : Type} [Fintype V] {S : Schema V}

namespace Model
variable (M : Model S)

instance : Nonempty M.Ω := nonempty_of_law M.law

/-- Projection onto a set of columns. -/
def key (A : Finset V) (x : M.Ω) : V → Option M.α := pad A (M.row x)

/-- Surprisal profile at an observation. -/
def s (x : M.Ω) (A : Finset V) : ℝ := loss M.p (M.key A) x

/-- Entropy profile. -/
def H (A : Finset V) : ℝ := entropy M.p (M.key A)

/-- Probability of an event. -/
def prob (E : M.Ω → Prop) : ℝ := ∑ x with E x, M.p x

theorem key_eq {A : Finset V} {x y : M.Ω} :
    M.key A x = M.key A y ↔ Agree A (M.row x) (M.row y) := pad_eq

theorem key_refines {A B : Finset V} (h : A ⊆ B) : Refines (M.key B) (M.key A) :=
  fun _ _ e => M.key_eq.mpr ((M.key_eq.mp e).mono h)

theorem key_empty (x y : M.Ω) : M.key ∅ x = M.key ∅ y :=
  M.key_eq.mpr fun _ h => absurd h (notMem_empty _)

theorem key_univ : Function.Injective (M.key univ) := fun _ _ e =>
  M.distinct (funext fun v => M.key_eq.mp e v (mem_univ v))

theorem key_cl (A : Finset V) (x y : M.Ω) :
    M.key (cl S A) x = M.key (cl S A) y ↔ M.key A x = M.key A y :=
  ⟨fun e => M.key_refines (subset_cl S A) e,
    fun e => M.key_eq.mpr (M.obeys.agree_cl (M.key_eq.mp e))⟩

theorem s_incr (x : M.Ω) : Incr S (M.s x) :=
  ⟨loss_const M.law M.key_empty x, fun _ _ h => loss_mono M.pos (M.key_refines h) x,
    fun A => loss_congr (M.key_cl A) _ x⟩

theorem mean_s (A : Finset V) : expect M.p (fun x => M.s x A) = M.H A := rfl

theorem s_univ (x : M.Ω) : M.s x univ = -log (M.p x) := by
  rw [s, loss, show mass M.p (M.key univ) x = mass M.p id x from
    mass_congr (fun _ _ => ⟨fun e => M.key_univ e, fun e => congrArg _ e⟩) _ x, mass_id]

/-- Closed-set projections form a scheme in the sense of `Change`. -/
theorem scheme : Scheme (fun (C : Flat S) => M.key C.1) where
  bottom x y := (M.key_cl ∅ x y).mpr (M.key_empty x y)
  top := M.key_univ
  nested _ _ h := M.key_refines h

theorem mean_form (q : M.Ω → ℝ) (a : Finset V → ℝ) :
    expect q (fun x => form a (M.s x)) = form a (fun A => expect q (fun x => M.s x A)) := by
  unfold form
  rw [mean_sum]
  exact sum_congr rfl fun A _ => scale_mean q _ _

/-- Reweighting: any law on the rows is again a permitted law on its support. -/
def reweight (q : M.Ω → ℝ) (hq : Law q) : Model S where
  Ω := {x : M.Ω // 0 < q x}
  α := M.α
  fin := inferInstance
  row x := M.row x.1
  distinct _ _ e := Subtype.ext (M.distinct e)
  obeys d hd x y := M.obeys d hd x.1 y.1
  p x := q x.1
  law := by
    refine ⟨fun x => x.2.le, ?_⟩
    simpa [hq.total] using sum_support hq.nonneg fun _ => 1
  pos x := x.2

theorem reweight_H (q : M.Ω → ℝ) (hq : Law q) (A : Finset V) :
    (M.reweight q hq).H A = entropy q (M.key A) := entropy_support_type hq.nonneg (M.key A)

end Model
end Deviation
