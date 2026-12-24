import Product

/-! Functional dependencies on a finite set of columns: closure, the lattice
of closed sets, and the cost of a linear form as a maximum over upward
closed families of closed sets. -/
noncomputable section
open scoped Classical
open Finset
namespace Deviation

variable {V : Type} [Fintype V]

/-- A list of dependencies `A → B`, given by the pairs `(A, B)`. -/
abbrev Schema (V : Type) := Set (Finset V × Finset V)

/-- A set of columns is closed if it contains the right side of every
dependency whose left side it contains. -/
def Closed (S : Schema V) (C : Finset V) : Prop := ∀ d ∈ S, d.1 ⊆ C → d.2 ⊆ C

/-- The least closed superset. -/
def cl (S : Schema V) (A : Finset V) : Finset V :=
  univ.filter fun v => ∀ C, Closed S C → A ⊆ C → v ∈ C

variable {S : Schema V} {A B C : Finset V}

theorem closed_univ' : Closed S univ := fun _ _ _ => subset_univ _

theorem subset_cl (S : Schema V) (A : Finset V) : A ⊆ cl S A := fun _ hv =>
  mem_filter.mpr ⟨mem_univ _, fun _ _ h => h hv⟩

theorem cl_min (hC : Closed S C) (h : A ⊆ C) : cl S A ⊆ C := fun _ hv =>
  (mem_filter.mp hv).2 C hC h

theorem closed_cl (S : Schema V) (A : Finset V) : Closed S (cl S A) := by
  intro d hd h v hv
  refine mem_filter.mpr ⟨mem_univ _, fun C hC hA => ?_⟩
  exact hC d hd (h.trans (cl_min hC hA)) hv

theorem cl_mono (h : A ⊆ B) : cl S A ⊆ cl S B := cl_min (closed_cl S B) (h.trans (subset_cl S B))

theorem cl_eq (h : Closed S A) : cl S A = A := (cl_min h subset_rfl).antisymm (subset_cl S A)

@[simp] theorem cl_cl (A : Finset V) : cl S (cl S A) = cl S A := cl_eq (closed_cl S A)

@[simp] theorem cl_univ : cl S univ = univ := cl_eq closed_univ'

theorem closed_iff : Closed S A ↔ cl S A = A := ⟨cl_eq, fun h => h ▸ closed_cl S A⟩

theorem cl_empty_schema (A : Finset V) : cl (∅ : Schema V) A = A :=
  cl_eq fun _ h => absurd h (Set.notMem_empty _)

/-! ### Tables and agreement -/

section tables
variable {Ω α : Type}

def Agree (A : Finset V) (u w : V → α) : Prop := ∀ v ∈ A, u v = w v

/-- Any two rows agreeing on the left side of a dependency agree on its right. -/
def Obeys (S : Schema V) (X : Ω → V → α) : Prop :=
  ∀ d ∈ S, ∀ x y, Agree d.1 (X x) (X y) → Agree d.2 (X x) (X y)

omit [Fintype V] in
theorem Agree.mono {u w : V → α} (h : Agree B u w) (s : A ⊆ B) : Agree A u w :=
  fun v hv => h v (s hv)

omit [Fintype V] in
theorem Agree.symm {u w : V → α} (h : Agree A u w) : Agree A w u := fun v hv => (h v hv).symm

/-- A table obeys the dependencies exactly when all agreement sets are closed. -/
theorem obeys_iff {X : Ω → V → α} :
    Obeys S X ↔ ∀ x y, Closed S (univ.filter fun v => X x v = X y v) := by
  constructor
  · intro h x y d hd s v hv
    exact mem_filter.mpr ⟨mem_univ _, h d hd x y (fun _ hu => (mem_filter.mp (s hu)).2) v hv⟩
  · intro h d hd x y s v hv
    exact (mem_filter.mp (h x y d hd (fun u hu => mem_filter.mpr ⟨mem_univ _, s u hu⟩) hv)).2

theorem Obeys.agree_cl {X : Ω → V → α} (h : Obeys S X) {x y : Ω} (s : Agree A (X x) (X y)) :
    Agree (cl S A) (X x) (X y) := fun _ hv =>
  (mem_filter.mp (cl_min (obeys_iff.mp h x y)
    (fun u hu => mem_filter.mpr ⟨mem_univ _, s u hu⟩) hv)).2

/-- Projection of a row onto a set of columns, as a padded word. -/
def pad (A : Finset V) (w : V → α) (v : V) : Option α := if v ∈ A then some (w v) else none

omit [Fintype V] in
theorem pad_eq {u w : V → α} : pad A u = pad A w ↔ Agree A u w := by
  constructor
  · intro h v hv
    have e := congrFun h v
    simpa [pad, hv] using e
  · intro h
    funext v
    by_cases hv : v ∈ A
    · simp [pad, hv, h v hv]
    · simp [pad, hv]

end tables

/-! ### The lattice of closed sets -/

/-- Closed sets, ordered by inclusion. -/
abbrev Flat (S : Schema V) := {C : Finset V // Closed S C}

instance : OrderTop (Flat S) where
  top := ⟨univ, closed_univ'⟩
  le_top C := subset_univ C.1

instance : OrderBot (Flat S) where
  bot := ⟨cl S ∅, closed_cl S ∅⟩
  bot_le C := cl_min C.2 (empty_subset _)

def flat (S : Schema V) (A : Finset V) : Flat S := ⟨cl S A, closed_cl S A⟩

@[simp] theorem bot_val : (⊥ : Flat S).1 = cl S ∅ := rfl
@[simp] theorem top_val : (⊤ : Flat S).1 = univ := rfl

/-- Combine coefficients with the same closure. -/
def push (S : Schema V) (a : Finset V → ℝ) (C : Flat S) : ℝ :=
  ∑ A with cl S A = C.1, a A

theorem form_push (a v : Finset V → ℝ) (hv : ∀ A, v (cl S A) = v A) :
    form (push S a) (fun C => v C.1) = form a v := by
  unfold form push
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Finset V))) (t := (univ : Finset (Flat S)))
    (g := flat S) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun C _ => ?_
  rw [sum_mul]
  have e : (univ.filter fun A => cl S A = C.1) = univ.filter fun A => flat S A = C := by
    ext A
    simp [flat, Subtype.ext_iff]
  rw [e]
  refine sum_congr rfl fun A hA => ?_
  have h : cl S A = C.1 := congrArg Subtype.val (mem_filter.mp hA).2
  change a A * v C.1 = a A * v A
  rw [← h, hv]

/-! ### The cost -/

/-- Upward closed families of closed sets which omit the closure of ∅. -/
structure UpFamily (S : Schema V) (U : Finset (Finset V)) : Prop where
  closed : ∀ C ∈ U, Closed S C
  up : ∀ C ∈ U, ∀ C', Closed S C' → C ⊆ C' → C' ∈ U
  bottom : cl S ∅ ∉ U

/-- The contribution of a family: the sum of the negated coefficients on it. -/
def gain (S : Schema V) (a : Finset V → ℝ) (U : Finset (Finset V)) : ℝ :=
  -∑ A with cl S A ∈ U, a A

theorem upFamily_empty (S : Schema V) : UpFamily S ∅ :=
  ⟨by simp, by simp, by simp⟩

def families (S : Schema V) : Finset (Finset (Finset V)) := univ.filter (UpFamily S)

theorem families_nonempty (S : Schema V) : (families S).Nonempty :=
  ⟨∅, mem_filter.mpr ⟨mem_univ _, upFamily_empty S⟩⟩

/-- Equation (1). -/
def cost (S : Schema V) (a : Finset V → ℝ) : ℝ :=
  (families S).sup' (families_nonempty S) (gain S a)

theorem gain_le_cost (a : Finset V → ℝ) {U : Finset (Finset V)} (h : UpFamily S U) :
    gain S a U ≤ cost S a := le_sup' (gain S a) (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem exists_cost (S : Schema V) (a : Finset V → ℝ) :
    ∃ U, UpFamily S U ∧ gain S a U = cost S a := by
  obtain ⟨U, hU, e⟩ := exists_mem_eq_sup' (families_nonempty S) (gain S a)
  exact ⟨U, (mem_filter.mp hU).2, e.symm⟩

theorem cost_nonneg (S : Schema V) (a : Finset V → ℝ) : 0 ≤ cost S a := by
  simpa [gain] using gain_le_cost a (upFamily_empty S)

theorem cost_le {a : Finset V → ℝ} {c : ℝ} (h : ∀ U, UpFamily S U → gain S a U ≤ c) :
    cost S a ≤ c := sup'_le _ _ fun U hU => h U (mem_filter.mp hU).2

/-- Families in the lattice and families of closed sets are the same thing. -/
theorem upFamily_image {U : Finset (Flat S)} (h : UpperChoice U) :
    UpFamily S (U.image Subtype.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨D, _, rfl⟩ := mem_image.mp hC
    exact D.2
  · intro C hC C' hC' s
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hC
    exact mem_image.mpr ⟨⟨C', hC'⟩, h.2 hD s, rfl⟩
  · intro hb
    obtain ⟨D, hD, e⟩ := mem_image.mp hb
    exact h.1 ((Subtype.ext e : D = ⊥) ▸ hD)

theorem gain_image (a : Finset V → ℝ) (U : Finset (Flat S)) :
    gain S a (U.image Subtype.val) = -∑ C ∈ U, push S a C := by
  unfold gain push
  congr 1
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun A => cl S A ∈ U.image Subtype.val)
    (t := U) (g := flat S)]
  · refine sum_congr rfl fun C hC => ?_
    refine sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_image, flat]
    constructor
    · rintro ⟨_, e⟩
      exact congrArg Subtype.val e
    · intro e
      exact ⟨⟨C, hC, e.symm⟩, Subtype.ext e⟩
  · intro A hA
    obtain ⟨D, hD, e⟩ := mem_image.mp (mem_filter.mp hA).2
    have : flat S A = D := Subtype.ext e.symm
    exact this ▸ hD

theorem cut_cost (S : Schema V) (a : Finset V → ℝ) : Cut (push S a) (cost S a) := by
  intro U hU _
  rw [← gain_image]
  exact gain_le_cost a (upFamily_image hU)

/-! ### Increasing profiles -/

/-- The cone of increasing profiles on closed sets, zero at the bottom and
extended to all sets by closure. -/
structure Incr (S : Schema V) (d : Finset V → ℝ) : Prop where
  zero : d ∅ = 0
  mono : ∀ ⦃A B⦄, A ⊆ B → d A ≤ d B
  flat : ∀ A, d (cl S A) = d A

theorem Incr.nonneg {d : Finset V → ℝ} (h : Incr S d) (A : Finset V) : 0 ≤ d A :=
  h.zero ▸ h.mono (empty_subset A)

theorem Incr.le_top {d : Finset V → ℝ} (h : Incr S d) (A : Finset V) : d A ≤ d univ :=
  h.mono (subset_univ A)

theorem incr_zero (S : Schema V) : Incr S 0 := ⟨rfl, fun _ _ _ => le_rfl, fun _ => rfl⟩

theorem Incr.add {d e : Finset V → ℝ} (h : Incr S d) (g : Incr S e) : Incr S (d + e) :=
  ⟨by simp [h.zero, g.zero], fun _ _ s => add_le_add (h.mono s) (g.mono s),
    fun A => by simp [h.flat, g.flat]⟩

theorem Incr.smul {d : Finset V → ℝ} (h : Incr S d) {c : ℝ} (hc : 0 ≤ c) : Incr S (c • d) :=
  ⟨by simp [h.zero], fun _ _ s => mul_le_mul_of_nonneg_left (h.mono s) hc,
    fun A => by simp [h.flat]⟩

/-- Equation (4). -/
theorem layers {d : Finset V → ℝ} (h : Incr S d) (a : Finset V → ℝ) :
    -form a d ≤ cost S a * d univ := by
  rw [← form_push (S := S) a d h.flat]
  have b := layer_bound (cut_cost S a) (fun C : Flat S => d C.1) (fun _ _ s => h.mono s)
    (show d (cl S ∅) = 0 by rw [h.flat, h.zero])
  exact b

/-- The indicator of an upward closed family. -/
def level (S : Schema V) (U : Finset (Finset V)) (A : Finset V) : ℝ :=
  if cl S A ∈ U then 1 else 0

theorem level_incr {U : Finset (Finset V)} (h : UpFamily S U) : Incr S (level S U) := by
  refine ⟨if_neg h.bottom, fun A B s => ?_, fun A => by simp [level]⟩
  unfold level
  by_cases hA : cl S A ∈ U
  · rw [if_pos hA, if_pos (h.up _ hA _ (closed_cl S B) (cl_mono s))]
  · rw [if_neg hA]
    split <;> norm_num

theorem level_le_one (U : Finset (Finset V)) (A : Finset V) : level S U A ≤ 1 := by
  unfold level
  split <;> norm_num

theorem form_level (a : Finset V → ℝ) (U : Finset (Finset V)) :
    -form a (level S U) = gain S a U := by
  simp [form, level, gain, sum_filter]

/-- The cost is the maximum of `-F` on increasing profiles with top at most one. -/
theorem cost_isGreatest (S : Schema V) (a : Finset V → ℝ) :
    IsGreatest {r | ∃ d, Incr S d ∧ d univ ≤ 1 ∧ r = -form a d} (cost S a) := by
  constructor
  · obtain ⟨U, hU, e⟩ := exists_cost S a
    exact ⟨level S U, level_incr hU, level_le_one U _, by rw [form_level, e]⟩
  · rintro r ⟨d, hd, h1, rfl⟩
    exact (layers hd a).trans (mul_le_of_le_one_right (cost_nonneg S a) h1)

end Deviation
