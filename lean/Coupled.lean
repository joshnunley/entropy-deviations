import Cone
import Mathlib.Data.ENNReal.Inv
import Mathlib.Topology.Order.Lattice

/-! Several random rows on one probability space. The root shares prescribed
columns with each further row. The closed cone of their joint entropy
profiles is an instance of the cone for one row over a larger column set. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ENNReal
open Finset Real Filter Topology
namespace Deviation

/-! ### Changing symbols and forgetting dependencies -/

section change
variable {V : Type} [Fintype V] {S S' : Schema V}

/-- Rename the symbols, separately in every column. -/
def Model.recode (M : Model S') (h : S ⊆ S') {β : Type} (r : M.Ω → V → β)
    (hr : ∀ v x y, r x v = r y v ↔ M.row x v = M.row y v) : Model S where
  Ω := M.Ω
  α := β
  fin := M.fin
  row := r
  distinct x y e := M.distinct (funext fun v => (hr v x y).mp (congrFun e v))
  obeys d hd x y a v hv := (hr v x y).mpr
    (M.obeys d (h hd) x y (fun u hu => (hr u x y).mp (a u hu)) v hv)
  p := M.p
  law := M.law
  pos := M.pos

theorem Model.recode_H (M : Model S') (h : S ⊆ S') {β : Type} (r : M.Ω → V → β)
    (hr : ∀ v x y, r x v = r y v ↔ M.row x v = M.row y v) : (M.recode h r hr).H = M.H := by
  funext A
  refine entropy_partition (fun x y => ?_) M.p
  refine ((M.recode h r hr).key_eq).trans (Iff.trans ?_ M.key_eq.symm)
  exact forall₂_congr fun v _ => hr v x y

end change

variable {V : Type} [Fintype V] {S : Schema V} {K : Type} [Fintype K]

/-! ### Rows and contact sets -/

/-- The columns `A` of the row `s`. -/
def strip (s : Option K) (A : Finset V) : Finset (Option K × V) := {s} ×ˢ A

theorem mem_strip {s : Option K} {A : Finset V} {z : Option K × V} :
    z ∈ strip s A ↔ z.1 = s ∧ z.2 ∈ A := by
  rw [strip, mem_product, mem_singleton]

theorem agree_strip {α : Type} {s : Option K} {A : Finset V} {u w : Option K × V → α} :
    Agree (strip s A) u w ↔ Agree A (fun v => u (s, v)) fun v => w (s, v) := by
  constructor
  · exact fun h v hv => h (s, v) (mem_strip.mpr ⟨rfl, hv⟩)
  · rintro h ⟨t, v⟩ hz
    obtain ⟨rfl, hv⟩ := mem_strip.mp hz
    exact h v hv

/-- The root `none` is in contact with itself on all columns. -/
def contact (C : K → Finset V) : Option K → Finset V
  | none => univ
  | some k => C k

/-- Every row obeys the dependencies individually. -/
def rowwise (S : Schema V) (K : Type) : Schema (Option K × V) :=
  {d | ∃ s : Option K, ∃ e ∈ S, d = (strip s e.1, strip s e.2)}

/-- Literal equality with the root on the contact sets. -/
def Meets (C : K → Finset V) (M : Model (rowwise S K)) : Prop :=
  ∀ s, ∀ v ∈ contact C s, ∀ x, M.row x (s, v) = M.row x (none, v)

/-- The closure of the positive multiples of the joint entropy profiles. -/
def coupled (S : Schema V) (C : K → Finset V) : Set (Finset (Option K × V) → ℝ) :=
  closure {h | ∃ (M : Model (rowwise S K)) (c : ℝ), Meets C M ∧ 0 < c ∧ h = c • M.H}

/-- The same contacts as dependencies in both directions. -/
def linked (S : Schema V) (C : K → Finset V) : Schema (Option K × V) :=
  rowwise S K ∪ {d | ∃ s, ∃ v ∈ contact C s,
    d = ({(s, v)}, {(none, v)}) ∨ d = ({(none, v)}, {(s, v)})}

theorem linked_iff {C : K → Finset V} (M : Model (linked S C)) {s : Option K} {v : V}
    (hv : v ∈ contact C s) (x y : M.Ω) :
    M.row x (none, v) = M.row y (none, v) ↔ M.row x (s, v) = M.row y (s, v) := by
  constructor
  · intro h
    refine M.obeys _ (Or.inr ⟨s, v, hv, Or.inr rfl⟩) x y (fun u hu => ?_) _ (mem_singleton_self _)
    rw [mem_singleton.mp hu, h]
  · intro h
    refine M.obeys _ (Or.inr ⟨s, v, hv, Or.inl rfl⟩) x y (fun u hu => ?_) _ (mem_singleton_self _)
    rw [mem_singleton.mp hu, h]

/-- Copy the root's symbols to all contacts. -/
def aligned {C : K → Finset V} (M : Model (linked S C)) (x : M.Ω) (z : Option K × V) : M.α :=
  if z.2 ∈ contact C z.1 then M.row x (none, z.2) else M.row x z

theorem aligned_iff {C : K → Finset V} (M : Model (linked S C)) (z : Option K × V) (x y : M.Ω) :
    aligned M x z = aligned M y z ↔ M.row x z = M.row y z := by
  unfold aligned
  by_cases h : z.2 ∈ contact C z.1
  · rw [if_pos h, if_pos h]
    exact linked_iff M h x y
  · rw [if_neg h, if_neg h]

def align {C : K → Finset V} (M : Model (linked S C)) : Model (rowwise S K) :=
  M.recode Set.subset_union_left (aligned M) (aligned_iff M)

theorem align_meets {C : K → Finset V} (M : Model (linked S C)) : Meets C (align M) := by
  intro s v hv x
  have a (y : M.Ω) (t : Option K) (ht : v ∈ contact C t) : aligned M y (t, v) = M.row y (none, v) :=
    if_pos ht
  exact (a x s hv).trans (a x none (mem_univ v)).symm

theorem align_H {C : K → Finset V} (M : Model (linked S C)) : (align M).H = M.H :=
  M.recode_H _ _ _

/-- Literal contacts are dependencies. -/
def tie {C : K → Finset V} (M : Model (rowwise S K)) (h : Meets C M) : Model (linked S C) where
  Ω := M.Ω
  α := M.α
  fin := M.fin
  row := M.row
  distinct := M.distinct
  obeys := by
    rintro d (hd | ⟨s, v, hv, rfl | rfl⟩) x y a
    · exact M.obeys d hd x y a
    · intro u hu
      rw [mem_singleton.mp hu, ← h s v hv, ← h s v hv]
      exact a _ (mem_singleton_self _)
    · intro u hu
      rw [mem_singleton.mp hu, h s v hv, h s v hv]
      exact a _ (mem_singleton_self _)
  p := M.p
  law := M.law
  pos := M.pos

/-- Literal contacts and contacts up to renaming give the same cone. -/
theorem coupled_eq (S : Schema V) (C : K → Finset V) : coupled S C = cone (linked S C) := by
  unfold coupled cone
  congr 1
  ext h
  constructor
  · rintro ⟨M, c, m, hc, rfl⟩
    exact ⟨tie M m, c, hc, rfl⟩
  · rintro ⟨M, c, hc, rfl⟩
    exact ⟨align M, c, align_meets M, hc, by rw [align_H]⟩

/-! ### The two maxima -/

/-- `u_s(A, B)`. -/
def rowGap (h : Finset (Option K × V) → ℝ) (s : Option K) (A B : Finset V) : ℝ :=
  h (strip s (A ∪ B)) - h (strip s A)

/-- The rows in contact with the root on `A`. -/
def suppliers (C : K → Finset V) (A : Finset V) : Finset (Option K) :=
  univ.filter fun s => A ⊆ contact C s

theorem root_supplies (C : K → Finset V) (A : Finset V) : none ∈ suppliers C A :=
  mem_filter.mpr ⟨mem_univ _, subset_univ A⟩

/-- `max u_s(A, B)` over the rows in contact with the root on `A`. -/
def localRate (C : K → Finset V) (h : Finset (Option K × V) → ℝ) (A B : Finset V) : ℝ :=
  (suppliers C A).sup' ⟨none, root_supplies C A⟩ fun s => rowGap h s A B

/-- `max (u_s(A, B) + v_s(A) / p)` over all rows. -/
def globalRate (h : Finset (Option K × V) → ℝ) (A B : Finset V) (p : ℝ≥0∞) : ℝ :=
  (univ : Finset (Option K)).sup' ⟨none, mem_univ _⟩ fun s =>
    rowGap h s A B + (p⁻¹).toReal * h (strip s A)

theorem rowGap_continuous (s : Option K) (A B : Finset V) :
    Continuous fun h : Finset (Option K × V) → ℝ => rowGap h s A B := by
  unfold rowGap
  fun_prop

theorem rowGap_smul (c : ℝ) (h : Finset (Option K × V) → ℝ) (s : Option K) (A B : Finset V) :
    rowGap (c • h) s A B = c * rowGap h s A B := by
  simp only [rowGap, Pi.smul_apply, smul_eq_mul]
  ring

theorem localRate_continuous (C : K → Finset V) (A B : Finset V) :
    Continuous fun h => localRate C h A B := by
  unfold localRate
  exact Continuous.finset_sup'_apply _ fun s _ => rowGap_continuous s A B

theorem globalRate_continuous (A B : Finset V) (p : ℝ≥0∞) :
    Continuous fun h : Finset (Option K × V) → ℝ => globalRate h A B p := by
  unfold globalRate
  refine Continuous.finset_sup'_apply _ fun s _ => ?_
  have := rowGap_continuous (V := V) s A B
  fun_prop

theorem sup'_scale {ι : Type} {T : Finset ι} (ne : T.Nonempty) {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    (T.sup' ne fun i => c * f i) = c * T.sup' ne f := by
  refine le_antisymm (sup'_le _ _ fun i hi => mul_le_mul_of_nonneg_left (le_sup' f hi) hc) ?_
  obtain ⟨i, hi, e⟩ := exists_mem_eq_sup' ne f
  rw [e]
  exact le_sup' (fun i => c * f i) hi

theorem localRate_smul (C : K → Finset V) {c : ℝ} (hc : 0 ≤ c) (h : Finset (Option K × V) → ℝ)
    (A B : Finset V) : localRate C (c • h) A B = c * localRate C h A B := by
  refine Eq.trans ?_ (sup'_scale _ hc _)
  exact congrArg _ (funext fun s => rowGap_smul c h s A B)

theorem globalRate_smul {c : ℝ} (hc : 0 ≤ c) (h : Finset (Option K × V) → ℝ)
    (A B : Finset V) (p : ℝ≥0∞) : globalRate (c • h) A B p = c * globalRate h A B p := by
  refine Eq.trans ?_ (sup'_scale _ hc _)
  refine congrArg _ (funext fun s => ?_)
  rw [rowGap_smul, Pi.smul_apply, smul_eq_mul]
  ring

end Deviation
