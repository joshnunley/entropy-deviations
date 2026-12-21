import Change

/-! One distinguished row, plus n rows for each closed set. Redundant
labels outside the sparse instance are harmless. The zero-set of a row
indexed by a chosen set is replaced by the bottom. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Deviation

variable {I : Type} [PartialOrder I] [OrderBot I] [OrderTop I]
abbrev Rows (I : Type) (n : ℕ) := Option (I × Fin n)

namespace Rows
variable {U : Finset I} {n : ℕ}

def mask (U : Finset I) : Rows I n → I
  | none => ⊤
  | some (j,_) => if j ∈ U then ⊥ else j

def tag (U : Finset I) (i : I) (x : Rows I n) : Rows I n :=
  if i ≤ mask U x then none else x

@[simp] theorem tag_zero (U : Finset I) (i : I) : tag U i (none : Rows I n) = none := by
  simp [tag,mask]

theorem agree (U : Finset I) (i : I) (x y : Rows I n) :
    tag U i x = tag U i y ↔ x = y ∨ (i ≤ mask U x ∧ i ≤ mask U y) := by
  by_cases h : x = y
  · simp [h]
  have hx : x = none → i ≤ mask U x := by intro a; simp [a,mask]
  have hy : y = none → i ≤ mask U y := by intro a; simp [a,mask]
  unfold tag
  split <;> split
  · simp_all
  · rename_i _ hn
    exact iff_of_false (fun e => hn (hy e.symm)) (by simp [h,hn])
  · rename_i hn _
    exact iff_of_false (fun e => hn (hx e)) (by simp [h,hn])
  · rename_i hn _
    simp [hn,h]

/-- A is any family of original columns whose closures generate i. This
equivalence connects the abstract key exactly to tuple projection. -/
theorem generated {V : Type} (G : V → I) (A : Finset V) (i : I)
    (gen : ∀ j, i ≤ j ↔ ∀ v ∈ A, G v ≤ j) (U : Finset I) (x y : Rows I n) :
    tag U i x = tag U i y ↔ ∀ v ∈ A, tag U (G v) x = tag U (G v) y := by
  by_cases h : x = y
  · simp [h]
  simp only [agree, h, false_or, gen]
  exact ⟨fun h' v hv => ⟨h'.1 v hv,h'.2 v hv⟩,fun h' =>
    ⟨fun v hv => (h' v hv).1, fun v hv => (h' v hv).2⟩⟩

theorem charge (hu : UpperChoice U) {i : I} (hi : i ∈ U) (x : Rows I n) :
    tag U i x = x := by
  cases x with
  | none => exact tag_zero _ _
  | some z =>
    obtain ⟨j,k⟩ := z
    have hbot : ¬i ≤ ⊥ := fun e => hu.1 (hu.2 hi e)
    by_cases h : j ∈ U
    · simp [tag,mask,h,hbot]
    · have e : ¬i ≤ j := fun e' => h (hu.2 hi e')
      simp [tag,mask,h,e]

theorem scheme (hu : UpperChoice U) (ht : ⊤ ∈ U) (n : ℕ) :
    Scheme (tag (n := n) U) := by
  constructor
  · intro x y
    exact (agree _ _ _ _).mpr (.inr ⟨bot_le,bot_le⟩)
  · intro x y h
    rwa [charge hu ht,charge hu ht] at h
  · intro i j hij x y h
    rw [agree] at h ⊢
    exact h.imp_right fun a => ⟨hij.trans a.1,hij.trans a.2⟩

variable [Fintype I]

theorem multiplicity {i : I} (hi : i ∉ U) (n : ℕ) :
    n ≤ (univ.filter fun x : Rows I n => tag U i x = none).card := by
  let g := fun k : Fin n => (some (i,k) : Rows I n)
  have gi : Function.Injective g := by
    intro x y h
    simpa [g] using h
  have sub : univ.image g ⊆ univ.filter (fun x : Rows I n => tag U i x = none) := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [g,tag,mask,hi]
  have l := card_le_card sub
  rwa [card_image_of_injective _ gi,card_univ,Fintype.card_fin] at l

end Rows
end Deviation
