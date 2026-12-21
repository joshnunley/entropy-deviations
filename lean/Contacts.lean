import Continuations

/-! Literal sharing with a root on closed contact sets. Rows from separate
copies remain compatible, and only copies covering the key can contribute
to a local query. -/
noncomputable section
open scoped Classical
open Finset
namespace Deviation.Contact
variable {I Ω V α : Type}

def agree (A : Set V) (u v : V → α) := ∀ j ∈ A, u j = v j
def obey (cl : Set V → Set V) (Y : Ω → V → α) :=
  ∀ x y A, agree A (Y x) (Y y) → agree (cl A) (Y x) (Y y)

def tag (C : I → Set V) (Y : I → Ω → V → α) (s : I) (x : Ω) (v : V) : Option I × α :=
  (if v ∈ C s then none else some s, Y s x v)

def root (X : Ω → V → α) (x : Ω) (v : V) : Option I × α := (none,X x v)

structure Linked (X : Ω → V → α) (Y : I → Ω → V → α) (C : I → Set V) : Prop where
  share : ∀ s x j, j ∈ C s → Y s x j = X x j

variable {X : Ω → V → α} {Y : I → Ω → V → α} {C : I → Set V}

theorem all_obey (h : Linked X Y C) {cl : Set V → Set V}
    (closed : ∀ A s, A ⊆ C s → cl A ⊆ C s)
    (hx : obey cl X) (hy : ∀ i, obey cl (Y i)) :
    obey cl (fun z : I × Ω => tag C Y z.1 z.2) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ A ha
  change agree A (tag C Y s x) (tag C Y t y) at ha
  by_cases eq : s = t
  · subst t
    have same := hy s x y A (fun j hj => congrArg Prod.snd (ha j hj))
    exact fun j hj => Prod.ext rfl (same j hj)
  have both : ∀ j ∈ A, j ∈ C s ∧ j ∈ C t := by
    intro j hj
    have step := congrArg Prod.fst (ha j hj)
    by_cases a : j ∈ C s <;> by_cases b : j ∈ C t <;> simp_all only
      [tag,if_false,if_true,Option.some.injEq,reduceCtorEq,and_self]
  have a := closed A s (fun _ hj => (both _ hj).1)
  have b := closed A t (fun _ hj => (both _ hj).2)
  have hs := hx x y A (by
    intro j hj
    rw [← h.share s x j (both j hj).1,← h.share t y j (both j hj).2]
    exact congrArg Prod.snd (ha j hj))
  intro j hj
  change tag C Y s x j = tag C Y t y j
  simp only [tag,a hj,b hj,if_true,h.share s x j (a hj),h.share t y j (b hj), hs j hj]

theorem relevant (h : Linked X Y C) (s : I) (x y : Ω) (A : Set V) :
    agree A (tag C Y s y) (root X x) ↔ A ⊆ C s ∧ agree A (Y s y) (Y s x) := by
  constructor
  · intro p
    have cover : A ⊆ C s := by
      intro j hj
      by_contra miss
      have e := congrArg Prod.fst (p j hj)
      simp [tag,root,miss] at e
    refine ⟨cover,fun j hj => ?_⟩
    rw [h.share s x j (cover hj)]
    exact congrArg Prod.snd (p j hj)
  · rintro ⟨cover,q⟩ j hj
    simp only [tag,root,cover hj,if_true,q j hj,h.share s x j (cover hj)]

def word (B : Set V) (v : V → α) := fun j : B => v j.val

def values [Fintype Ω] (Z : Ω → V → α) (A B : Set V) (u : V → α) :=
  (univ.filter fun y => agree A (Z y) u).image (fun y => word B (Z y))

variable [Fintype Ω]

theorem raw (Z : Ω → V → α) (A B : Set V) (u : V → α) :
    values Z A B u = choices (fun y => word A (Z y)) (fun y => word B (Z y)) (word A u) := by
  unfold values choices block
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun p => funext (fun j => p j.val j.property), fun e j hj => congrFun e ⟨j,hj⟩⟩

theorem exact_contact (h : Linked X Y C) (s : I) (x : Ω) (A B : Set V) :
    (values (tag C Y s) A B (root X x)).card =
      if A ⊆ C s then (values (Y s) A B (Y s x)).card else 0 := by
  by_cases hs : A ⊆ C s
  · let embed := fun (w : B → α) (j : B) => (if j.val ∈ C s then none else some s,w j)
    have inj : Function.Injective embed := fun _ _ e =>
      funext fun j => congrArg Prod.snd (congrFun e j)
    have eq : values (tag C Y s) A B (root X x) = (values (Y s) A B (Y s x)).image embed := by
      unfold values
      rw [image_image]
      have fil : (univ.filter fun y => agree A (tag C Y s y) (root X x)) =
          univ.filter fun y => agree A (Y s y) (Y s x) := by
        ext y
        simp [relevant h,hs]
      rw [fil]
      rfl
    rw [if_pos hs,eq,card_image_of_injective _ inj]
  · simp [values,relevant h,hs]

variable [Fintype I]
theorem union_bounds (h : Linked X Y C) (x : Ω) (A B : Set V) :
    let b := fun s => if A ⊆ C s then (values (Y s) A B (Y s x)).card else 0
    let D := (univ.biUnion fun s => values (tag C Y s) A B (root X x)).card
    (∀ s, b s ≤ D) ∧ D ≤ ∑ s, b s := by
  dsimp only
  simp_rw [← exact_contact h]
  refine ⟨fun s => card_le_card ?_,card_biUnion_le⟩
  exact fun _ hx => mem_biUnion.mpr ⟨s,mem_univ _,hx⟩

end Deviation.Contact
