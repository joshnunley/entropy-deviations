import FiberPower

/-! A table with prescribed multiplicities for every proper closed set,
including its actual origin fibers. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation.Pieces
variable {I : Type} [PartialOrder I] [OrderTop I]

abbrev Table (m : I → ℕ) := Option (Σ i, Fin (m i))

def zeroOn (m : I → ℕ) : Table m → I
  | none => ⊤
  | some z => z.1

def label (m : I → ℕ) (i : I) (x : Table m) :=
  if i ≤ zeroOn m x then none else x

theorem agree {m : I → ℕ} (i : I) (x y : Table m) :
    label m i x = label m i y ↔ x = y ∨ (i ≤ zeroOn m x ∧ i ≤ zeroOn m y) := by
  by_cases h : x = y
  · simp [h]
  have hx : x = none → i ≤ zeroOn m x := by intro a; simp [a,zeroOn]
  have hy : y = none → i ≤ zeroOn m y := by intro a; simp [a,zeroOn]
  unfold label
  split <;> split
  · simp_all
  · rename_i _ hn
    exact iff_of_false (fun e => hn (hy e.symm)) (by simp [h,hn])
  · rename_i hn _
    exact iff_of_false (fun e => hn (hx e)) (by simp [h,hn])
  · rename_i hn _
    simp [hn,h]

theorem generated {m : I → ℕ} {V : Type} (G : V → I) (A : Finset V) (i : I)
    (gen : ∀ j, i ≤ j ↔ ∀ v ∈ A, G v ≤ j) (x y : Table m) :
    label m i x = label m i y ↔ ∀ v ∈ A, label m (G v) x = label m (G v) y := by
  by_cases h : x = y
  · simp [h]
  simp only [agree, h, false_or, gen]
  exact ⟨fun h' v hv => ⟨h'.1 v hv,h'.2 v hv⟩,fun h' =>
    ⟨fun v hv => (h' v hv).1, fun v hv => (h' v hv).2⟩⟩

theorem scheme [OrderBot I] {m : I → ℕ} (ht : m ⊤ = 0) : Scheme (label m) := by
  have top (x : Table m) : label m ⊤ x = x := by
    cases x with
    | none => simp [label]
    | some z =>
      obtain ⟨j,k⟩ := z
      have ne : ¬ ⊤ ≤ j := by
        intro e
        exact (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)) ((congrArg m (top_unique e)).trans ht)
      simp [label,zeroOn,ne]
  constructor
  · intro x y
    exact (agree _ _ _).mpr (.inr ⟨bot_le,bot_le⟩)
  · intro x y h
    rwa [top,top] at h
  · intro i j hij x y h
    rw [agree] at h ⊢
    exact h.imp_right fun a => ⟨hij.trans a.1,hij.trans a.2⟩

variable [Fintype I]

theorem formula (m : I → ℕ) (i : I) :
    fiber (label m i) none = 1 + ∑ j, if i ≤ j then m j else 0 := by
  have eq (f : Table m → Prop) [DecidablePred f] :
      (univ.filter f).card = ∑ x, if f x then 1 else 0 := by
    rw [← sum_filter]; simp
  unfold fiber
  rw [eq,Fintype.sum_option,Fintype.sum_sigma]
  simp only [ite_true]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i ≤ j <;> simp [label,zeroOn,h]

def copies (d : I → ℝ) (j : I) : ℕ := if j = ⊤ then 0 else ⌊exp (d ⊤ - d j)⌋₊

theorem counts {d : I → ℝ} (h : Monotone d) (i : I) :
    let b := (fiber (label (copies d) i) none : ℝ)
    exp (d ⊤ - d i) ≤ b ∧ b ≤ ((Fintype.card I:ℝ)+1)*exp (d ⊤ - d i) := by
  let z := exp (d ⊤ - d i)
  have hz : 1 ≤ z := one_le_exp_iff.mpr (sub_nonneg.mpr (h le_top))
  dsimp only
  rw [formula,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  constructor
  · have s := single_le_sum (s:=univ)
      (f:=fun j => ((if i ≤ j then copies d j else 0 : ℕ) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
    by_cases e : i = ⊤
    · simp [e]
    · rw [if_pos le_rfl,copies,if_neg e] at s
      linarith [Nat.lt_floor_add_one (exp (d ⊤ - d i))]
  · have b : ∀ j ∈ univ, ((if i ≤ j then copies d j else 0 : ℕ):ℝ) ≤ z := by
      intro j _
      split
      · rename_i hj
        unfold copies
        split
        · simp; linarith
        · exact le_trans (Nat.floor_le (exp_pos _).le) (exp_le_exp.mpr (sub_le_sub_left (h hj) _))
      · simp; linarith
    have st := sum_le_card_nsmul _ _ _ b
    rw [card_univ,nsmul_eq_mul] at st
    unfold z at st hz
    linarith

end Deviation.Pieces
