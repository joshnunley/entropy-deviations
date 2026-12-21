import Profiles

/-! A bounded-error joint realization, with no limiting argument. Pair
the constructed row with every row of an arbitrary regular table. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation.Pieces
variable {I : Type} [PartialOrder I] [OrderTop I] [Fintype I]

theorem log_counts {d : I → ℝ} (h : Monotone d) (i : I) :
    let b := log (fiber (label (copies d) i) none)
    d ⊤ - d i ≤ b ∧ b ≤ d ⊤ - d i + log ((Fintype.card I:ℝ)+1) := by
  obtain ⟨hl,hu⟩ := counts h i
  refine ⟨by simpa using Real.log_le_log (exp_pos _) hl, ?_⟩
  have up := Real.log_le_log ((exp_pos _).trans_le hl) hu
  rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp, add_comm] at up
  exact up

variable [OrderBot I]

theorem bottom_size (m : I → ℕ) :
    fiber (label m ⊥) none = Fintype.card (Table m) := by
  simp [fiber,label]

theorem origin_loss {d : I → ℝ} (h : Monotone d) (hb : d ⊥ = 0) (i : I) :
    |loss (uniform (Table (copies d))) (label (copies d) i) none - d i| ≤
      log ((Fintype.card I:ℝ)+1) := by
  obtain ⟨x,y⟩ := log_counts h i
  obtain ⟨z,w⟩ := log_counts h ⊥
  rw [hb,bottom_size] at z w
  have hl := fiber_log (label (copies d) i) none
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {Ω α β γ : Type} [Fintype Ω] [Fintype β]

omit [OrderBot I] [OrderTop I] [Fintype I] [PartialOrder I] in
theorem product_loss (f : Ω → α) (g : β → γ) (x : Ω) (y : β) :
    loss (uniform (Ω × β)) (fun z => (f z.1,g z.2)) (x,y) =
      loss (uniform Ω) f x + loss (uniform β) g y := by
  have hn : Nonempty Ω := ⟨x⟩
  have hn' : Nonempty β := ⟨y⟩
  have eq : mass (uniform (Ω × β)) (fun z => (f z.1,g z.2)) (x,y) =
      mass (uniform Ω) f x * mass (uniform β) g y := by
    unfold mass uniform
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases he : f u = f x <;> by_cases h' : g v = g y <;>
      simp [he,h',Fintype.card_prod, mul_comm]
  rw [loss,eq,Real.log_mul (mass_pos uniform_pos _ _).ne' (mass_pos uniform_pos _ _).ne',
    neg_add, loss,loss]

omit [Fintype I] [Fintype Ω] in
theorem pair_scheme {key : I → Ω → α} (sch : Scheme key) (d : I → ℝ) :
    Scheme (fun i (z : Ω × Table (copies d)) => (key i z.1,label (copies d) i z.2)) := by
  have t := scheme (m := copies d) (by simp [copies])
  constructor
  · exact fun x y => Prod.ext (sch.bottom _ _) (t.bottom _ _)
  · exact fun x y e => Prod.ext (sch.top (congrArg Prod.fst e)) (t.top (congrArg Prod.snd e))
  · exact fun _ _ le _ _ e => Prod.ext (sch.nested le (congrArg Prod.fst e))
      (t.nested le (congrArg Prod.snd e))

theorem pair_loss {key : I → Ω → α} {a d : I → ℝ}
    (regular : ∀ i x, loss (uniform Ω) (key i) x = a i)
    (h : Monotone d) (hb : d ⊥ = 0) (i : I) (x : Ω) :
    |loss (uniform (Ω × Table (copies d))) (fun z => (key i z.1,label (copies d) i z.2))
        (x,none) - (a i + d i)| ≤ log ((Fintype.card I:ℝ)+1) := by
  rw [product_loss,regular, add_sub_add_left_eq_sub]
  exact origin_loss h hb i

theorem event_size [Nonempty Ω] {d : I → ℝ} (h : Monotone d) (hb : d ⊥ = 0) :
    let E : Finset (Ω × Table (copies d)) := univ.image fun x => (x,none)
    d ⊤ ≤ -log (∑ z ∈ E, uniform (Ω × Table (copies d)) z) ∧
      -log (∑ z ∈ E, uniform (Ω × Table (copies d)) z) ≤ d ⊤ + log ((Fintype.card I:ℝ)+1) := by
  have eq : Function.Injective (fun x : Ω => (x,(none : Table (copies d)))) :=
    fun _ _ e => congrArg Prod.fst e
  dsimp only
  unfold uniform
  rw [sum_const, card_image_of_injective _ eq,card_univ,nsmul_eq_mul,Fintype.card_prod,
    Nat.cast_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,
    Real.log_inv, neg_neg]
  simpa only [bottom_size,hb,sub_zero] using log_counts h ⊥

end Deviation.Pieces
