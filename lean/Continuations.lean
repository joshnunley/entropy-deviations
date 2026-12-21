import FiberPower

/-! Distinct projected continuations. A weight on a pair (key, value)
is distributed over all its completions without changing either marginal. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation
variable {Ω α β : Type} [Fintype Ω]

def keys (f : Ω → α) := univ.image f
def block (f : Ω → α) (a : α) := univ.filter fun x => f x = a
def choices (f : Ω → α) (g : Ω → β) (a : α) := (block f a).image g
def degree (f : Ω → α) (g : Ω → β) (a : α) := (choices f g a).card
def both (f : Ω → α) (g : Ω → β) (x : Ω) := (f x,g x)

theorem key_mem (f : Ω → α) (x : Ω) : f x ∈ keys f := mem_image_of_mem _ (mem_univ x)

theorem degree_pos {f : Ω → α} (g : Ω → β) {a : α} (ha : a ∈ keys f) :
    0 < degree f g a := by
  obtain ⟨x,h,rfl⟩ := mem_image.mp ha
  exact card_pos.mpr ⟨g x,mem_image_of_mem g (mem_filter.mpr ⟨h,rfl⟩)⟩

theorem block_sum (f : Ω → α) (p : Ω → ℝ) :
    (∑ a ∈ keys f, ∑ x ∈ block f a, p x) = ∑ x, p x :=
  sum_fiberwise_of_maps_to (g:=f) (fun x _ => key_mem f x) p

theorem mass_block (p : Ω → ℝ) (f : Ω → α) (x : Ω) :
    mass p f x = ∑ y ∈ block f (f x), p y := by
  unfold mass block
  rw [sum_filter]

theorem shared_total (f : Ω → α) (w : α → ℝ) (x : Ω) :
    mass (fun y => w (f y) / fiber f y) f x = w (f x) := by
  have pos : 0 < (fiber f x:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  rw [mass_block]
  calc
    _ = ∑ _y ∈ block f (f x), w (f x) / fiber f x := by
      refine sum_congr rfl fun y h => ?_
      have e := (mem_filter.mp h).2
      simp only [fiber,e]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      change (fiber f x:ℝ) * (w (f x) / fiber f x) = w (f x)
      rw [mul_div_cancel₀ _ pos.ne']

def supply (f : Ω → α) (g : Ω → β) (w : α → ℝ) (x : Ω) :=
  (w (f x) / degree f g (f x)) / fiber (both f g) x

theorem supply_pair (f : Ω → α) (g : Ω → β) (w : α → ℝ) (x : Ω) :
    mass (supply f g w) (both f g) x = w (f x) / degree f g (f x) :=
  shared_total (both f g) (fun z => w z.1 / degree f g z.1) x

theorem supply_key (f : Ω → α) (g : Ω → β) (w : α → ℝ) (x : Ω) :
    mass (supply f g w) f x = w (f x) := by
  have pos : 0 < (degree f g (f x):ℝ) := Nat.cast_pos.mpr (degree_pos g (key_mem f x))
  rw [mass_block, ← sum_fiberwise_of_maps_to (g:=g) (t:=choices f g (f x))
    (fun y hy => mem_image_of_mem g hy)]
  calc
    _ = ∑ _ ∈ choices f g (f x), w (f x) / degree f g (f x) := by
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      have eq := (mem_filter.mp hy).2
      have same : (block f (f x)).filter (fun z => g z = g y) = block (both f g) (both f g y) := by
        ext z
        simp [block,both,eq]
      rw [same, ← mass_block, supply_pair,eq]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      change (degree f g (f x):ℝ) * (w (f x) / degree f g (f x)) = w (f x)
      rw [mul_div_cancel₀ _ pos.ne']

theorem fiber_pos (f : Ω → α) (x : Ω) : 0 < fiber f x :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem supply_pos (f : Ω → α) (g : Ω → β) {w : α → ℝ} (hw : ∀ a ∈ keys f, 0 < w a)
    (x : Ω) : 0 < supply f g w x := by
  have k : 0 < fiber (both f g) x := fiber_pos _ _
  exact div_pos (div_pos (hw _ (key_mem _ _)) (Nat.cast_pos.mpr
    (degree_pos g (key_mem f x)))) (Nat.cast_pos.mpr k)

theorem supply_law (f : Ω → α) (g : Ω → β) {w : α → ℝ} (hw : ∀ a ∈ keys f, 0 ≤ w a)
    (total : ∑ a ∈ keys f, w a = 1) : Law (supply f g w) := by
  refine ⟨fun x => div_nonneg (div_nonneg (hw _ (key_mem _ x)) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _),?_⟩
  rw [← block_sum f,← total]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  rw [← mass_block, supply_key]

end Deviation
