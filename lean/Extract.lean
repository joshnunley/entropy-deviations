import Coupled
import Statistics

/-! From a table to a joint law. Each query contributes one further row,
drawn conditionally independently of the others given the root, whose
conditional entropy attains the logarithm of the degree. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ENNReal
open Finset Real
namespace Deviation

/-! ### Conditionally independent rows -/

section kernels
variable {Ω β K : Type} [Fintype Ω] [Fintype K]

/-- The law `p` conditioned on the key of `x`. -/
def kernel (p : Ω → ℝ) (f : Ω → β) (x y : Ω) : ℝ := if f y = f x then p y / mass p f x else 0

theorem mass_same (p : Ω → ℝ) {f : Ω → β} {x y : Ω} (h : f x = f y) : mass p f x = mass p f y := by
  unfold mass
  rw [h]

theorem kernel_nonneg {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (f : Ω → β) (x y : Ω) :
    0 ≤ kernel p f x y := by
  unfold kernel
  split
  · exact div_nonneg (hp y) ((hp x).trans (mass_ge hp f x))
  · exact le_rfl

theorem kernel_total {p : Ω → ℝ} {f : Ω → β} {x : Ω} (h : mass p f x ≠ 0) :
    ∑ y, kernel p f x y = 1 := by
  have e : ∑ y, kernel p f x y = (∑ y, if f y = f x then p y else 0) / mass p f x := by
    rw [sum_div]
    refine sum_congr rfl fun y _ => ?_
    unfold kernel
    split <;> simp
  rw [e]
  exact div_self h

theorem kernel_mean {p q : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) {f : Ω → β}
    (same : ∀ x, mass p f x = mass q f x) (φ : Ω → ℝ) :
    ∑ x, q x * ∑ y, kernel p f x y * φ y = ∑ y, p y * φ y := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have e : ∀ x, q x * (kernel p f x y * φ y) =
      (if f x = f y then q x else 0) * (p y / mass p f y * φ y) := by
    intro x
    unfold kernel
    by_cases h : f x = f y
    · rw [if_pos h, if_pos h.symm, mass_same p h]
    · rw [if_neg h, if_neg fun e => h e.symm]
      ring
  simp only [e]
  rw [← sum_mul]
  change mass q f y * _ = _
  rw [← same y]
  rcases (hp y).eq_or_lt with z | z
  · rw [← z]
    ring
  · have : mass p f y ≠ 0 := (z.trans_le (mass_ge hp f y)).ne'
    field_simp

theorem pi_total (g : K → Ω → ℝ) : ∑ y : K → Ω, ∏ k, g k (y k) = ∏ k, ∑ y, g k y := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- Averages of one coordinate of a product of probability vectors. -/
theorem pi_mean {g : K → Ω → ℝ} (one : ∀ k, ∑ y, g k y = 1) (k : K) (φ : Ω → ℝ) :
    ∑ y : K → Ω, (∏ j, g j (y j)) * φ (y k) = ∑ y, g k y * φ y := by
  have e (y : K → Ω) : (∏ j, g j (y j)) * φ (y k) =
      ∏ j, g j (y j) * if j = k then φ (y j) else 1 := by
    rw [prod_mul_distrib, prod_ite_eq' univ k, if_pos (mem_univ k)]
  simp only [e]
  rw [pi_total fun j y => g j y * if j = k then φ y else 1,
    prod_eq_single k (fun j _ h => by simp [h, one j]) fun h => absurd (mem_univ k) h]
  simp

/-- The joint law of a root and conditionally independent further rows. -/
def join (q : Ω → ℝ) (p : K → Ω → ℝ) (f : K → Ω → β) (z : Ω × (K → Ω)) : ℝ :=
  q z.1 * ∏ k, kernel (p k) (f k) z.1 (z.2 k)

variable {q : Ω → ℝ} {p : K → Ω → ℝ} {f : K → Ω → β}

theorem join_root (hq : ∀ x, 0 ≤ q x) (same : ∀ k x, mass (p k) (f k) x = mass q (f k) x)
    (φ : Ω → ℝ) : ∑ z, join q p f z * φ z.1 = ∑ x, q x * φ x := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [join]
  rw [← sum_mul, ← mul_sum, pi_total fun k y => kernel (p k) (f k) x y]
  rcases (hq x).eq_or_lt with z | z
  · rw [← z]
    ring
  · rw [prod_eq_one fun k _ => kernel_total ?_, mul_one]
    rw [same]
    exact (z.trans_le (mass_ge hq (f k) x)).ne'

theorem join_row (hq : ∀ x, 0 ≤ q x) (hp : ∀ k x, 0 ≤ p k x)
    (same : ∀ k x, mass (p k) (f k) x = mass q (f k) x) (k : K) (φ : Ω → ℝ) :
    ∑ z, join q p f z * φ (z.2 k) = ∑ x, p k x * φ x := by
  rw [Fintype.sum_prod_type, ← kernel_mean (hp k) (same k) φ]
  refine sum_congr rfl fun x _ => ?_
  simp only [join, mul_assoc]
  rw [← mul_sum]
  rcases (hq x).eq_or_lt with z | z
  · rw [← z, zero_mul, zero_mul]
  · rw [pi_mean (g := fun k y => kernel (p k) (f k) x y) fun j => kernel_total ?_]
    rw [same]
    exact (z.trans_le (mass_ge hq (f j) x)).ne'

theorem join_law (hq : Law q) (hp : ∀ k x, 0 ≤ p k x)
    (same : ∀ k x, mass (p k) (f k) x = mass q (f k) x) : Law (join q p f) := by
  refine ⟨fun z => mul_nonneg (hq.nonneg _) (prod_nonneg fun k _ => kernel_nonneg (hp k) _ _ _), ?_⟩
  have := join_root hq.nonneg same fun _ => 1
  simpa [hq.total] using this

theorem join_contact {z : Ω × (K → Ω)} (h : join q p f z ≠ 0) (k : K) : f k (z.2 k) = f k z.1 := by
  by_contra n
  refine h ?_
  rw [join, prod_eq_zero (mem_univ k) (if_neg n), mul_zero]

/-- Equal marginals on a key agree on every coarser key. -/
theorem mass_coarse {γ : Type} {r s : Ω → ℝ} {g : Ω → β} {h : Ω → γ}
    (e : ∀ x, mass r g x = mass s g x) (ref : Refines g h) (x : Ω) :
    mass r h x = mass s h x := by
  let v : β → ℝ := fun a => if ∃ y, g y = a ∧ h y = h x then 1 else 0
  have t (w : Ω → ℝ) : mass w h x = expect w fun y => v (g y) := by
    refine sum_congr rfl fun y _ => ?_
    by_cases c : h y = h x
    · have : ∃ u, g u = g y ∧ h u = h x := ⟨y, rfl, c⟩
      simp only [v]
      rw [if_pos c, if_pos this, mul_one]
    · have : ¬∃ u, g u = g y ∧ h u = h x := fun ⟨u, a, b⟩ => c ((ref a.symm).trans b)
      simp only [v]
      rw [if_neg c, if_neg this, mul_zero]
  rw [t, t]
  exact same_key_mean g v e

end kernels

variable {V : Type} [Fintype V] {S : Schema V} {K : Type} [Fintype K]

/-- The row with index `s` in a family. -/
def pick {Ω : Type} (z : Ω × (K → Ω)) : Option K → Ω
  | none => z.1
  | some k => z.2 k

theorem agree_pick {Ω α : Type} (row : Ω → V → α) (x y : Ω × (K → Ω)) (s : Option K)
    (B : Finset V) : Agree (strip s B) (fun c : Option K × V => row (pick x c.1) c.2)
      (fun c => row (pick y c.1) c.2) ↔ Agree B (row (pick x s)) (row (pick y s)) :=
  agree_strip

/-- All families of rows of one table. -/
def Model.many (M : Model S) (K : Type) [Fintype K] : Model (rowwise S K) where
  Ω := M.Ω × (K → M.Ω)
  α := M.α
  fin := inferInstance
  row z c := M.row (pick z c.1) c.2
  distinct x y e := Prod.ext (M.distinct (funext fun v => congrFun e (none, v)))
    (funext fun k => M.distinct (funext fun v => congrFun e (some k, v)))
  obeys := by
    rintro _ ⟨s, d, hd, rfl⟩ x y a
    exact (agree_pick M.row x y s d.2).mpr (M.obeys d hd _ _ ((agree_pick M.row x y s d.1).mp a))
  p := uniform _
  law := uniform_law _
  pos := uniform_pos

theorem many_entropy (M : Model S) {w : M.Ω × (K → M.Ω) → ℝ} {r : M.Ω → ℝ} {s : Option K}
    (h : ∀ φ : M.Ω → ℝ, ∑ z, w z * φ (pick z s) = ∑ x, r x * φ x) (B : Finset V) :
    entropy w ((M.many K).key (strip s B)) = entropy r (M.key B) := by
  have a : entropy w ((M.many K).key (strip s B)) = entropy w fun z => M.key B (pick z s) := by
    refine entropy_partition (fun x y => ?_) w
    exact ((M.many K).key_eq).trans ((agree_pick M.row x y s B).trans M.key_eq.symm)
  rw [a]
  refine entropy_congr fun b => ?_
  unfold pr
  rw [sum_filter, sum_filter]
  refine Eq.trans (sum_congr rfl fun x _ => ?_)
    ((h fun x => if M.key B x = b then 1 else 0).trans (sum_congr rfl fun x _ => ?_))
  · by_cases c : M.key B (pick x s) = b <;> simp [c]
  · by_cases c : M.key B x = b <;> simp [c]

/-- A root law and laws of further rows with prescribed common marginals
have a joint law with literal equality on the closures. -/
theorem couple (M : Model S) {q : M.Ω → ℝ} (hq : Law q) (A : K → Finset V) (p : K → M.Ω → ℝ)
    (hp : ∀ k, Law (p k)) (same : ∀ k x, mass (p k) (M.key (A k)) x = mass q (M.key (A k)) x) :
    ∃ N : Model (rowwise S K), Meets (fun k => cl S (A k)) N ∧
      (∀ B, N.H (strip none B) = entropy q (M.key B)) ∧
      (∀ k B, N.H (strip (some k) B) = entropy (p k) (M.key B)) ∧
      ∀ X, N.H X ≤ (1 + Fintype.card K) * log (Fintype.card M.Ω) := by
  let w := join q p fun k => M.key (A k)
  have hw : Law w := join_law hq (fun k => (hp k).nonneg) same
  refine ⟨(M.many K).reweight w hw, ?_, fun B => ?_, fun k B => ?_, fun X => ?_⟩
  · rintro (_ | k) v hv z
    · rfl
    · have c := join_contact (q := q) (p := p) (f := fun k => M.key (A k)) (z := z.1)
        (ne_of_gt z.2) k
      exact M.obeys.agree_cl (M.key_eq.mp c) v hv
  · exact ((M.many K).reweight_H w hw _).trans
      (many_entropy M (s := none) (join_root hq.nonneg same) B)
  · exact ((M.many K).reweight_H w hw _).trans
      (many_entropy M (s := some k) (join_row hq.nonneg (fun k => (hp k).nonneg) same k) B)
  · refine ((M.many K).reweight_H w hw X).trans_le ((entropy_le_card hw _).trans (le_of_eq ?_))
    have e : Fintype.card (M.Ω × (K → M.Ω)) =
        Fintype.card M.Ω * Fintype.card M.Ω ^ Fintype.card K := by
      rw [Fintype.card_prod, Fintype.card_fun]
    have pos : (Fintype.card M.Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    change log ((Fintype.card (M.Ω × (K → M.Ω)) : ℕ) : ℝ) = _
    rw [e, Nat.cast_mul, Nat.cast_pow, Real.log_mul pos (pow_ne_zero _ pos), Real.log_pow]
    ring

/-! ### Queries -/

/-- A local query: distinct values on `val` above the key on `key`. -/
structure Local (V : Type) where
  key : Finset V
  val : Finset V

/-- A global query with its order. -/
structure Global (V : Type) where
  key : Finset V
  val : Finset V
  order : ℝ≥0∞
  pos : order ≠ 0

namespace Model
variable (M : Model S)

/-- `log d_{A,B}(x_A)`. -/
def degLog (A B : Finset V) (x : M.Ω) : ℝ := localLog (M.key A) (M.key B) x

/-- `D_{A,B,p}`. -/
def stat (A B : Finset V) (p : ℝ≥0∞) : ℝ := orderStat (M.key A) (M.key B) p

theorem stat_pos (A B : Finset V) (p : ℝ≥0∞) : 0 < M.stat A B p := orderStat_pos _ _ _

theorem gap_union (q : M.Ω → ℝ) (A B : Finset V) :
    entropy q (M.key (A ∪ B)) - entropy q (M.key A) = gap q (M.key A) (M.key B) := by
  rw [gap]
  congr 1
  refine entropy_partition (fun x y => ?_) q
  rw [both, both, Prod.mk.injEq, M.key_eq, M.key_eq, M.key_eq]
  exact ⟨fun h => ⟨h.mono subset_union_left, h.mono subset_union_right⟩,
    fun h v hv => (mem_union.mp hv).elim (h.1 v) (h.2 v)⟩

end Model

/-- One row for each designated query: contact on the closed key of a local
query, and only on the closure of the empty set for a global one. -/
def queryContact {P Q : Type} (S : Schema V) (l : P → Local V) : P ⊕ Q → Finset V :=
  Sum.elim (fun i => cl S (l i).key) fun _ => cl S ∅

/-- Extraction from a table with an arbitrary root law. -/
theorem extract (M : Model S) {q : M.Ω → ℝ} (hq : Law q) {P Q : Type} [Fintype P] [Fintype Q]
    (l : P → Local V) (g : Q → Global V) :
    ∃ N : Model (rowwise S (P ⊕ Q)), Meets (queryContact S l) N ∧
      N.H (strip none univ) = entropy q id ∧
      (∀ i, localRate (queryContact S l) N.H (l i).key (l i).val =
        expect q (M.degLog (l i).key (l i).val)) ∧
      (∀ A B, localRate (queryContact S l) N.H A B ≤ expect q (M.degLog A B)) ∧
      (∀ j, globalRate N.H (g j).key (g j).val (g j).order =
        log (M.stat (g j).key (g j).val (g j).order)) ∧
      (∀ A B p, p ≠ 0 → globalRate N.H A B p ≤ log (M.stat A B p)) ∧
      ∀ X, N.H X ≤ (1 + Fintype.card (P ⊕ Q)) * log (Fintype.card M.Ω) := by
  choose a la sa ea using fun i => local_attained (M.key (l i).key) (M.key (l i).val) hq
  choose b lb eb using fun j => stat_attained (M.key (g j).key) (M.key (g j).val) (g j).pos
  let A : P ⊕ Q → Finset V := Sum.elim (fun i => (l i).key) fun _ => ∅
  let p : P ⊕ Q → M.Ω → ℝ := Sum.elim a b
  have hp : ∀ k, Law (p k) := by
    rintro (i | j)
    · exact la i
    · exact lb j
  have same : ∀ k x, mass (p k) (M.key (A k)) x = mass q (M.key (A k)) x := by
    rintro (i | j) x
    · exact sa i x
    · have one {r : M.Ω → ℝ} (hr : Law r) : mass r (M.key ∅) x = 1 :=
        (sum_congr rfl fun y _ => if_pos (M.key_empty y x)).trans hr.total
      exact (one (lb j)).trans (one hq).symm
  have con : (fun k => cl S (A k)) = queryContact S l := by
    funext k
    rcases k with i | j <;> rfl
  obtain ⟨N, m, root, rows, big⟩ := couple M hq A p hp same
  rw [con] at m
  let r : Option (P ⊕ Q) → M.Ω → ℝ := fun s => s.elim q p
  have hr : ∀ s, Law (r s) := by
    rintro (_ | k)
    · exact hq
    · exact hp k
  have H (s : Option (P ⊕ Q)) (B : Finset V) : N.H (strip s B) = entropy (r s) (M.key B) := by
    rcases s with _ | k
    · exact root B
    · exact rows k B
  have G (s : Option (P ⊕ Q)) (A B : Finset V) :
      rowGap N.H s A B = gap (r s) (M.key A) (M.key B) := by
    rw [rowGap, H, H, M.gap_union]
  have loc (A B : Finset V) :
      localRate (queryContact S l) N.H A B ≤ expect q (M.degLog A B) := by
    refine sup'_le _ _ fun s hs => ?_
    have sub : A ⊆ contact (queryContact S l) s := (mem_filter.mp hs).2
    rw [G]
    refine (gap_le _ _ (hr s)).trans_eq ?_
    refine same_key_mean (M.key A) (fun z => log (degree (M.key A) (M.key B) z)) fun x => ?_
    rcases s with _ | k
    · rfl
    · refine mass_coarse (same k) (fun x y e => M.key_eq.mpr ?_) x
      rw [← con] at sub
      exact (M.obeys.agree_cl (M.key_eq.mp e)).mono sub
  have glo (A B : Finset V) (o : ℝ≥0∞) (ho : o ≠ 0) :
      globalRate N.H A B o ≤ log (M.stat A B o) := by
    refine sup'_le _ _ fun s _ => ?_
    rw [G, H]
    exact stat_bound _ _ ho (hr s)
  refine ⟨N, m, ?_, fun i => le_antisymm (loc _ _) ?_, loc, fun j => le_antisymm
    (glo _ _ _ (g j).pos) ?_, glo, big⟩
  · rw [root]
    exact entropy_partition (fun x y => ⟨fun e => M.key_univ e, fun e => congrArg _ e⟩) q
  · refine (ea i).symm.trans_le ?_
    have mem : some (Sum.inl i) ∈ suppliers (queryContact (Q := Q) S l) (l i).key :=
      mem_filter.mpr ⟨mem_univ _, subset_cl S _⟩
    refine (G (some (Sum.inl i)) _ _).symm.trans_le ?_
    exact le_sup' (fun s => rowGap N.H s (l i).key (l i).val) mem
  · refine (eb j).symm.trans_le ?_
    have e : gap (b j) (M.key (g j).key) (M.key (g j).val) +
        ((g j).order⁻¹).toReal * entropy (b j) (M.key (g j).key) =
        rowGap N.H (some (Sum.inr j)) (g j).key (g j).val +
          ((g j).order⁻¹).toReal * N.H (strip (some (Sum.inr j)) (g j).key) := by
      rw [G, H]
      rfl
    rw [e]
    exact le_sup' (fun s => rowGap N.H s (g j).key (g j).val +
      ((g j).order⁻¹).toReal * N.H (strip s (g j).key)) (mem_univ (some (Sum.inr j)))

end Deviation
