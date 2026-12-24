import Moment
import Mixture
import Curves
import Examples
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Individual rows near an entropy optimum: the negative part and the mean
absolute value of an affine form, a tail bound from a polytope of entropy
constraints, and equality at the optimum. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real Filter Topology
namespace Deviation

/-! ### Consequences of the moment bound -/

section law
variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {c : ℝ}

theorem quadratic_exp (u : ℝ) : 1 + u + (max 0 u) ^ 2 / 2 ≤ exp u := by
  rcases le_total 0 u with h | h
  · rw [max_eq_right h]
    exact Real.quadratic_le_exp_of_nonneg h
  · rw [max_eq_left h]
    linarith [Real.add_one_le_exp u]

/-- `E (Y₋)² ≤ 2 c E Y`. -/
theorem negative_square (hp : Law p) (hc : 0 < c) (y : Ω → ℝ)
    (hm : ∑ x, p x * exp (-(1 / c) * y x) ≤ 1) :
    expect p (fun x => (max 0 (-y x)) ^ 2) ≤ 2 * c * expect p y := by
  have k (x : Ω) : max 0 (-(1 / c) * y x) = (1 / c) * max 0 (-y x) := by
    rw [mul_max_of_nonneg _ _ (one_div_pos.mpr hc).le, mul_zero]
    congr 1
    ring
  have e : 1 + -(1 / c) * expect p y + (1 / c) ^ 2 / 2 * expect p (fun x => (max 0 (-y x)) ^ 2) ≤
      1 := by
    have low : ∑ x, p x * (1 + -(1 / c) * y x + (max 0 (-(1 / c) * y x)) ^ 2 / 2) ≤ 1 :=
      (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (quadratic_exp _) (hp.nonneg x)).trans hm
    refine le_trans (le_of_eq ?_) low
    simp only [k, mul_add, sum_add_distrib, mul_one, hp.total, expect, mul_sum]
    congr 1
    · congr 1
      exact sum_congr rfl fun x _ => by ring
    · exact sum_congr rfl fun x _ => by ring
  have c2 : 0 < c ^ 2 := by positivity
  have f := mul_le_mul_of_nonneg_left e c2.le
  have g : c ^ 2 * (1 + -(1 / c) * expect p y + (1 / c) ^ 2 / 2 *
      expect p (fun x => (max 0 (-y x)) ^ 2)) =
      c ^ 2 - c * expect p y + expect p (fun x => (max 0 (-y x)) ^ 2) / 2 := by
    field_simp
    ring
  rw [g] at f
  linarith

theorem mean_square (hp : Law p) (z : Ω → ℝ) : (expect p z) ^ 2 ≤ expect p fun x => z x ^ 2 := by
  have h : 0 ≤ ∑ x, p x * (z x - expect p z) ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (hp.nonneg x) (sq_nonneg _)
  have e : ∑ x, p x * (z x - expect p z) ^ 2 = expect p (fun x => z x ^ 2) - (expect p z) ^ 2 := by
    calc _ = ∑ x, (p x * z x ^ 2 - 2 * expect p z * (p x * z x) + (expect p z) ^ 2 * p x) :=
          sum_congr rfl fun x _ => by ring
      _ = expect p (fun x => z x ^ 2) - 2 * expect p z * expect p z + (expect p z) ^ 2 * 1 := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hp.total]
          rfl
      _ = _ := by ring
  linarith

/-- `E |Y| ≤ E Y + 2 √(2 c E Y)`. -/
theorem mean_abs (hp : Law p) (hc : 0 < c) (y : Ω → ℝ)
    (hm : ∑ x, p x * exp (-(1 / c) * y x) ≤ 1) :
    expect p (fun x => |y x|) ≤ expect p y + 2 * √(2 * c * expect p y) := by
  have a : expect p (fun x => |y x|) = expect p y + 2 * expect p fun x => max 0 (-y x) := by
    unfold expect
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    change p x * |y x| = p x * y x + 2 * (p x * max 0 (-y x))
    rcases le_total 0 (y x) with h | h
    · rw [abs_of_nonneg h, max_eq_left (neg_nonpos.mpr h)]
      ring
    · rw [abs_of_nonpos h, max_eq_right (neg_nonneg.mpr h)]
      ring
  rw [a]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact Real.le_sqrt_of_sq_le ((mean_square hp _).trans (negative_square hp hc y hm))

end law

/-! ### Affine inequalities on one support -/

variable {V : Type} [Fintype V] {S : Schema V}

namespace Model
variable (M : Model S)

/-- `b + F(H_Q) ≥ 0` for every reweighting `Q` of the support. -/
def Supported (a : Finset V → ℝ) (b : ℝ) : Prop :=
  ∀ q : M.Ω → ℝ, Law q → 0 ≤ b + form a fun A => entropy q (M.key A)

/-- The observed score `Y = b + F(s)`. -/
def score (a : Finset V → ℝ) (b : ℝ) (x : M.Ω) : ℝ := b + form a (M.s x)

variable {M} {a : Finset V → ℝ} {b c : ℝ}

theorem Supported.on (h : M.Supported a b) :
    ValidOn (push S a) (fun C : Flat S => M.key C.1) b := by
  intro q hq
  have e := form_push a (fun A => entropy q (M.key A)) fun A => entropy_partition (M.key_cl A) q
  change 0 ≤ b + form (push S a) (fun C : Flat S => entropy q (M.key C.1))
  rw [e]
  exact h q hq

theorem score_eq (x : M.Ω) :
    observed (push S a) (fun C : Flat S => M.key C.1) M.p b x = M.score a b x :=
  congrArg (b + ·) (form_push a (M.s x) (M.s_incr x).flat)

theorem mean_score : expect M.p (M.score a b) = b + form a M.H := by
  have h := mean_add M.p (fun _ => b) fun x => form a (M.s x)
  rw [mean_const M.law] at h
  exact h.trans (congrArg (b + ·) (M.mean_form M.p a))

/-- The moment bound at any positive number above the cost. -/
theorem support_moment (h : M.Supported a b) (hc : 0 < c) (le : cost S a ≤ c) :
    ∑ x, M.p x * exp (-(1 / c) * M.score a b x) ≤ 1 := by
  have m := Deviation.moment M.scheme M.law M.pos (cut_cost S a) h.on (one_div_pos.mpr hc).le
    (by rw [one_div, inv_mul_le_iff₀ hc, mul_one]; exact le)
  simpa only [score_eq] using m

theorem support_negative (h : M.Supported a b) (hc : 0 < c) (le : cost S a ≤ c) :
    expect M.p (fun x => (max 0 (-M.score a b x)) ^ 2) ≤ 2 * c * expect M.p (M.score a b) :=
  negative_square M.law hc _ (support_moment h hc le)

theorem support_abs (h : M.Supported a b) (hc : 0 < c) (le : cost S a ≤ c) :
    expect M.p (fun x => |M.score a b x|) ≤
      expect M.p (M.score a b) + 2 * √(2 * c * expect M.p (M.score a b)) :=
  mean_abs M.law hc _ (support_moment h hc le)

/-- Mean zero forces the score to vanish at every support point. -/
theorem support_rigid (h : M.Supported a b) (z : expect M.p (M.score a b) = 0) (x : M.Ω) :
    M.score a b x = 0 := by
  have pos : 0 < cost S a + 1 := by linarith [cost_nonneg S a]
  exact rigid M.law M.pos _ (one_div_pos.mpr pos) (support_moment h pos (by linarith)) z x

theorem support_tail (h : M.Supported a b) (hc : 0 < cost S a) (t : ℝ) :
    M.prob (fun x => M.score a b x ≤ -t) ≤ exp (-t / cost S a) := by
  refine tail M.scheme M.law M.pos (cut_cost S a) h.on hc _ fun x hx => ?_
  rw [score_eq]
  exact (mem_filter.mp hx).2

/-- A zero cost gives no exceptions. -/
theorem support_zero (h : M.Supported a b) (hc : cost S a = 0) (x : M.Ω) : 0 ≤ M.score a b x := by
  have q : Law fun y : M.Ω => if y = x then (1 : ℝ) else 0 :=
    ⟨fun y => by split <;> norm_num, by simp⟩
  have e (A : Finset V) : entropy (fun y : M.Ω => if y = x then (1 : ℝ) else 0) (M.key A) = 0 := by
    have m : Deviation.mass (fun y : M.Ω => if y = x then (1 : ℝ) else 0) (M.key A) x = 1 :=
      le_antisymm (mass_le_one q _ x) (by simpa using mass_ge q.nonneg (M.key A) x)
    simp [entropy, expect, loss, m]
  have s := h _ q
  simp only [e] at s
  have z : form a (fun _ => (0 : ℝ)) = 0 := by simp [form]
  rw [z, add_zero] at s
  exact add_nonneg s (nonneg_of_cost_zero hc M x)

end Model

/-! ### A polytope of entropy constraints -/

section polytope
variable (W : Finset (Finset V → ℝ)) (B : ℝ) (j : Finset V → ℝ) (j₀ : ℝ)

/-- An affine function of profiles. -/
def affine (h : Finset V → ℝ) : ℝ := j₀ + form j h

/-- The largest ratio `|J(v)| / (B - v_V)` over the vertices off the
optimal face, zero if there are none. -/
def steep : ℝ := (insert 0 ((W.filter fun v => v univ < B).image fun v =>
  |affine j j₀ v| / (B - v univ))).max' (insert_nonempty _ _)

theorem steep_nonneg : 0 ≤ steep W B j j₀ := le_max' _ _ (mem_insert_self _ _)

theorem halfspace_hull {u : Finset V → ℝ} {r : ℝ} (h : ∀ v ∈ W, 0 ≤ r + form u v)
    {g : Finset V → ℝ} (hg : g ∈ convexHull ℝ (W : Set (Finset V → ℝ))) : 0 ≤ r + form u g := by
  have cv : Convex ℝ {g : Finset V → ℝ | 0 ≤ r + form u g} := by
    intro x hx y hy a b ha hb hab
    have e : r + form u (a • x + b • y) = a * (r + form u x) + b * (r + form u y) := by
      rw [form_add, form_smul, form_smul]
      obtain rfl : b = 1 - a := by linarith
      ring
    change 0 ≤ r + form u (a • x + b • y)
    rw [e]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact convexHull_min (fun v hv => h v hv) cv hg

/-- The linear part of `M (B - h_V) - σ J(h)`. -/
def tiltForm (σ : ℝ) : Finset V → ℝ :=
  -(steep W B j j₀ • Pi.single univ 1) - σ • j

theorem form_tilt (σ : ℝ) (h : Finset V → ℝ) :
    form (tiltForm W B j j₀ σ) h = -(steep W B j j₀ * h univ) - σ * form j h := by
  have e : form (Pi.single univ 1 : Finset V → ℝ) h = h univ := by
    simp [form, Pi.single_apply]
  rw [← e, form, form, form, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  simp only [tiltForm, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable {W B j j₀}

/-- By convexity `M (B - h_V) ∓ J(h) ≥ 0` everywhere in the polytope. -/
theorem polytope_bound (top : ∀ v ∈ W, v univ ≤ B)
    (face : ∀ v ∈ W, v univ = B → affine j j₀ v = 0) {σ : ℝ} (hσ : |σ| ≤ 1) {h : Finset V → ℝ}
    (hh : h ∈ convexHull ℝ (W : Set (Finset V → ℝ))) :
    0 ≤ (steep W B j j₀ * B - σ * j₀) + form (tiltForm W B j j₀ σ) h := by
  refine halfspace_hull W (fun v hv => ?_) hh
  rw [form_tilt]
  have e : steep W B j j₀ * B - σ * j₀ + (-(steep W B j j₀ * v univ) - σ * form j v) =
      steep W B j j₀ * (B - v univ) - σ * affine j j₀ v := by
    unfold affine
    ring
  rw [e, sub_nonneg]
  have b : σ * affine j j₀ v ≤ |affine j j₀ v| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hσ
  rcases (top v hv).eq_or_lt with eq | lt
  · rw [face v hv eq, eq, sub_self, mul_zero, mul_zero]
  · refine b.trans ((div_le_iff₀ (sub_pos.mpr lt)).mp (le_max' _ _ (mem_insert_of_mem ?_)))
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hv, lt⟩)

variable {M : Model S}

/-- Every distribution on the table has its entropy profile in the polytope. -/
def Inside (M : Model S) (W : Finset (Finset V → ℝ)) : Prop :=
  ∀ q : M.Ω → ℝ, Law q → (fun A => entropy q (M.key A)) ∈ convexHull ℝ (W : Set (Finset V → ℝ))

theorem polytope_supported (ins : Inside M W) (top : ∀ v ∈ W, v univ ≤ B)
    (face : ∀ v ∈ W, v univ = B → affine j j₀ v = 0) {σ : ℝ} (hσ : |σ| ≤ 1) :
    M.Supported (tiltForm W B j j₀ σ) (steep W B j j₀ * B - σ * j₀) :=
  fun q hq => polytope_bound top face hσ (ins q hq)

theorem polytope_score (t : M.Table) (σ : ℝ) (x : M.Ω) :
    M.score (tiltForm W B j j₀ σ) (steep W B j j₀ * B - σ * j₀) x =
      steep W B j j₀ * (B - log (Fintype.card M.Ω)) - σ * affine j j₀ (M.s x) := by
  rw [Model.score, form_tilt, t.s_univ, affine]
  ring

/-- Deviations above `M δ` in either direction, `σ = 1` or `σ = -1`, for the
uniform law with `δ = B - log |R|`. -/
theorem polytope_tail (t : M.Table) (ins : Inside M W) (top : ∀ v ∈ W, v univ ≤ B)
    (face : ∀ v ∈ W, v univ = B → affine j j₀ v = 0) {σ : ℝ} (hσ : |σ| ≤ 1)
    (hc : 0 < cost S (tiltForm W B j j₀ σ)) (r : ℝ) :
    M.prob (fun x => steep W B j j₀ * (B - log (Fintype.card M.Ω)) + r ≤
      σ * affine j j₀ (M.s x)) ≤ exp (-r / cost S (tiltForm W B j j₀ σ)) := by
  refine le_trans (le_of_eq ?_) (Model.support_tail (polytope_supported ins top face hσ) hc r)
  unfold Model.prob
  refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
  change _ ≤ _ ↔ M.score (tiltForm W B j j₀ σ) (steep W B j j₀ * B - σ * j₀) x ≤ -r
  rw [polytope_score t]
  constructor <;> intro h <;> linarith

/-- With cost zero there are no exceptions. -/
theorem polytope_zero (t : M.Table) (ins : Inside M W) (top : ∀ v ∈ W, v univ ≤ B)
    (face : ∀ v ∈ W, v univ = B → affine j j₀ v = 0) {σ : ℝ} (hσ : |σ| ≤ 1)
    (hc : cost S (tiltForm W B j j₀ σ) = 0) (x : M.Ω) :
    σ * affine j j₀ (M.s x) ≤ steep W B j j₀ * (B - log (Fintype.card M.Ω)) := by
  have h := Model.support_zero (polytope_supported ins top face hσ) hc x
  rw [polytope_score t] at h
  linarith

/-- The optimal face of the hull is determined by the vertices on it. -/
theorem face_hull (top : ∀ v ∈ W, v univ ≤ B)
    (face : ∀ v ∈ W, v univ = B → affine j j₀ v = 0) {h : Finset V → ℝ}
    (hh : h ∈ convexHull ℝ (W : Set (Finset V → ℝ))) (hB : h univ = B) : affine j j₀ h = 0 := by
  have u := polytope_bound top face (σ := 1) (by simp) hh
  have l := polytope_bound top face (σ := -1) (by simp) hh
  rw [form_tilt, hB] at u l
  unfold affine
  linarith

/-- At the optimum every row satisfies the affine identity. -/
theorem polytope_rigid (t : M.Table) (ins : Inside M W) (top : ∀ v ∈ W, v univ ≤ B)
    (face : ∀ v ∈ W, v univ = B → affine j j₀ v = 0) (opt : log (Fintype.card M.Ω) = B)
    (x : M.Ω) : affine j j₀ (M.s x) = 0 := by
  have hV : M.H univ = B := by
    rw [← opt, ← M.mean_s, ← mean_const M.law (log (Fintype.card M.Ω))]
    exact congrArg (expect M.p) (funext fun x => t.s_univ x)
  have zero := face_hull top face (ins M.p M.law) hV
  have m : expect M.p (M.score (tiltForm W B j j₀ 1) (steep W B j j₀ * B - 1 * j₀)) = 0 := by
    rw [Model.mean_score, form_tilt, hV]
    change j₀ + form j M.H = 0 at zero
    linarith
  have r := Model.support_rigid (polytope_supported ins top face (by simp)) m x
  rw [polytope_score t, opt] at r
  linarith

end polytope

/-! ### Forced conditional entropy -/

/-- The affine function `H(B | A) - u`. -/
def condForm (A D : Finset V) : Finset V → ℝ := Pi.single (A ∪ D) 1 - Pi.single A 1

theorem form_cond (A D : Finset V) (h : Finset V → ℝ) :
    form (condForm A D) h = h (A ∪ D) - h A := by
  simp [form, condForm, sub_mul, sum_sub_distrib, Pi.single_apply]

/-- A constant conditional loss makes the values above a key equally likely
and counts them. -/
theorem constant_loss {Ω α β : Type} [Fintype Ω] {p : Ω → ℝ} (pp : ∀ x, 0 < p x) {f : Ω → α}
    {g : Ω → β} {u : ℝ} (h : ∀ x, loss p (both f g) x - loss p f x = u) (x : Ω) :
    (degree f g (f x) : ℝ) = exp u := by
  have r (y : Ω) : mass p (both f g) y = mass p f y * exp (-u) := by
    rw [← h y, loss, loss, neg_sub, sub_neg_eq_add, add_comm, Real.exp_add, Real.exp_neg,
      Real.exp_log (mass_pos pp _ y), Real.exp_log (mass_pos pp _ y)]
    field_simp [(mass_pos pp f y).ne']
  have e : (degree f g (f x) : ℝ) * (mass p f x * exp (-u)) = mass p f x := by
    conv_rhs => rw [mass_block, ← sum_fiberwise_of_maps_to (g := g) (t := choices f g (f x))
      (fun y hy => mem_image_of_mem g hy)]
    rw [sum_congr rfl (g := fun _ => mass p f x * exp (-u)), sum_const, nsmul_eq_mul]
    · rfl
    intro b hb
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    have eq := (mem_filter.mp hy).2
    have same : (block f (f x)).filter (fun z => g z = g y) = block (both f g) (both f g y) := by
      ext z
      simp [block, both, eq]
    rw [same, ← mass_block, r, mass_same p eq]
  have m := mass_pos pp f x
  rw [Real.exp_neg] at e
  have ee := (exp_pos u).ne'
  field_simp at e
  linarith

/-- If `H(D | A) = u` on the optimal face, then on a table attaining the
optimum every key has exactly `e^u` distinct continuations, all of
conditional probability `e^{-u}`. -/
theorem forced_continuations {W : Finset (Finset V → ℝ)} {B u : ℝ} {A D : Finset V} {M : Model S}
    (t : M.Table) (ins : Inside M W) (top : ∀ v ∈ W, v univ ≤ B)
    (face : ∀ v ∈ W, v univ = B → v (A ∪ D) - v A = u) (opt : log (Fintype.card M.Ω) = B)
    (x : M.Ω) : (degree (M.key A) (M.key D) (M.key A x) : ℝ) = exp u ∧
      mass M.p (both (M.key A) (M.key D)) x = mass M.p (M.key A) x * exp (-u) := by
  have un (y : M.Ω) : loss M.p (both (M.key A) (M.key D)) y = M.s y (A ∪ D) := by
    refine (loss_congr (fun x y => ?_) M.p y).symm
    rw [both, both, Prod.mk.injEq, M.key_eq, M.key_eq, M.key_eq]
    exact ⟨fun h => ⟨h.mono subset_union_left, h.mono subset_union_right⟩,
      fun h v hv => (mem_union.mp hv).elim (h.1 v) (h.2 v)⟩
  have h (y : M.Ω) : loss M.p (both (M.key A) (M.key D)) y - loss M.p (M.key A) y = u := by
    have z := polytope_rigid (j := condForm A D) (j₀ := -u) t ins top
      (fun v hv e => by rw [affine, form_cond, face v hv e]; ring) opt y
    rw [affine, form_cond] at z
    rw [un]
    change M.s y (A ∪ D) - M.s y A = u
    linarith
  refine ⟨constant_loss M.pos h x, ?_⟩
  rw [← h x, loss, loss, neg_sub, sub_neg_eq_add, add_comm, Real.exp_add, Real.exp_neg,
    Real.exp_log (mass_pos M.pos _ x), Real.exp_log (mass_pos M.pos _ x)]
  field_simp [(mass_pos M.pos (M.key A) x).ne']

/-- A nonintegral `e^u` rules out attainment. -/
theorem not_attained {W : Finset (Finset V → ℝ)} {B u : ℝ} {A D : Finset V} {M : Model S}
    (t : M.Table) (ins : Inside M W) (top : ∀ v ∈ W, v univ ≤ B)
    (face : ∀ v ∈ W, v univ = B → v (A ∪ D) - v A = u) (non : ∀ n : ℕ, (n : ℝ) ≠ exp u) :
    log (Fintype.card M.Ω) ≠ B := fun opt => by
  obtain ⟨x⟩ : Nonempty M.Ω := inferInstance
  exact non _ (forced_continuations t ins top face opt x).1

end Deviation
