import Copy

/-! A law on six binary rows whose Zhang–Yeung moment lies below one at the
critical parameter 1/6 and far above one at 1/5. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation

/-! ### Six binary rows -/

/-- The origin and the binary rows vanishing exactly on the five pairs. -/
def sixRow : Fin 6 → Fin 4 → Bool :=
  ![![false, false, false, false], ![false, true, false, true], ![true, false, false, true],
    ![false, true, true, false], ![true, false, true, false], ![true, true, false, false]]

/-- Weight one at the origin and `10 ^ 12` elsewhere. -/
def sixWeight : Fin 6 → ℕ := ![1, 10 ^ 12, 10 ^ 12, 10 ^ 12, 10 ^ 12, 10 ^ 12]

theorem sixWeight_total : ∑ x, sixWeight x = 5 * 10 ^ 12 + 1 := by decide +kernel

theorem sixWeight_pos : ∀ x, 0 < sixWeight x := by decide +kernel

def six : Model (∅ : Schema (Fin 4)) where
  Ω := Fin 6
  α := Bool
  fin := inferInstance
  row := sixRow
  distinct := by
    have : ∀ x y, sixRow x = sixRow y → x = y := by decide +kernel
    exact fun x y => this x y
  obeys _ hd := absurd hd (Set.notMem_empty _)
  p x := sixWeight x / (5 * 10 ^ 12 + 1 : ℝ)
  law := by
    refine ⟨fun x => div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
    rw [← sum_div, ← Nat.cast_sum, sixWeight_total]
    norm_num
  pos x := div_pos (by exact_mod_cast sixWeight_pos x) (by positivity)

/-- The weight of the rows which agree with `x` on `A`. -/
def sixCount (A : Finset (Fin 4)) (x : Fin 6) : ℕ :=
  ∑ y, if ∀ v ∈ A, sixRow y v = sixRow x v then sixWeight y else 0

theorem six_loss (A : Finset (Fin 4)) (x : Fin 6) :
    six.s x A = log (5 * 10 ^ 12 + 1) - log (sixCount A x) := by
  have pos : 0 < sixCount A x := by
    refine lt_of_lt_of_le (sixWeight_pos x) (le_trans (le_of_eq ?_) (single_le_sum
      (f := fun y => if ∀ v ∈ A, sixRow y v = sixRow x v then sixWeight y else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ x)))
    simp
  have m : mass six.p (six.key A) x = sixCount A x / (5 * 10 ^ 12 + 1 : ℝ) := by
    unfold mass sixCount
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun y _ => ?_
    have k : six.key A y = six.key A x ↔ ∀ v ∈ A, sixRow y v = sixRow x v := six.key_eq
    by_cases h : ∀ v ∈ A, sixRow y v = sixRow x v
    · rw [if_pos (k.mpr h), if_pos h]
      rfl
    · rw [if_neg fun e => h (k.mp e), if_neg h, zero_div]
  change -log (mass six.p (six.key A) x) = _
  rw [m, Real.log_div (by exact_mod_cast pos.ne') (by positivity)]
  ring

/-- The product of projected probabilities raised to the coefficients. -/
def sixRatio (a b c d e f g h i j k : ℕ) : ℝ :=
  ((a * b * c) ^ 3 * (d * e)) / ((f * g * h) * (i * j) ^ 2 * k ^ 4)

theorem six_form (x : Fin 6) {a b c d e f g h i j k : ℕ}
    (H : (sixCount {2, 3} x = a ∧ sixCount {0, 2} x = b ∧ sixCount {0, 3} x = c ∧
      sixCount {1, 2} x = d ∧ sixCount {1, 3} x = e) ∧ (sixCount {0} x = f ∧
      sixCount {0, 1} x = g ∧ sixCount {1, 2, 3} x = h ∧ sixCount {2} x = i ∧
      sixCount {3} x = j ∧ sixCount {0, 2, 3} x = k))
    (P : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧ 0 < g ∧ 0 < h ∧ 0 < i ∧ 0 < j ∧ 0 < k) :
    form zy (six.s x) = -log (sixRatio a b c d e f g h i j k) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10, h11⟩ := H
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := P
  have q {n : ℕ} (h : 0 < n) : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  rw [form_zy]
  simp only [six_loss, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  have n1 := q p1
  have n2 := q p2
  have n3 := q p3
  have n4 := q p4
  have n5 := q p5
  have n6 := q p6
  have n7 := q p7
  have n8 := q p8
  have n9 := q p9
  have n10 := q p10
  have n11 := q p11
  have t1 : log ((a * b * c : ℝ) ^ 3) = 3 * (log a + log b + log c) := by
    rw [Real.log_pow, Real.log_mul (mul_ne_zero n1 n2) n3, Real.log_mul n1 n2]
    push_cast
    ring
  have t2 : log ((i * j : ℝ) ^ 2) = 2 * (log i + log j) := by
    rw [Real.log_pow, Real.log_mul n9 n10]
    push_cast
    ring
  have t3 : log ((k : ℝ) ^ 4) = 4 * log k := by
    rw [Real.log_pow]
    push_cast
    ring
  have m1 : (a * b * c : ℝ) ^ 3 ≠ 0 := pow_ne_zero _ (mul_ne_zero (mul_ne_zero n1 n2) n3)
  have m2 : (f * g * h : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero n6 n7) n8
  have m3 : (i * j : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero n9 n10)
  have m4 : (k : ℝ) ^ 4 ≠ 0 := pow_ne_zero _ n11
  rw [sixRatio, Real.log_div (mul_ne_zero m1 (mul_ne_zero n4 n5))
    (mul_ne_zero (mul_ne_zero m2 m3) m4), Real.log_mul m1 (mul_ne_zero n4 n5),
    Real.log_mul n4 n5, Real.log_mul (mul_ne_zero m2 m3) m4, Real.log_mul m2 m3,
    Real.log_mul (mul_ne_zero n6 n7) n8, Real.log_mul n6 n7, t1, t2, t3]
  ring

theorem root_bounds {r lo hi f : ℝ} {k : ℕ} (hk : 0 < k) (h0 : 0 < lo) (h1 : lo ^ k ≤ r)
    (h2 : r ≤ hi ^ k) (hh : 0 < hi) (e : f = -log r) :
    lo ≤ exp (-(1 / k) * f) ∧ exp (-(1 / k) * f) ≤ hi := by
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have rp : 0 < r := lt_of_lt_of_le (pow_pos h0 k) h1
  have a := Real.log_le_log (pow_pos h0 k) h1
  have b := Real.log_le_log rp h2
  rw [Real.log_pow] at a b
  have t : -(1 / (k : ℝ)) * f = log r / k := by rw [e]; ring
  rw [t]
  constructor
  · rw [← Real.log_le_iff_le_exp h0, le_div_iff₀ kp]
    linarith
  · rw [← Real.le_log_iff_exp_le hh, div_le_iff₀ kp]
    linarith

theorem six_moment (l : ℝ) : six.moment zy l =
    (exp (-l * form zy (six.s (0 : Fin 6))) + 10 ^ 12 * (exp (-l * form zy (six.s (1 : Fin 6))) +
      exp (-l * form zy (six.s (2 : Fin 6))) + exp (-l * form zy (six.s (3 : Fin 6))) +
      exp (-l * form zy (six.s (4 : Fin 6))) + exp (-l * form zy (six.s (5 : Fin 6))))) /
      (5 * 10 ^ 12 + 1) := by
  unfold Model.moment
  refine (Fin.sum_univ_six (fun x : Fin 6 => six.p x * exp (-l * form zy (six.s x)))).trans ?_
  have p0 : six.p (0 : Fin 6) = 1 / (5 * 10 ^ 12 + 1) := by
    change ((sixWeight 0 : ℕ) : ℝ) / _ = _
    rw [show sixWeight 0 = 1 from rfl, Nat.cast_one]
  have p1 (x : Fin 6) (h : sixWeight x = 10 ^ 12) : six.p x = 10 ^ 12 / (5 * 10 ^ 12 + 1) := by
    change ((sixWeight x : ℕ) : ℝ) / _ = _
    rw [h]
    norm_num
  rw [p0, p1 1 rfl, p1 2 rfl, p1 3 rfl, p1 4 rfl, p1 5 rfl]
  ring

theorem six0 : form zy (six.s (0 : Fin 6)) = -log (sixRatio 1000000000001 1000000000001 1000000000001 1000000000001
    1000000000001 2000000000001 1 1
    3000000000001 3000000000001 1) :=
  six_form 0 (by decide +kernel) (by norm_num)

theorem six1 : form zy (six.s (1 : Fin 6)) = -log (sixRatio 2000000000000 1000000000001 1000000000000 2000000000000
    1000000000000 2000000000001 2000000000000 1000000000000
    3000000000001 2000000000000 1000000000000) :=
  six_form 1 (by decide +kernel) (by norm_num)

theorem six2 : form zy (six.s (2 : Fin 6)) = -log (sixRatio 2000000000000 2000000000000 1000000000000 1000000000001
    1000000000000 3000000000000 2000000000000 1000000000000
    3000000000001 2000000000000 1000000000000) :=
  six_form 2 (by decide +kernel) (by norm_num)

theorem six3 : form zy (six.s (3 : Fin 6)) = -log (sixRatio 2000000000000 1000000000000 1000000000001 1000000000000
    2000000000000 2000000000001 2000000000000 1000000000000
    2000000000000 3000000000001 1000000000000) :=
  six_form 3 (by decide +kernel) (by norm_num)

theorem six4 : form zy (six.s (4 : Fin 6)) = -log (sixRatio 2000000000000 1000000000000 2000000000000 1000000000000
    1000000000001 3000000000000 2000000000000 1000000000000
    2000000000000 3000000000001 1000000000000) :=
  six_form 4 (by decide +kernel) (by norm_num)

theorem six5 : form zy (six.s (5 : Fin 6)) = -log (sixRatio 1000000000001 2000000000000 2000000000000 2000000000000
    2000000000000 3000000000000 1000000000000 1000000000000
    3000000000001 3000000000001 1000000000000) :=
  six_form 5 (by decide +kernel) (by norm_num)


/-- At the critical parameter `1/6` the moment is about 0.8913. -/
theorem six_critical : six.moment zy (1 / 6) ∈ Set.Icc 0.8913 0.8914 := by
  have b0 := root_bounds (k := 6) (lo := 428299431142) (hi := 428299431143) (by norm_num)
    (by norm_num) (by unfold sixRatio; norm_num) (by unfold sixRatio; norm_num) (by norm_num) six0
  have b1 := root_bounds (k := 6) (lo := 0.6933612) (hi := 0.6933613) (by norm_num)
    (by norm_num) (by unfold sixRatio; norm_num) (by unfold sixRatio; norm_num) (by norm_num) six1
  have b2 := root_bounds (k := 6) (lo := 0.8164965) (hi := 0.8164966) (by norm_num)
    (by norm_num) (by unfold sixRatio; norm_num) (by unfold sixRatio; norm_num) (by norm_num) six2
  have b3 := root_bounds (k := 6) (lo := 0.6933612) (hi := 0.6933613) (by norm_num)
    (by norm_num) (by unfold sixRatio; norm_num) (by unfold sixRatio; norm_num) (by norm_num) six3
  have b4 := root_bounds (k := 6) (lo := 0.8164965) (hi := 0.8164966) (by norm_num)
    (by norm_num) (by unfold sixRatio; norm_num) (by unfold sixRatio; norm_num) (by norm_num) six4
  have b5 := root_bounds (k := 6) (lo := 1.0087238) (hi := 1.0087239) (by norm_num)
    (by norm_num) (by unfold sixRatio; norm_num) (by unfold sixRatio; norm_num) (by norm_num) six5
  push_cast at b0 b1 b2 b3 b4 b5
  rw [six_moment, Set.mem_Icc, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

/-- At `1/5`, above the threshold, it is about 18.934. -/
theorem six_above : six.moment zy (1 / 5) ∈ Set.Icc 18.9339 18.9340 := by
  have b0 := root_bounds (k := 5) (lo := 90802330914388) (hi := 90802330914389) (by norm_num)
    (by norm_num) (by unfold sixRatio; norm_num) (by unfold sixRatio; norm_num) (by norm_num) six0
  have b1 := root_bounds (k := 5) (lo := 0.6443940) (hi := 0.6443941) (by norm_num)
    (by norm_num) (by unfold sixRatio; norm_num) (by unfold sixRatio; norm_num) (by norm_num) six1
  have b2 := root_bounds (k := 5) (lo := 0.7840526) (hi := 0.7840527) (by norm_num)
    (by norm_num) (by unfold sixRatio; norm_num) (by unfold sixRatio; norm_num) (by norm_num) six2
  have b3 := root_bounds (k := 5) (lo := 0.6443940) (hi := 0.6443941) (by norm_num)
    (by norm_num) (by unfold sixRatio; norm_num) (by unfold sixRatio; norm_num) (by norm_num) six3
  have b4 := root_bounds (k := 5) (lo := 0.7840526) (hi := 0.7840527) (by norm_num)
    (by norm_num) (by unfold sixRatio; norm_num) (by unfold sixRatio; norm_num) (by norm_num) six4
  have b5 := root_bounds (k := 5) (lo := 1.0104777) (hi := 1.0104778) (by norm_num)
    (by norm_num) (by unfold sixRatio; norm_num) (by unfold sixRatio; norm_num) (by norm_num) six5
  push_cast at b0 b1 b2 b3 b4 b5
  rw [six_moment, Set.mem_Icc, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

end Deviation
