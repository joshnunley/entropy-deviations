import Rigidity
import Shannon
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.Fin

/-! The sharp bound for small fibers of a table with one key column and
`d` satellite columns, and the tables of boxes that attain it. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Finset Real
namespace Deviation

/-- Entropy is at most the logarithm of the number of values. -/
theorem entropy_le_keys {Ω β : Type} [Fintype Ω] [Nonempty Ω] {q : Ω → ℝ} (hq : Law q)
    (g : Ω → β) : entropy q g ≤ log (keys g).card := by
  have b := stat_bound (fun _ : Ω => ()) g ENNReal.top_ne_zero hq
  rw [orderStat_const (fun _ _ => rfl) g ENNReal.top_ne_zero, ENNReal.inv_top, ENNReal.toReal_zero,
    zero_mul, add_zero] at b
  have z : entropy q (fun _ : Ω => ()) = 0 := by
    rw [entropy, expect]
    exact sum_eq_zero fun x _ => by rw [loss_const hq (fun _ _ => rfl), mul_zero]
  have e : entropy q (both (fun _ : Ω => ()) g) = entropy q g :=
    entropy_partition (fun x y => by simp [both]) q
  change entropy q (both (fun _ : Ω => ()) g) - entropy q (fun _ : Ω => ()) ≤ _ at b
  rwa [z, e, sub_zero] at b

variable {ι α K : Type} [Fintype ι]

/-- Removal of column `i`. -/
def drop (i : ι) (z : ι → α) : {j : ι // j ≠ i} → α := fun j => z j

/-- Summing the conditional contribution of each column. -/
theorem leave_one_out {V : Type} [Fintype V] {h : Finset V → ℝ}
    (sub : ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B) (z : h ∅ = 0) :
    ((Fintype.card V : ℝ) - 1) * h univ ≤ ∑ i, h (univ.erase i) := by
  have step (T : Finset V) : ∑ i ∈ T, (h univ - h (univ.erase i)) ≤ h T := by
    induction T using Finset.induction_on with
    | empty => rw [sum_empty, z]
    | insert i T hi ih =>
      have s := sub (insert i T) (univ.erase i)
      have u : insert i T ∪ univ.erase i = univ := by
        ext v
        by_cases hv : v = i <;> simp [hv]
      have n : insert i T ∩ univ.erase i = T := by
        ext v
        by_cases hv : v = i
        · simp [hv, hi]
        · simp [hv]
      rw [u, n] at s
      rw [sum_insert hi]
      linarith
  have s := step univ
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at s
  linarith

/-- The uniform law on a finite set of words. -/
def words (S : Finset (ι → α)) (hS : S.Nonempty) : Model (∅ : Schema ι) where
  Ω := {z // z ∈ S}
  α := α
  fin := inferInstance
  row z := z.1
  distinct _ _ e := Subtype.ext e
  obeys _ hd := absurd hd (Set.notMem_empty _)
  p := haveI := hS.to_subtype; uniform _
  law := haveI := hS.to_subtype; uniform_law _
  pos := haveI := hS.to_subtype; uniform_pos

theorem words_table (S : Finset (ι → α)) (hS : S.Nonempty) : (words S hS).Table := fun _ => rfl

theorem keys_subtype {β γ : Type} [DecidableEq γ] (S : Finset β) (g : β → γ) :
    (keys fun z : {z // z ∈ S} => g z.1).card = (S.image g).card := by
  congr 1
  ext c
  simp [keys]

theorem words_top (S : Finset (ι → α)) (hS : S.Nonempty) : (words S hS).H univ = log S.card := by
  have c : Fintype.card (words S hS).Ω = S.card := Fintype.card_coe S
  have e : (fun x => (words S hS).s x univ) = fun _ => log (S.card : ℝ) :=
    funext fun x => ((words_table S hS).s_univ x).trans (by rw [c])
  have m : (words S hS).H univ = expect (words S hS).p fun x => (words S hS).s x univ := rfl
  rw [m, e, mean_const (words S hS).law]

theorem words_drop (S : Finset (ι → α)) (hS : S.Nonempty) (i : ι) :
    (words S hS).H (univ.erase i) ≤ log (S.image (drop i)).card := by
  have p : (words S hS).H (univ.erase i) =
      entropy (words S hS).p fun z : {z // z ∈ S} => drop i z.1 := by
    refine entropy_partition (fun x y => ?_) _
    refine (words S hS).key_eq.trans ⟨fun h => funext fun j =>
      h j (mem_erase.mpr ⟨j.2, mem_univ _⟩), fun h v hv => congrFun h ⟨v, (mem_erase.mp hv).1⟩⟩
  have := hS.to_subtype
  rw [p]
  exact (entropy_le_keys (words S hS).law fun z : {z // z ∈ S} => drop i z.1).trans
    (le_of_eq (congrArg (fun n : ℕ => log (n : ℝ)) (keys_subtype S (drop i))))

/-- The number of rows against the numbers of words with one column removed. -/
theorem omit_words (S : Finset (ι → α)) (hS : S.Nonempty) :
    ((Fintype.card ι : ℝ) - 1) * log S.card ≤ ∑ i, log (S.image (drop i)).card := by
  have b := leave_one_out (words S hS).H_submodular (words S hS).H_incr.zero
  rw [words_top] at b
  exact b.trans (sum_le_sum fun i _ => words_drop S hS i)

/-- In multiplicative form, `|S|^(d-1) ≤ ∏ᵢ |Sᵢ|`. -/
theorem omit_words_prod (S : Finset (ι → α)) (hS : S.Nonempty) :
    (S.card : ℝ) ^ ((Fintype.card ι : ℝ) - 1) ≤ ∏ i, ((S.image (drop i)).card : ℝ) := by
  have p : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have q (i : ι) : (0 : ℝ) < (S.image (drop i)).card := by exact_mod_cast (hS.image _).card_pos
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos p _) (prod_pos fun i _ => q i),
    Real.log_rpow p, Real.log_prod fun i _ => (q i).ne']
  exact omit_words S hS

/-! ### Tables with a key column -/

/-- Words of the table at one key. -/
def atKey (R : Finset (K × (ι → α))) (a : K) : Finset (ι → α) :=
  (R.filter fun x => x.1 = a).image Prod.snd

/-- `f_a`, the number of rows at key `a`. -/
def rowsAt (R : Finset (K × (ι → α))) (a : K) : ℕ := (R.filter fun x => x.1 = a).card

/-- Projection omitting satellite `i`. -/
def omitCol (R : Finset (K × (ι → α))) (i : ι) : Finset (K × ({j : ι // j ≠ i} → α)) :=
  R.image fun x => (x.1, drop i x.2)

/-- Projection omitting the key. -/
def omitKey (R : Finset (K × (ι → α))) : Finset (ι → α) := R.image Prod.snd

variable {R : Finset (K × (ι → α))}

theorem atKey_card (a : K) : (atKey R a).card = rowsAt R a := by
  refine card_image_of_injOn fun x hx y hy e => Prod.ext ?_ e
  rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2]

theorem omitCol_card (i : ι) :
    (omitCol R i).card = ∑ a ∈ R.image Prod.fst, ((atKey R a).image (drop i)).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := R.image Prod.fst)]
  · refine sum_congr rfl fun a _ => ?_
    rw [← card_image_of_injective ((atKey R a).image (drop i)) (Prod.mk_right_injective a)]
    congr 1
    ext ⟨b, w⟩
    simp only [omitCol, atKey, mem_filter, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨x, hx, rfl, rfl⟩, rfl⟩
      exact ⟨_, ⟨x.2, ⟨x, ⟨hx, rfl⟩, rfl⟩, rfl⟩, rfl, rfl⟩
    · rintro ⟨_, ⟨_, ⟨x, ⟨hx, rfl⟩, rfl⟩, rfl⟩, rfl, rfl⟩
      exact ⟨⟨x, hx, rfl, rfl⟩, rfl⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ hx

theorem rowsAt_le (a : K) : rowsAt R a ≤ (omitKey R).card := by
  rw [← atKey_card]
  exact card_le_card (image_subset_image (filter_subset _ _))

theorem rowsAt_pos {a : K} (ha : a ∈ R.image Prod.fst) : 0 < rowsAt R a := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩

theorem sum_rows (g : K → ℝ) :
    ∑ x ∈ R, g x.1 = ∑ a ∈ R.image Prod.fst, (rowsAt R a : ℝ) * g a := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := R.image Prod.fst)
    fun x hx => mem_image_of_mem _ hx]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl (g := fun _ => g a) fun x hx => by rw [(mem_filter.mp hx).2], sum_const,
    nsmul_eq_mul]
  rfl

variable {N q : ℝ}

/-- `∑ₐ fₐ^(1-1/d) ≤ N^d`. -/
theorem sum_roots (hd : 0 < Fintype.card ι) (T : ℝ) (sat : ∀ i, ((omitCol R i).card : ℝ) ≤ T) :
    ∑ a ∈ R.image Prod.fst, (rowsAt R a : ℝ) ^ (1 - (1 / Fintype.card ι : ℝ)) ≤ T := by
  have d0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have w : ∑ _i : ι, (1 / Fintype.card ι : ℝ) = 1 := by
    rw [sum_const, nsmul_eq_mul, card_univ, mul_one_div_cancel d0.ne']
  have term (a : K) (ha : a ∈ R.image Prod.fst) :
      (rowsAt R a : ℝ) ^ (1 - (1 / Fintype.card ι : ℝ)) ≤
        ∑ i, (1 / Fintype.card ι : ℝ) * ((atKey R a).image (drop i)).card := by
    have ne : (atKey R a).Nonempty := card_pos.mp (by rw [atKey_card]; exact rowsAt_pos ha)
    have nn (i : ι) : (0 : ℝ) ≤ ((atKey R a).image (drop i)).card := Nat.cast_nonneg _
    refine le_trans ?_ (Real.geom_mean_le_arith_mean_weighted univ _ _
      (fun _ _ => (one_div_pos.mpr d0).le) w fun i _ => nn i)
    rw [Real.finsetProd_rpow _ _ fun i _ => nn i]
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (omit_words_prod _ ne) (one_div_pos.mpr d0).le)
    rw [atKey_card, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp
  calc _ ≤ ∑ a ∈ R.image Prod.fst,
        ∑ i, (1 / Fintype.card ι : ℝ) * ((atKey R a).image (drop i)).card := sum_le_sum term
    _ = ∑ i, (1 / Fintype.card ι : ℝ) * (omitCol R i).card := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum, omitCol_card, Nat.cast_sum]
    _ ≤ ∑ _i : ι, (1 / Fintype.card ι : ℝ) * T :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sat i) (one_div_pos.mpr d0).le
    _ = T := by rw [← sum_mul, w, one_mul]

/-- The share of rows whose key has at most `r` rows. -/
def smallShare (R : Finset (K × (ι → α))) (r : ℝ) : ℝ :=
  ((R.filter fun x => (rowsAt R x.1 : ℝ) ≤ r).card : ℝ) / R.card

/-- The bound for small fibers. The conditions say that every projection
omitting one column has at most `N^d` words. -/
theorem small_fibers (hd : 0 < Fintype.card ι) (hR : R.Nonempty) (hq : 0 < q) (hN : q < N)
    (sat : ∀ i, ((omitCol R i).card : ℝ) ≤ N ^ Fintype.card ι)
    (key : ((omitKey R).card : ℝ) ≤ N ^ Fintype.card ι) :
    smallShare R (q ^ Fintype.card ι) ≤ (N ^ (Fintype.card ι + 1) / R.card - 1) / (N / q - 1) := by
  have d0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have N0 := hq.trans hN
  have m0 : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  have root {r : ℝ} (hr : 0 < r) : (r ^ Fintype.card ι) ^ (-(1 / Fintype.card ι : ℝ)) = 1 / r := by
    rw [Real.rpow_neg (pow_pos hr _).le, one_div, Real.pow_rpow_inv_natCast hr.le hd.ne', one_div]
  have mean : ∑ x ∈ R, (rowsAt R x.1 : ℝ) ^ (-(1 / Fintype.card ι : ℝ)) ≤ N ^ Fintype.card ι := by
    rw [sum_rows fun a => (rowsAt R a : ℝ) ^ (-(1 / Fintype.card ι : ℝ))]
    refine le_trans (le_of_eq (sum_congr rfl fun a ha => ?_)) (sum_roots hd _ sat)
    have p : (0 : ℝ) < rowsAt R a := by exact_mod_cast rowsAt_pos ha
    rw [sub_eq_add_neg, Real.rpow_add p, Real.rpow_one]
  have pos (x) (hx : x ∈ R) : (0 : ℝ) < rowsAt R x.1 := by
    exact_mod_cast rowsAt_pos (mem_image_of_mem _ hx)
  have neg : -(1 / Fintype.card ι : ℝ) ≤ 0 := (neg_neg_of_pos (one_div_pos.mpr d0)).le
  have floor (x) (hx : x ∈ R) : 1 / N ≤ (rowsAt R x.1 : ℝ) ^ (-(1 / Fintype.card ι : ℝ)) := by
    rw [← root N0]
    exact Real.rpow_le_rpow_of_nonpos (pos x hx)
      ((Nat.cast_le.mpr (rowsAt_le x.1)).trans key) neg
  have markov : ((R.filter fun x => (rowsAt R x.1 : ℝ) ≤ q ^ Fintype.card ι).card : ℝ) *
      (1 / q - 1 / N) ≤ N ^ Fintype.card ι - R.card * (1 / N) := by
    calc _ = ∑ _x ∈ R.filter fun x => (rowsAt R x.1 : ℝ) ≤ q ^ Fintype.card ι, (1 / q - 1 / N) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ R.filter fun x => (rowsAt R x.1 : ℝ) ≤ q ^ Fintype.card ι,
          ((rowsAt R x.1 : ℝ) ^ (-(1 / Fintype.card ι : ℝ)) - 1 / N) := by
          refine sum_le_sum fun x hx => sub_le_sub_right ?_ _
          obtain ⟨hx, le⟩ := mem_filter.mp hx
          rw [← root hq]
          exact Real.rpow_le_rpow_of_nonpos (pos x hx) le neg
      _ ≤ ∑ x ∈ R, ((rowsAt R x.1 : ℝ) ^ (-(1 / Fintype.card ι : ℝ)) - 1 / N) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ =>
            sub_nonneg.mpr (floor x hx)
      _ ≤ _ := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
          exact sub_le_sub_right mean _
  have gap : 0 < N / q - 1 := sub_pos.mpr ((one_lt_div hq).mpr hN)
  rw [smallShare, le_div_iff₀ gap, div_mul_eq_mul_div, div_le_iff₀ m0]
  have l := mul_le_mul_of_nonneg_left markov N0.le
  have e1 : N * (((R.filter fun x => (rowsAt R x.1 : ℝ) ≤ q ^ Fintype.card ι).card : ℝ) *
      (1 / q - 1 / N)) = ((R.filter fun x => (rowsAt R x.1 : ℝ) ≤ q ^ Fintype.card ι).card : ℝ) *
        (N / q - 1) := by
    field_simp
  have e2 : N * (N ^ Fintype.card ι - R.card * (1 / N)) =
      (N ^ (Fintype.card ι + 1) / R.card - 1) * R.card := by
    rw [pow_succ]
    field_simp
  rwa [e1, e2] at l

/-! ### Boxes attain the bound -/

/-- The table with prescribed rows at each key. -/
def stack [Fintype K] [Fintype α] (S : K → Finset (ι → α)) : Finset (K × (ι → α)) :=
  univ.filter fun x => x.2 ∈ S x.1

section stack
variable [Fintype K] [Fintype α] (S : K → Finset (ι → α))

theorem atKey_stack (a : K) : atKey (stack S) a = S a := by
  ext z
  simp only [atKey, stack, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨h, rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨(a, z), ⟨h, rfl⟩, rfl⟩

theorem rowsAt_stack (a : K) : rowsAt (stack S) a = (S a).card := by
  rw [← atKey_card, atKey_stack]

theorem mem_omitKey_stack (a : K) {z : ι → α} (h : z ∈ S a) : z ∈ omitKey (stack S) :=
  mem_image.mpr ⟨(a, z), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

theorem keys_stack (ne : ∀ a, (S a).Nonempty) : (stack S).image Prod.fst = univ := by
  refine eq_univ_of_forall fun a => ?_
  obtain ⟨z, hz⟩ := ne a
  exact mem_image.mpr ⟨(a, z), mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩

theorem card_stack (ne : ∀ a, (S a).Nonempty) (P : K → Prop) :
    ((stack S).filter fun x => P x.1).card = ∑ a, if P a then (S a).card else 0 := by
  have h := sum_rows (R := stack S) fun a => if P a then 1 else 0
  rw [keys_stack S ne] at h
  have l : (∑ x ∈ stack S, if P x.1 then (1 : ℝ) else 0) =
      ((stack S).filter fun x => P x.1).card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [l] at h
  have r : (∑ a, (rowsAt (stack S) a : ℝ) * if P a then (1 : ℝ) else 0) =
      ((∑ a, if P a then (S a).card else 0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [rowsAt_stack]
    split <;> simp
  rw [r] at h
  exact_mod_cast h

theorem card_stack_all (ne : ∀ a, (S a).Nonempty) : (stack S).card = ∑ a, (S a).card := by
  have c := card_stack S ne fun _ => True
  simpa using c

/-- The number of words of `T` with column `i` removed. -/
def dropCount (T : Finset (ι → α)) (i : ι) : ℕ := (T.image (drop i)).card

theorem dropCount_eq {T : Finset (ι → α)} {i : ι} {W : Finset ({j : ι // j ≠ i} → α)}
    (h : ∀ w, w ∈ W ↔ ∃ z ∈ T, drop i z = w) : dropCount T i = W.card := by
  unfold dropCount
  congr 1
  ext w
  rw [mem_image, h]

theorem omitCol_stack (ne : ∀ a, (S a).Nonempty) (i : ι) :
    (omitCol (stack S) i).card = ∑ a, dropCount (S a) i := by
  rw [omitCol_card, keys_stack S ne]
  exact sum_congr rfl fun a _ => by rw [atKey_stack, dropCount]

theorem omitKey_stack {T : Finset (ι → α)} (a : K) (h : S a = T) (sub : ∀ b, S b ⊆ T) :
    omitKey (stack S) = T := by
  refine Subset.antisymm (fun z hz => ?_) fun z hz => mem_omitKey_stack S a (h.symm ▸ hz)
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  exact sub _ (mem_filter.mp hx).2

end stack

/-- The box of words with all entries below `r`. -/
def lowBox (ι : Type) [Fintype ι] (N r : ℕ) : Finset (ι → Fin N) :=
  Fintype.piFinset fun _ => univ.filter fun v => v.val < r

theorem lowBox_card {N r : ℕ} (h : r ≤ N) : (lowBox ι N r).card = r ^ Fintype.card ι := by
  rw [lowBox, Fintype.card_piFinset, prod_const, card_univ, Fin.card_filter_val_lt, min_eq_right h]

theorem lowBox_nonempty {N r : ℕ} (h : r ≤ N) (h0 : 0 < r) : (lowBox ι N r).Nonempty :=
  card_pos.mp (by rw [lowBox_card h]; exact pow_pos h0 _)

theorem mem_lowBox {N r : ℕ} {z : ι → Fin N} : z ∈ lowBox ι N r ↔ ∀ i, (z i).val < r := by
  simp [lowBox]

theorem lowBox_drop {N r : ℕ} (h : r ≤ N) (h0 : 0 < r) (i : ι) :
    dropCount (lowBox ι N r) i = r ^ (Fintype.card ι - 1) := by
  have c : Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [← c, ← lowBox_card (ι := {j : ι // j ≠ i}) h]
  refine dropCount_eq fun w => ?_
  rw [mem_lowBox]
  constructor
  · intro hw
    let z : ι → Fin N := fun j => if hj : j ≠ i then w ⟨j, hj⟩ else ⟨0, h0.trans_le h⟩
    have on (j : ι) (hj : j ≠ i) : z j = w ⟨j, hj⟩ := dif_pos hj
    have off (j : ι) (hj : ¬j ≠ i) : z j = ⟨0, h0.trans_le h⟩ := dif_neg hj
    refine ⟨z, mem_lowBox.mpr fun j => ?_, funext fun j => on j j.2⟩
    by_cases hj : j ≠ i
    · rw [on j hj]
      exact hw _
    · rw [off j hj]
      exact h0
  · rintro ⟨z, hz, rfl⟩ j
    exact mem_lowBox.mp hz j

/-- `h` keys with the full box and `(N-h)(N/q)^(d-1)` keys with a small one. -/
abbrev BoxKeys (d h N k : ℕ) : Type := Fin h ⊕ (Fin (N - h) × (Fin (d - 1) → Fin k))

/-- The box carried by each key. -/
def boxAt (ι : Type) [Fintype ι] (h N k q : ℕ) :
    BoxKeys (Fintype.card ι) h N k → Finset (ι → Fin N) :=
  Sum.elim (fun _ => lowBox ι N N) fun _ => lowBox ι N q

/-- Every projection has exactly `N^d` words and the bound for small
fibers holds with equality. -/
theorem boxes_attain {d h N k q : ℕ} (hd : Fintype.card ι = d) (d1 : 1 ≤ d) (hN : N = q * k)
    (hq : 0 < q) (lt : q < N) (h1 : 1 ≤ h) (hh : h < N) :
    let R := stack (boxAt ι h N k q)
    (∀ i, (omitCol R i).card = N ^ d) ∧ (omitKey R).card = N ^ d ∧
      R.card = h * N ^ d + (N - h) * N ^ (d - 1) * q ∧
      smallShare R ((q : ℝ) ^ d) = ((N : ℝ) ^ (d + 1) / R.card - 1) / ((N : ℝ) / q - 1) := by
  intro R
  have N0 : 0 < N := hq.trans lt
  have ne (a) : (boxAt ι h N k q a).Nonempty := by
    rcases a with a | a
    · exact lowBox_nonempty le_rfl N0
    · exact lowBox_nonempty lt.le hq
  have total (f : BoxKeys (Fintype.card ι) h N k → ℕ) (u v : ℕ) (hu : ∀ a, f (Sum.inl a) = u)
      (hv : ∀ a, f (Sum.inr a) = v) : ∑ a, f a = h * u + (N - h) * k ^ (d - 1) * v := by
    rw [Fintype.sum_sum_type, sum_congr rfl fun a _ => hu a, sum_congr rfl fun a _ => hv a]
    simp [hd]
  have split : N ^ (d - 1) = k ^ (d - 1) * q ^ (d - 1) := by rw [hN, mul_pow, mul_comm]
  have succ (r : ℕ) : r ^ d = r ^ (d - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel d1]
  have large : (Nat.cast (N - h) : ℝ) = N - h := by rw [Nat.cast_sub hh.le]
  have small : (N - h) * k ^ (d - 1) * q ^ d = (N - h) * N ^ (d - 1) * q := by
    rw [split, succ q]
    ring
  have size : R.card = h * N ^ d + (N - h) * N ^ (d - 1) * q := by
    refine (card_stack_all (boxAt ι h N k q) ne).trans
      ((total _ (N ^ d) (q ^ d) (fun a => ?_) fun a => ?_).trans (by rw [small]))
    · rw [← hd]
      exact lowBox_card le_rfl
    · rw [← hd]
      exact lowBox_card lt.le
  refine ⟨fun i => ?_, ?_, size, ?_⟩
  · refine (omitCol_stack _ ne i).trans
      ((total _ (N ^ (d - 1)) (q ^ (d - 1)) (fun a => ?_) fun a => ?_).trans ?_)
    · rw [← hd]
      exact lowBox_drop le_rfl N0 i
    · rw [← hd]
      exact lowBox_drop lt.le hq i
    · rw [mul_assoc, ← split, ← add_mul, Nat.add_sub_cancel' hh.le, succ N, mul_comm]
  · have full : omitKey R = lowBox ι N N :=
      omitKey_stack (boxAt ι h N k q) (Sum.inl ⟨0, h1⟩) rfl fun b z _ =>
        mem_lowBox.mpr fun i => (z i).isLt
    rw [full, lowBox_card le_rfl, hd]
  · have few : (R.filter fun x => (rowsAt R x.1 : ℝ) ≤ (q : ℝ) ^ d).card =
        (N - h) * N ^ (d - 1) * q := by
      refine (card_stack (boxAt ι h N k q) ne fun a => (rowsAt R a : ℝ) ≤ (q : ℝ) ^ d).trans
        ((total _ 0 (q ^ d) (fun a => ?_) fun a => ?_).trans (by rw [mul_zero, zero_add, small]))
      · refine if_neg (not_le.mpr ?_)
        rw [rowsAt_stack, boxAt, Sum.elim_inl, lowBox_card le_rfl, hd]
        exact_mod_cast Nat.pow_lt_pow_left lt (by omega)
      · have e : rowsAt R (Sum.inr a) = q ^ d := by
          rw [rowsAt_stack, boxAt, Sum.elim_inr, lowBox_card lt.le, hd]
        rw [if_pos (by rw [e, Nat.cast_pow]), ← rowsAt_stack]
        exact e
    have q0 : (0 : ℝ) < q := by exact_mod_cast hq
    have NR : (q : ℝ) < N := by exact_mod_cast lt
    have h0 : (0 : ℝ) < h := by exact_mod_cast h1
    have hR : (h : ℝ) < N := by exact_mod_cast hh
    have P : (0 : ℝ) < (N : ℝ) ^ (d - 1) := pow_pos (q0.trans NR) _
    have m : (0 : ℝ) < h * ((N : ℝ) ^ (d - 1) * N) + (N - h) * (N : ℝ) ^ (d - 1) * q := by
      have := mul_pos h0 (mul_pos P (q0.trans NR))
      have := mul_pos (mul_pos (sub_pos.mpr hR) P) q0
      linarith
    have s1 : (N : ℝ) ^ (d + 1) = (N : ℝ) ^ (d - 1) * N * N := by
      rw [pow_succ, ← pow_succ (N : ℝ) (d - 1), Nat.sub_add_cancel d1]
    have s2 : (N : ℝ) ^ d = (N : ℝ) ^ (d - 1) * N := by rw [← pow_succ, Nat.sub_add_cancel d1]
    rw [smallShare, few, size]
    push_cast
    rw [large, s1, s2]
    have g : (N : ℝ) / q - 1 ≠ 0 := (sub_pos.mpr ((one_lt_div q0).mpr NR)).ne'
    have g' : (N : ℝ) - q ≠ 0 := (sub_pos.mpr NR).ne'
    rw [div_sub_one m.ne', div_sub_one q0.ne']
    field_simp
    ring

end Deviation
