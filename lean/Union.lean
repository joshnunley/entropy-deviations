import Coupled
import Statistics
import Extract

/-! One table from a joint profile. The rows of a regular joint table are
tagged outside their contact sets and collected in a single set of rows. -/
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ENNReal
open Finset Real
namespace Deviation

/-! ### Degrees of a uniform projection -/

section flat
variable {Ω α β : Type} [Fintype Ω] {p : Ω → ℝ} {f : Ω → α} {g : Ω → β} {c d : ℝ}

/-- With uniform projections every key has the same number of values. -/
theorem flat_degree (hf : ∀ y, mass p f y = exp (-c)) (hg : ∀ y, mass p (both f g) y = exp (-d))
    (x : Ω) : (degree f g (f x) : ℝ) = exp (d - c) := by
  have e : (degree f g (f x) : ℝ) * exp (-d) = exp (-c) := by
    rw [← hf x, mass_block, ← sum_fiberwise_of_maps_to (g := g) (t := choices f g (f x))
      (fun y hy => mem_image_of_mem g hy)]
    rw [sum_congr rfl (g := fun _ => exp (-d)), sum_const, nsmul_eq_mul]
    · rfl
    intro b hb
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    have eq := (mem_filter.mp hy).2
    have same : (block f (f x)).filter (fun z => g z = g y) = block (both f g) (both f g y) := by
      ext z
      simp [block, both, eq]
    rw [same, ← mass_block, hg]
  have h := congrArg (· * exp d) e
  simp only [mul_assoc, ← Real.exp_add] at h
  rw [neg_add_cancel, Real.exp_zero, mul_one] at h
  rw [h]
  congr 1
  ring

theorem flat_keys (hp : Law p) (hf : ∀ y, mass p f y = exp (-c)) :
    ((keys f).card : ℝ) = exp c := by
  have e : ((keys f).card : ℝ) * exp (-c) = 1 := by
    rw [← hp.total, ← block_sum f, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    rw [← mass_block, hf]
  rw [Real.exp_neg] at e
  exact eq_of_div_eq_one (by rwa [div_eq_mul_inv])

end flat

/-! ### Degrees of a union -/

section union
variable {Ω Λ T α β : Type} [Fintype Ω] [Fintype Λ] [Fintype T] {F : Λ → α} {G : Λ → β}
  {pl : T → Ω → Λ} {u v : T → ℝ}

theorem union_lower (F : Λ → α) (G : Λ → β) (pl : T → Ω → Λ) (s : T) (a : α) :
    degree (fun x => F (pl s x)) (fun x => G (pl s x)) a ≤ degree F G a := by
  refine card_le_card fun b hb => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨pl s x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩

theorem union_upper (surj : ∀ w, ∃ s x, w = pl s x) (a : α) :
    degree F G a ≤ ∑ s, degree (fun x => F (pl s x)) (fun x => G (pl s x)) a := by
  refine (card_le_card fun b hb => ?_).trans card_biUnion_le
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
  obtain ⟨s, x, rfl⟩ := surj w
  exact mem_biUnion.mpr ⟨s, mem_univ _,
    mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩⟩

theorem mem_keys {f : Ω → α} {a : α} : a ∈ keys f ↔ ∃ x, f x = a := by
  unfold keys
  rw [mem_image]
  exact ⟨fun ⟨x, _, e⟩ => ⟨x, e⟩, fun ⟨x, e⟩ => ⟨x, mem_univ x, e⟩⟩

theorem image_card (h : Function.Injective F) (f : Ω → Λ) :
    (univ.image f).card = (keys fun x => F (f x)).card := by
  rw [← card_image_of_injective _ h, image_image]
  rfl

theorem degree_none {f : Ω → α} {g : Ω → β} {a : α} (h : a ∉ keys f) : degree f g a = 0 := by
  refine card_eq_zero.mpr (image_eq_empty.mpr (filter_eq_empty_iff.mpr fun x _ e => h ?_))
  exact e ▸ key_mem f x

/-- At one key exactly the tables containing the key contribute. -/
theorem union_local (surj : ∀ w, ∃ s x, w = pl s x)
    (hu : ∀ s x, (degree (fun x => F (pl s x)) (fun x => G (pl s x)) (F (pl s x)) : ℝ) = exp (u s))
    {P : Finset T} (ne : P.Nonempty) {a : α} (hP : ∀ s, s ∈ P ↔ a ∈ keys fun x => F (pl s x)) :
    P.sup' ne u ≤ log (degree F G a) ∧
      log (degree F G a) ≤ log (Fintype.card T) + P.sup' ne u := by
  have on (s : T) (hs : s ∈ P) :
      (degree (fun x => F (pl s x)) (fun x => G (pl s x)) a : ℝ) = exp (u s) := by
    obtain ⟨x, _, e⟩ := mem_image.mp ((hP s).mp hs)
    rw [← e]
    exact hu s x
  have low (s : T) (hs : s ∈ P) : exp (u s) ≤ degree F G a := by
    rw [← on s hs]
    exact_mod_cast union_lower F G pl s a
  obtain ⟨s₀, h₀⟩ := ne
  have pos : (0 : ℝ) < degree F G a := (exp_pos _).trans_le (low s₀ h₀)
  have card : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨s₀⟩
  refine ⟨sup'_le _ _ fun s hs => (Real.le_log_iff_exp_le pos).mpr (low s hs), ?_⟩
  rw [Real.log_le_iff_le_exp pos, Real.exp_add, Real.exp_log card]
  calc (degree F G a : ℝ)
      ≤ ∑ s, (degree (fun x => F (pl s x)) (fun x => G (pl s x)) a : ℝ) := by
        exact_mod_cast union_upper surj a
    _ ≤ ∑ _s : T, exp (P.sup' ⟨s₀, h₀⟩ u) := by
        refine sum_le_sum fun s _ => ?_
        by_cases hs : s ∈ P
        · rw [on s hs]
          exact Real.exp_le_exp.mpr (le_sup' u hs)
        · rw [degree_none fun h => hs ((hP s).mpr h)]
          simpa using (exp_pos _).le
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]

/-- Every order of the union is within a constant factor of the largest
order of a single table. -/
theorem union_global [Nonempty Ω] [Nonempty Λ] [Nonempty T] (surj : ∀ w, ∃ s x, w = pl s x)
    (hu : ∀ s x, (degree (fun x => F (pl s x)) (fun x => G (pl s x)) (F (pl s x)) : ℝ) = exp (u s))
    (hv : ∀ s, ((keys fun x => F (pl s x)).card : ℝ) = exp (v s)) {p : ℝ≥0∞} (h0 : p ≠ 0) :
    (univ.sup' univ_nonempty fun s => u s + (p⁻¹).toReal * v s) ≤ log (orderStat F G p) ∧
      log (orderStat F G p) ≤ (1 + (p⁻¹).toReal) * log (Fintype.card T) +
        univ.sup' univ_nonempty fun s => u s + (p⁻¹).toReal * v s := by
  let M := univ.sup' univ_nonempty fun s => u s + (p⁻¹).toReal * v s
  have hM (s : T) : u s + (p⁻¹).toReal * v s ≤ M :=
    le_sup' (fun s => u s + (p⁻¹).toReal * v s) (mem_univ s)
  have loc (w : Λ) : ∃ s x, F w = F (pl s x) ∧
      log (degree F G (F w)) ≤ log (Fintype.card T) + u s := by
    let P := univ.filter fun s => F w ∈ keys fun x => F (pl s x)
    have ne : P.Nonempty := by
      obtain ⟨s, x, rfl⟩ := surj w
      exact ⟨s, mem_filter.mpr ⟨mem_univ _, key_mem (fun x => F (pl s x)) x⟩⟩
    have b := (union_local surj hu ne (a := F w) fun s => by simp [P]).2
    obtain ⟨s, hs, e⟩ := exists_mem_eq_sup' ne u
    obtain ⟨x, _, k⟩ := mem_image.mp (mem_filter.mp hs).2
    exact ⟨s, x, k.symm, e ▸ b⟩
  have low (s : T) (a : α) (ha : a ∈ keys fun x => F (pl s x)) : u s ≤ log (degree F G a) := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    rw [← Real.log_exp (u s), ← hu s x]
    have pos : 0 < degree (fun x => F (pl s x)) (fun x => G (pl s x)) (F (pl s x)) :=
      degree_pos _ ha
    exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast union_lower F G pl s _)
  by_cases hp : p = ⊤
  · subst hp
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_mul, add_zero, one_mul] at M hM ⊢
    rw [orderStat_top]
    constructor
    · refine sup'_le _ _ fun s _ => ?_
      obtain ⟨x⟩ := ‹Nonempty Ω›
      refine (low s _ (key_mem (fun x => F (pl s x)) x)).trans ?_
      exact Real.log_le_log (by exact_mod_cast degree_pos' F G (pl s x))
        (by exact_mod_cast maxDegree_ge F G (pl s x))
    · obtain ⟨w, e⟩ := maxDegree_attained F G
      obtain ⟨s, x, _, b⟩ := loc w
      rw [← e]
      exact b.trans (add_le_add le_rfl (le_sup' u (mem_univ s)))
  · have pos : 0 < p.toReal := ENNReal.toReal_pos h0 hp
    rw [log_orderStat F G hp]
    rw [ENNReal.toReal_inv] at *
    set r := p.toReal with hr
    have rr : r⁻¹ * r = 1 := inv_mul_cancel₀ pos.ne'
    constructor
    · refine sup'_le _ _ fun s _ => ?_
      have b : v s + r * u s ≤ log (powerSum F G r) := by
        rw [Real.le_log_iff_exp_le (power_pos F G r), Real.exp_add, ← hv s, ← nsmul_eq_mul,
          ← sum_const]
        refine (sum_le_sum fun a ha => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (low s a ha) pos.le)).trans ?_
        refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => (exp_pos _).le
        obtain ⟨x, _, rfl⟩ := mem_image.mp ha
        exact key_mem F _
      have := mul_le_mul_of_nonneg_left b (inv_nonneg.mpr pos.le)
      rw [mul_add, ← mul_assoc, rr, one_mul] at this
      linarith
    · have card : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
      have b : powerSum F G r ≤ exp (log (Fintype.card T) + r * (log (Fintype.card T) + M)) := by
        calc powerSum F G r
            ≤ ∑ a ∈ keys F, ∑ s : T, if a ∈ keys fun x => F (pl s x) then
                exp (r * (log (Fintype.card T) + u s)) else 0 := by
              refine sum_le_sum fun a ha => ?_
              obtain ⟨w, _, rfl⟩ := mem_image.mp ha
              obtain ⟨s, x, e, b⟩ := loc w
              have mem : F w ∈ keys fun x => F (pl s x) := e ▸ key_mem (fun x => F (pl s x)) x
              refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left b pos.le)).trans ?_
              refine (le_of_eq (if_pos mem).symm).trans (single_le_sum (f := fun s => if F w ∈
                keys fun x => F (pl s x) then exp (r * (log (Fintype.card T) + u s)) else 0)
                (fun t _ => ?_) (mem_univ s))
              split
              · exact (exp_pos _).le
              · exact le_rfl
          _ = ∑ s : T, ∑ a ∈ (keys F).filter (fun a => a ∈ keys fun x => F (pl s x)),
                exp (r * (log (Fintype.card T) + u s)) := by
              rw [sum_comm]
              exact sum_congr rfl fun s _ => (sum_filter _ _).symm
          _ ≤ ∑ s : T, exp (r * (log (Fintype.card T) + M)) := by
              refine sum_le_sum fun s _ => ?_
              rw [sum_const, nsmul_eq_mul]
              have c : (((keys F).filter fun a => a ∈ keys fun x => F (pl s x)).card : ℝ) ≤
                  exp (v s) := by
                rw [← hv s]
                exact_mod_cast card_le_card fun a ha => (mem_filter.mp ha).2
              refine (mul_le_mul_of_nonneg_right c (exp_pos _).le).trans ?_
              rw [← Real.exp_add, Real.exp_le_exp]
              have := mul_le_mul_of_nonneg_left (hM s) pos.le
              have t : r * (r⁻¹ * v s) = v s := by rw [← mul_assoc, mul_inv_cancel₀ pos.ne', one_mul]
              rw [mul_add, t] at this
              rw [mul_add, mul_add]
              linarith
          _ = _ := by
              rw [sum_const, nsmul_eq_mul, card_univ, Real.exp_add, Real.exp_log card]
      have := mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (power_pos F G r)).mpr b)
        (inv_nonneg.mpr pos.le)
      rw [mul_add, ← mul_assoc r⁻¹ r, rr, one_mul] at this
      have top : M ≤ univ.sup' univ_nonempty fun s => u s + r⁻¹ * v s := by
        refine sup'_le _ _ fun s _ => ?_
        rw [ENNReal.toReal_inv]
        exact le_sup' (fun s => u s + r⁻¹ * v s) (mem_univ s)
      linarith

end union

variable {V : Type} [Fintype V] {S : Schema V} {K : Type} [Fintype K] {C : K → Finset V}

/-! ### Tagged rows -/

/-- Leave the word unchanged on the contact set and tag it elsewhere. -/
def mark (N : Model (rowwise S K)) (C : K → Finset V) (s : Option K) (x : N.Ω) (v : V) :
    Option K × N.α :=
  (if v ∈ contact C s then none else s, N.row x (s, v))

theorem mark_agree {N : Model (rowwise S K)} (s : Option K) (x y : N.Ω) (A : Finset V) :
    Agree A (mark N C s x) (mark N C s y) ↔ Agree (strip s A) (N.row x) (N.row y) :=
  Iff.trans ⟨fun h v hv => congrArg Prod.snd (h v hv), fun h v hv => Prod.ext rfl (h v hv)⟩
    agree_strip.symm

/-- Rows of distinct tables agree only on columns in both contact sets. -/
theorem mark_contact {N : Model (rowwise S K)} {s t : Option K} (ne : s ≠ t) {x y : N.Ω}
    {A : Finset V} (h : Agree A (mark N C s x) (mark N C t y)) :
    A ⊆ contact C s ∧ A ⊆ contact C t := by
  have k : ∀ v ∈ A, v ∈ contact C s ∧ v ∈ contact C t := by
    intro v hv
    have e : (if v ∈ contact C s then none else s) = if v ∈ contact C t then none else t :=
      congrArg Prod.fst (h v hv)
    by_cases a : v ∈ contact C s <;> by_cases b : v ∈ contact C t
    · exact ⟨a, b⟩
    · rw [if_pos a, if_neg b] at e
      subst e
      exact absurd (mem_univ v) b
    · rw [if_neg a, if_pos b] at e
      subst e
      exact absurd (mem_univ v) a
    · rw [if_neg a, if_neg b] at e
      exact absurd e ne
  exact ⟨fun v hv => (k v hv).1, fun v hv => (k v hv).2⟩

theorem mark_root {N : Model (rowwise S K)} (m : Meets C N) {s : Option K} (x : N.Ω)
    {A : Finset V} (h : A ⊆ contact C s) : Agree A (mark N C s x) (mark N C none x) := by
  intro v hv
  exact Prod.ext ((if_pos (h hv)).trans (if_pos (mem_univ v)).symm) (m s v (h hv) x)

theorem mark_obeys {N : Model (rowwise S K)} (m : Meets C N) (hC : ∀ k, Closed S (C k)) :
    Obeys S fun z : Option K × N.Ω => mark N C z.1 z.2 := by
  have own (s : Option K) (x y : N.Ω) {d : Finset V × Finset V} (hd : d ∈ S)
      (h : Agree d.1 (mark N C s x) (mark N C s y)) : Agree d.2 (mark N C s x) (mark N C s y) :=
    (mark_agree s x y _).mpr (N.obeys _ ⟨s, d, hd, rfl⟩ x y ((mark_agree s x y _).mp h))
  have cc : ∀ s, Closed S (contact C s) := by
    rintro (_ | k)
    · exact closed_univ'
    · exact hC k
  rintro d hd ⟨s, x⟩ ⟨t, y⟩ h
  by_cases ne : s = t
  · subst ne
    exact own s x y hd h
  obtain ⟨a, b⟩ := mark_contact ne h
  have a' := cc s d hd a
  have b' := cc t d hd b
  have r : Agree d.1 (mark N C none x) (mark N C none y) := fun v hv =>
    ((mark_root m x a v hv).symm.trans (h v hv)).trans (mark_root m y b v hv)
  exact fun v hv => ((mark_root m x a' v hv).trans (own none x y hd r v hv)).trans
    (mark_root m y b' v hv).symm

/-- The union of the tagged tables, each row counted once. -/
def merge (N : Model (rowwise S K)) (m : Meets C N) (hC : ∀ k, Closed S (C k)) : Model S where
  Ω := Set.range fun z : Option K × N.Ω => mark N C z.1 z.2
  α := Option K × N.α
  fin := Fintype.ofFinite _
  row w := w.1
  distinct _ _ e := Subtype.ext e
  obeys := by
    rintro d hd ⟨_, z, rfl⟩ ⟨_, z', rfl⟩ h
    exact mark_obeys m hC d hd z z' h
  p := @uniform _ (Fintype.ofFinite _)
  law := @uniform_law _ (Fintype.ofFinite _) inferInstance
  pos := @uniform_pos _ (Fintype.ofFinite _) inferInstance

section bounds
variable (N : Model (rowwise S K)) (m : Meets C N) (hC : ∀ k, Closed S (C k))

/-- The row of the union which comes from the row `s` of the joint row `x`. -/
def place (s : Option K) (x : N.Ω) : (merge N m hC).Ω := ⟨mark N C s x, (s, x), rfl⟩

theorem place_surj (w : (merge N m hC).Ω) : ∃ s x, w = place N m hC s x := by
  obtain ⟨_, z, rfl⟩ := w
  exact ⟨z.1, z.2, rfl⟩

theorem merge_table : (merge N m hC).Table := fun _ => rfl

theorem place_key (s : Option K) (A : Finset V) (x y : N.Ω) :
    (merge N m hC).key A (place N m hC s x) = (merge N m hC).key A (place N m hC s y) ↔
      N.key (strip s A) x = N.key (strip s A) y :=
  ((merge N m hC).key_eq).trans ((mark_agree s x y A).trans N.key_eq.symm)

/-- The root rows. -/
def rootRows : Finset (merge N m hC).Ω := univ.image (place N m hC none)

theorem rootRows_nonempty : (rootRows N m hC).Nonempty := univ_nonempty.image _

variable {N}

theorem place_mass (reg : N.Regular) (s : Option K) (A : Finset V) (y : N.Ω) :
    mass N.p (fun x => (merge N m hC).key A (place N m hC s x)) y = exp (-N.H (strip s A)) := by
  rw [mass_congr (g := N.key (strip s A)) (fun u v => place_key N m hC s A u v),
    ← reg.s_eq y, Model.s, loss, neg_neg, Real.exp_log (mass_pos N.pos _ _)]

/-- Inside one table the count is constant on its keys. -/
theorem place_degree (reg : N.Regular) (s : Option K) (A B : Finset V) (x : N.Ω) :
    (degree (fun x => (merge N m hC).key A (place N m hC s x))
      (fun x => (merge N m hC).key B (place N m hC s x))
      ((merge N m hC).key A (place N m hC s x)) : ℝ) = exp (rowGap N.H s A B) := by
  refine flat_degree (p := N.p) (place_mass m hC reg s A) (fun y => ?_) x
  rw [← place_mass m hC reg s (A ∪ B) y]
  refine mass_congr (fun u v => ?_) _ y
  rw [both, both, Prod.mk.injEq]
  refine Iff.trans (and_congr ((merge N m hC).key_eq) ((merge N m hC).key_eq))
    (Iff.trans ?_ ((merge N m hC).key_eq).symm)
  exact ⟨fun h v hv => (mem_union.mp hv).elim (h.1 v) (h.2 v),
    fun h => ⟨h.mono subset_union_left, h.mono subset_union_right⟩⟩

theorem place_keys (reg : N.Regular) (s : Option K) (A : Finset V) :
    ((keys fun x => (merge N m hC).key A (place N m hC s x)).card : ℝ) =
      exp (N.H (strip s A)) := flat_keys N.law (place_mass m hC reg s A)

/-- At a root row the tables in contact on `A` supply the values. -/
theorem merge_local (reg : N.Regular) {w : (merge N m hC).Ω} (hw : w ∈ rootRows N m hC)
    (A B : Finset V) : localRate C N.H A B ≤ (merge N m hC).degLog A B w ∧
      (merge N m hC).degLog A B w ≤ log (Fintype.card (Option K)) + localRate C N.H A B := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hw
  refine union_local (place_surj N m hC) (fun s x => place_degree m hC reg s A B x)
    ⟨none, root_supplies C A⟩ fun s => ?_
  constructor
  · intro hs
    have sub : A ⊆ contact C s := (mem_filter.mp hs).2
    have e : (merge N m hC).key A (place N m hC s x) = (merge N m hC).key A (place N m hC none x) :=
      ((merge N m hC).key_eq).mpr (mark_root m x sub)
    exact e ▸ key_mem (fun x => (merge N m hC).key A (place N m hC s x)) x
  · intro hs
    obtain ⟨y, e⟩ := mem_keys.mp hs
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have ag : Agree A (mark N C s y) (mark N C none x) := ((merge N m hC).key_eq).mp e
    by_cases ne : s = none
    · subst ne
      exact subset_univ A
    · exact (mark_contact ne ag).1

theorem merge_global (reg : N.Regular) (A B : Finset V) {p : ℝ≥0∞} (h0 : p ≠ 0) :
    globalRate N.H A B p ≤ log ((merge N m hC).stat A B p) ∧
      log ((merge N m hC).stat A B p) ≤
        (1 + (p⁻¹).toReal) * log (Fintype.card (Option K)) + globalRate N.H A B p :=
  union_global (place_surj N m hC) (fun s x => place_degree m hC reg s A B x)
    (place_keys m hC reg · A) h0

/-- The root table has the size given by the root entropy. -/
theorem merge_root (reg : N.Regular) :
    log ((rootRows N m hC).card) = N.H (strip none univ) := by
  rw [rootRows, image_card (merge N m hC).key_univ, place_keys m hC reg, Real.log_exp]

/-- The union has at most as many rows as all the tables together. -/
theorem merge_size (reg : N.Regular) :
    log (Fintype.card (merge N m hC).Ω) ≤ log (Fintype.card (Option K)) + N.H univ := by
  obtain ⟨x⟩ : Nonempty N.Ω := inferInstance
  rw [← reg.s_eq x, reg.1.s_univ, ← Real.log_mul (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero)]
  refine Real.log_le_log (by exact_mod_cast Fintype.card_pos) ?_
  have h := Fintype.card_le_of_surjective
    (fun z : Option K × N.Ω => place N m hC z.1 z.2) fun w => by
      obtain ⟨s, y, e⟩ := place_surj N m hC w
      exact ⟨(s, y), e.symm⟩
  rw [Fintype.card_prod] at h
  exact_mod_cast h

end bounds
end Deviation
