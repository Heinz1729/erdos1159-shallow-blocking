import Estimates
import Geometry
import ProductSampling
import PlaneRepair
import Mathlib.Data.Nat.Choose.Basic

/-! Independent uniform trimming conditional on the initial sample. -/

namespace Erdos1159
namespace Trim

open Finset
open scoped BigOperators
variable {P I : Type*} [DecidableEq P] [Fintype I] [DecidableEq I]

/-- All possible retained subsets on a line with sampled point set `U`. -/
def options (U : Finset P) (t : ℕ) : Finset (Finset P) :=
  U.powersetCard (min t U.card)

theorem options_nonempty (U : Finset P) (t : ℕ) : (options U t).Nonempty :=
  powersetCard_nonempty.mpr (min_le_right _ _)

theorem without_eq (U : Finset P) (s : ℕ) (x : P) :
    (U.powersetCard s).filter (fun B => x ∉ B) = (U.erase x).powersetCard s := by
  ext B
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨h,hs⟩,hx⟩
    refine ⟨?_,hs⟩
    intro y hy
    exact mem_erase.mpr ⟨fun eq => hx (eq ▸ hy),h hy⟩
  · rintro ⟨h,hs⟩
    exact ⟨⟨fun y hy => (mem_erase.mp (h hy)).2,hs⟩,
      fun hx => (not_mem_erase x U) (h hx)⟩

/-- Exact fraction of local choices that delete a specified sampled point. -/
theorem mark_fraction (U : Finset P) (t : ℕ) {x : P} (hx : x ∈ U) :
    (((options U t).filter (fun B => x ∉ B)).card : ℝ) / (options U t).card =
      ((U.card - min t U.card : ℕ) : ℝ) / U.card := by
  simp only [options, without_eq, card_powersetCard, card_erase_of_mem hx]
  have hn := card_pos.mpr (show U.Nonempty from ⟨x,hx⟩)
  have hh : U.card - 1 + 1 = U.card := by omega
  have hc := Nat.choose_mul_succ_eq (U.card-1) (min t U.card)
  rw [hh] at hc
  have hd : (0:ℝ) < (U.card.choose (min t U.card) : ℕ) :=
    by exact_mod_cast Nat.choose_pos (min_le_right t U.card)
  apply (div_eq_div_iff hd.ne' (by exact_mod_cast hn.ne' : (U.card:ℝ) ≠ 0)).mpr
  rw [mul_comm (((U.card - min t U.card : ℕ) : ℝ)), ← Nat.cast_mul, ← Nat.cast_mul]
  exact_mod_cast hc

def configurations (line : I → Finset P) (A : Finset P) (t : ℕ) :=
  Fintype.piFinset (fun j => options (A ∩ line j) t)

noncomputable def weight (line : I → Finset P) (A : Finset P) (t : ℕ) : ℝ :=
  ∏ j, ((options (A ∩ line j) t).card : ℝ)⁻¹

theorem weight_nonneg (line : I → Finset P) (A : Finset P) (t : ℕ) :
    0 ≤ weight line A t :=
  prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

/-- Points which survived the uniform trims on every line through them. -/
def cleaned (line : I → Finset P) (A : Finset P) (R : I → Finset P) : Finset P :=
  A.filter (fun x => ∀ j, x ∈ line j → x ∈ R j)

theorem cleaned_subset (line : I → Finset P) (A : Finset P) (R : I → Finset P) :
    cleaned line A R ⊆ A := filter_subset _ _

theorem cleaned_cap (line : I → Finset P) (A : Finset P) (t : ℕ) {R : I → Finset P}
    (hr : R ∈ configurations line A t) (j : I) :
    ((cleaned line A R) ∩ line j).card ≤ t := by
  have hs : cleaned line A R ∩ line j ⊆ R j := fun x hx =>
    (mem_filter.mp (mem_inter.mp hx).1).2 j (mem_inter.mp hx).2
  exact (card_le_card hs).trans ((mem_powersetCard.mp
    (Fintype.mem_piFinset.mp hr j)).2.le.trans (min_le_left _ _))

/-- Factorized expectations on the finite product distribution of local cuts. -/
theorem cylinder_factor (line : I → Finset P) (A : Finset P) (t : ℕ)
    (f : I → Finset P → ℝ) :
    (∑ R ∈ configurations line A t, weight line A t * ∏ j, f j (R j)) =
      ∏ j, ((options (A ∩ line j) t).card : ℝ)⁻¹ *
        ∑ B ∈ options (A ∩ line j) t, f j B := by
  unfold configurations weight
  simp_rw [Finset.mul_sum]
  rw [Finset.prod_univ_sum]
  apply sum_congr rfl
  intro R _
  rw [Finset.prod_mul_distrib]

theorem weight_total (line : I → Finset P) (A : Finset P) (t : ℕ) :
    (∑ _R ∈ configurations line A t, weight line A t) = 1 := by
  have f := cylinder_factor line A t (fun _ _ => 1)
  simpa [ne_of_gt (Nat.cast_pos.mpr (card_pos.mpr (options_nonempty _ _)) : (0:ℝ)<_)]
    using f

/-- Conditional probability that a particular sampled point is cut by a
line with `h` sampled points. -/
noncomputable def rate (t h : ℕ) : ℝ := ((h-t : ℕ) : ℝ) / h

theorem rate_nonneg (t h : ℕ) : 0 ≤ rate t h :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- When a prescribed list of sampled points is assigned distinct witness
lines, all the specified deletions occur with the product of their rates. -/
theorem witness_mark_probability (line : I → Finset P) (A : Finset P) (t : ℕ)
    (point : X → P) (w : X → I) (hw : Function.Injective w)
    (hon : ∀ x, point x ∈ A ∩ line (w x)) :
    (∑ R ∈ configurations line A t, weight line A t *
        (if ∀ x, point x ∉ R (w x) then 1 else 0)) =
      ∏ x, rate t (A ∩ line (w x)).card := by
  classical
  let f : I → Finset P → ℝ := fun j B => if ∀ x, w x = j → point x ∉ B then 1 else 0
  let g : I → ℝ := fun j => ((options (A ∩ line j) t).card : ℝ)⁻¹ *
      ∑ B ∈ options (A ∩ line j) t, f j B
  have eqprod (R : I → Finset P) :
      (if ∀ x, point x ∉ R (w x) then (1:ℝ) else 0) = ∏ j, f j (R j) := by
    by_cases h : ∀ x, point x ∉ R (w x)
    · rw [if_pos h]
      symm
      apply Finset.prod_eq_one
      intro j _
      exact if_pos (fun x hx => hx ▸ h x)
    · rw [if_neg h]
      push_neg at h
      obtain ⟨x,hx⟩ := h
      symm
      exact Finset.prod_eq_zero (mem_univ (w x)) (if_neg (fun hall => hall x rfl hx))
  simp_rw [eqprod]
  rw [cylinder_factor]
  change (∏ j, g j) = _
  have gone (j : I) (hj : j ∉ (univ.image w)) : g j = 1 := by
    have hn (x : X) : w x ≠ j := fun hx => hj (hx ▸ mem_image_of_mem w (mem_univ x))
    simp [g, f, hn, ne_of_gt (Nat.cast_pos.mpr (card_pos.mpr (options_nonempty _ _)) :
      (0:ℝ)<_)]
  calc
    (∏ j, g j) = ∏ j ∈ univ.image w, g j := (prod_subset (subset_univ _) (fun j _ => gone j)).symm
    _ = ∏ x, g (w x) := prod_image (fun _ _ _ _ h => hw h)
    _ = _ := by
      apply prod_congr rfl
      intro x _
      have local_eq (B : Finset P) :
          f (w x) B = (if point x ∉ B then 1 else 0) := by
        simp only [f, hw.eq_iff, forall_eq]
      simp_rw [g, local_eq]
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one, ← div_eq_inv_mul]
      rw [mark_fraction _ _ (hon x)]
      rw [show (A ∩ line (w x)).card - min t (A ∩ line (w x)).card =
        (A ∩ line (w x)).card - t by omega]
      rfl

end

/-- The possible witness lines through x, other than the base line. -/
def throughExcept (line : I → Finset P) (base : I) (x : P) : Finset I :=
  univ.filter (fun j => j ≠ base ∧ x ∈ line j)

theorem witness_choices_card (line : I → Finset P) (base : I) (X : Finset P) (q : ℕ)
    (hq : ∀ x ∈ X, (throughExcept line base x).card ≤ q) :
    (Fintype.piFinset (fun x : X => throughExcept line base x)).card ≤ q^X.card := by
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _x : X, q := prod_le_prod' (fun x _ => hq x x.property)
    _ = _ := by simp

/-- Union bound for a newly empty base line whose original load did not
exceed the cap. X can be any subcollection of its originally sampled points,
in particular the first `min K s` points used in the argument. -/
theorem empty_probability_le_witness_sum (line : I → Finset P) (A : Finset P)
    (t : ℕ) (base : I) (X : Finset P) (hX : X ⊆ A ∩ line base)
    (hlight : (A ∩ line base).card ≤ t)
    (hinter : ∀ j, j ≠ base → (line j ∩ line base).card ≤ 1) :
    (∑ R ∈ configurations line A t, weight line A t *
        (if cleaned line A R ∩ line base = ∅ then 1 else 0)) ≤
      ∑ w ∈ Fintype.piFinset (fun x : X => throughExcept line base x),
        ∏ x : X, rate t (A ∩ line (w x)).card := by
  classical
  let choices := Fintype.piFinset (fun x : X => throughExcept line base x)
  let cut (w : X → I) (R : I → Finset P) : ℝ :=
    if ∀ x : X, x.val ∉ R (w x) then 1 else 0
  have cut_nonneg (w : X → I) (R : I → Finset P) : 0 ≤ cut w R := by
    dsimp only [cut]
    split_ifs <;> norm_num
  have claim (R : I → Finset P) (hR : R ∈ configurations line A t) :
      (if cleaned line A R ∩ line base = ∅ then (1:ℝ) else 0) ≤
        ∑ w ∈ choices, cut w R := by
    split_ifs with hm
    · have eqbase : R base = A ∩ line base := by
        have hb := mem_powersetCard.mp (Fintype.mem_piFinset.mp hR base)
        exact eq_of_subset_of_card_le hb.1 ((min_eq_right hlight) ▸ hb.2).ge
      have wit (x : X) : ∃ j ∈ throughExcept line base x, x.val ∉ R j := by
        have hx := mem_inter.mp (hX x.property)
        by_contra! hn
        have survives : x.val ∈ cleaned line A R ∩ line base := by
          refine mem_inter.mpr ⟨mem_filter.mpr ⟨hx.1, ?_⟩,hx.2⟩
          intro j hxl
          by_cases heq : j = base
          · subst j
            rw [eqbase]
            exact hX x.property
          · exact hn j (mem_filter.mpr ⟨mem_univ _,heq,hxl⟩)
        simp [hm] at survives
      choose w hthrough hcut using wit
      have hw : w ∈ choices := Fintype.mem_piFinset.mpr hthrough
      have h1 := Finset.single_le_sum (fun i _ => cut_nonneg i R) hw
      rwa [show cut w R = 1 from if_pos hcut] at h1
    · exact sum_nonneg fun w _ => cut_nonneg w R
  calc
    _ ≤ ∑ R ∈ configurations line A t, ∑ w ∈ choices, weight line A t * cut w R := by
      apply sum_le_sum
      intro R hR
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (claim R hR) (weight_nonneg ..)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w hw
      have through_w (x : X) := (mem_filter.mp (Fintype.mem_piFinset.mp hw x)).2
      have inj : Function.Injective w := by
        intro x y hxy
        apply Subtype.ext
        apply card_le_one_iff.mp (hinter (w x) (through_w x).1)
        · exact mem_inter.mpr ⟨(through_w x).2, (mem_inter.mp (hX x.property)).2⟩
        · exact mem_inter.mpr ⟨hxy ▸ (through_w y).2, (mem_inter.mp (hX y.property)).2⟩
      exact witness_mark_probability line A t (fun x : X => x.val) w inj
        (fun x => mem_inter.mpr ⟨(mem_inter.mp (hX x.property)).1,(through_w x).2⟩)

/-- Expectation over line trimming for a fixed sampled point set. -/
noncomputable def afterCut (line : I → Finset P) (A : Finset P) (t : ℕ)
    (f : Finset P → ℝ) : ℝ :=
  ∑ R ∈ configurations line A t, weight line A t * f (cleaned line A R)

noncomputable def emptyIndicator (L S : Finset P) : ℝ :=
  if S ∩ L = ∅ then 1 else 0

theorem afterCut_const (line : I → Finset P) (A : Finset P) (t : ℕ) (a : ℝ) :
    afterCut line A t (fun _ => a) = a := by
  unfold afterCut
  rw [← sum_mul, weight_total, one_mul]

theorem afterCut_mono (line : I → Finset P) (A : Finset P) (t : ℕ) {f g : Finset P → ℝ}
    (h : ∀ R ∈ configurations line A t, f (cleaned line A R) ≤ g (cleaned line A R)) :
    afterCut line A t f ≤ afterCut line A t g :=
  sum_le_sum fun R hR => mul_le_mul_of_nonneg_left (h R hR) (weight_nonneg ..)

theorem afterCut_empty_le_one (line : I → Finset P) (A : Finset P) (t : ℕ) (j : I) :
    afterCut line A t (emptyIndicator (line j)) ≤ 1 := by
  rw [← afterCut_const line A t 1]
  apply afterCut_mono
  intro R _
  unfold emptyIndicator
  split_ifs <;> norm_num

theorem trial_sum_eq {D : Finset P} (p : ℝ) {Z : Type*} (s : Finset Z)
    (f : Z → Finset P → ℝ) :
    trial D p (fun A => ∑ z ∈ s, f z A) = ∑ z ∈ s, trial D p (f z) := by
  simp only [trial, mul_sum]
  rw [sum_comm]

/-- Marginalizing over the complement of the base line converts the event
of a hole into at most q^k weighted witness tuples. Here `B` is the exact
sample already observed on the base. -/
theorem conditional_empty_bound (line : I → Finset P) (D B : Finset P) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (t q : ℕ) (base : I) (X : Finset P)
    (hB : B ⊆ line base) (hD : Disjoint (line base) D) (hX : X ⊆ B)
    (hlight : B.card ≤ t) (hinter : ∀ j, j ≠ base → (line j ∩ line base).card ≤ 1)
    (hq : ∀ x ∈ X, (throughExcept line base x).card ≤ q)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ w ∈ Fintype.piFinset (fun x : X => throughExcept line base x),
       trial D p (fun V => ∏ x : X, rate t ((B ∪ V) ∩ line (w x)).card) ≤ M) :
    trial D p (fun V => afterCut line (B ∪ V) t (emptyIndicator (line base))) ≤
      q^X.card * M := by
  classical
  let C := Fintype.piFinset (fun x : X => throughExcept line base x)
  have splitBase (V : Finset P) (hV : V ⊆ D) : (B ∪ V) ∩ line base = B := by
    ext x
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨hm,hl⟩ => hm.elim id (fun hv => False.elim (disjoint_left.mp hD hl (hV hv))),
      fun hx => ⟨Or.inl hx,hB hx⟩⟩
  calc
    _ ≤ trial D p (fun V => ∑ w ∈ C, ∏ x : X, rate t ((B ∪ V) ∩ line (w x)).card) := by
      apply trial_mono hp hp'
      intro V hV
      apply empty_probability_le_witness_sum
      · rwa [splitBase V hV]
      · rwa [splitBase V hV]
      · exact hinter
    _ = ∑ w ∈ C, trial D p (fun V => ∏ x : X, rate t ((B ∪ V) ∩ line (w x)).card) :=
      trial_sum_eq .. 
    _ ≤ ∑ _w ∈ C, M := sum_le_sum hbound
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hM
      exact_mod_cast witness_choices_card line base X q hq

/-- Unconditional hole bound for one line, with the probability over raw
points and all subsequent local trims made explicit. The input `hfixed`
concerns a fixed tuple of witness lines and only the Bernoulli variables
off the base line. -/
theorem empty_bound_from_fixed_witness (line : I → Finset P) (U : Finset P)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (t q K : ℕ) (j : I)
    (hU : line j ⊆ U)
    (hinter : ∀ i, i ≠ j → (line i ∩ line j).card ≤ 1)
    (hq : ∀ x ∈ line j, (throughExcept line j x).card ≤ q)
    (M : ℕ → ℝ) (hn : ∀ k, 0 ≤ M k)
    (hfixed : ∀ B ⊆ line j, B.card ≤ t →
      ∀ X ⊆ B, X.card = min K B.card →
      ∀ w ∈ Fintype.piFinset (fun x : X => throughExcept line j x),
        trial (U \ line j) p (fun V =>
          ∏ x : X, rate t ((B ∪ V) ∩ line (w x)).card) ≤ M X.card) :
    trial U p (fun A => afterCut line A t (emptyIndicator (line j))) ≤
      ∑ s ∈ range ((line j).card+1), binomialMass (line j).card s p *
        (if s ≤ t then (q:ℝ)^(min K s) * M (min K s) else 1) := by
  classical
  let D := U \ line j
  have hd : Disjoint (line j) D := disjoint_sdiff
  let f := fun s : ℕ => if s ≤ t then (q:ℝ)^(min K s) * M (min K s) else 1
  change _ ≤ ∑ s ∈ range _, binomialMass _ s p * f s
  rw [← trial_binomial]
  have hsplit := trial_split (line j) D hd p
    (fun A => afterCut line A t (emptyIndicator (line j)))
  rw [show line j ∪ D = U from union_sdiff_of_subset hU] at hsplit
  rw [hsplit]
  apply trial_mono hp hp'
  intro B hB
  by_cases hlight : B.card ≤ t
  · obtain ⟨X,hXB,hck⟩ := (le_card_iff_exists_subset_card (s := B)).mp (min_le_right K B.card)
    have v := conditional_empty_bound line D B p hp hp' t q j X hB hd hXB hlight hinter
      (fun x hx => hq x (hB (hXB hx))) (M X.card) (hn _)
      (hfixed B hB hlight X hXB hck)
    simpa only [f,if_pos hlight,hck] using v
  · simp only [f,if_neg hlight]
    rw [← trial_const D p 1]
    exact trial_mono hp hp' (fun V _ => afterCut_empty_le_one line _ t j)

/-- Finite averaging with a normalized nonnegative weight, including when
some outcomes have probability zero. -/
theorem exists_le_average {Z : Type*} (Ω : Finset Z) (π f : Z → ℝ)
    (hn : ∀ z ∈ Ω, 0 ≤ π z) (htotal : ∑ z ∈ Ω, π z = 1) :
    ∃ z ∈ Ω, f z ≤ ∑ y ∈ Ω, π y * f y := by
  classical
  let m := ∑ y ∈ Ω, π y * f y
  change ∃ z ∈ Ω, f z ≤ m
  by_contra! h
  have pos : ∃ z ∈ Ω, 0 < π z := by
    by_contra! hpos
    have H := Finset.sum_nonpos hpos
    linarith
  obtain ⟨z,hz,hpos⟩ := pos
  have hlt : (∑ y ∈ Ω, π y * m) < ∑ y ∈ Ω, π y * f y :=
    sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left (h y hy).le (hn y hy))
      ⟨z,hz,mul_lt_mul_of_pos_left (h z hz) hpos⟩
  rw [← sum_mul, htotal, one_mul] at hlt
  exact (lt_irrefl m) hlt

/-- The two sample stages produce an actual capped set whose cost is at
most its full expectation. There is no assumption of existence of good cuts. -/
theorem exists_cleaned_le_joint_average (line : I → Finset P) (U : Finset P)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℕ) (f : Finset P → ℝ) :
    ∃ S ⊆ U, (∀ j, (S ∩ line j).card ≤ t) ∧
      f S ≤ trial U p (fun A => afterCut line A t f) := by
  obtain ⟨A,hA,hval⟩ := exists_le_average U.powerset
    (fun A => sampleWeight U A (fun _ => p)) (fun A => afterCut line A t f)
    (fun A _ => sampleWeight_nonneg U A _ (fun _ => hp) (fun _ => hp'))
    (sampling_total_weight ..)
  obtain ⟨R,hR,hRval⟩ := exists_le_average (configurations line A t)
    (fun _ => weight line A t) (fun R => f (cleaned line A R))
    (fun _ _ => weight_nonneg ..) (weight_total ..)
  exact ⟨cleaned line A R, (cleaned_subset ..).trans (mem_powerset.mp hA),
    cleaned_cap line A t hR, hRval.trans hval⟩

/-- Converting separate first-moment estimates into simultaneous bounds
without any independence assumption between the number of holes and the
potential. `H,V` are the desired upper bounds, not the means. -/
theorem exists_cleaned_two_bounds (line : I → Finset P) (U : Finset P)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℕ)
    (holes potential : Finset P → ℝ) (H V : ℝ) (hH : 0 < H) (hV : 0 < V)
    (hn : ∀ S, 0 ≤ holes S) (vn : ∀ S, 0 ≤ potential S)
    (hex : trial U p (fun A => afterCut line A t holes) ≤ H / 2)
    (vex : trial U p (fun A => afterCut line A t potential) ≤ V / 2) :
    ∃ S ⊆ U, (∀ j, (S ∩ line j).card ≤ t) ∧ holes S ≤ H ∧ potential S ≤ V := by
  let cost := fun S => holes S * H⁻¹ + potential S * V⁻¹
  have step (A : Finset P) : afterCut line A t cost =
      afterCut line A t holes * H⁻¹ + afterCut line A t potential * V⁻¹ := by
    simp only [afterCut, cost, mul_add, ←mul_assoc, sum_add_distrib, sum_mul]
  have total : trial U p (fun A => afterCut line A t cost) =
      trial U p (fun A => afterCut line A t holes) * H⁻¹ +
      trial U p (fun A => afterCut line A t potential) * V⁻¹ := by
    simp only [trial, step, mul_add, ←mul_assoc, sum_add_distrib, sum_mul]
  obtain ⟨S,hS,hcap,hcost⟩ := exists_cleaned_le_joint_average line U p hp hp' t cost
  have h1 := mul_le_mul_of_nonneg_right hex (inv_nonneg.mpr hH.le)
  have h2 := mul_le_mul_of_nonneg_right vex (inv_nonneg.mpr hV.le)
  have h3 := add_le_add h1 h2
  have safe : H/2 * H⁻¹ + V/2 * V⁻¹ = 1 := by field_simp; ring
  rw [safe] at h3
  rw [total] at hcost
  have h := hcost.trans h3
  dsimp only [cost] at h
  have hz := mul_nonneg (hn S) (inv_nonneg.mpr hH.le)
  have vz := mul_nonneg (vn S) (inv_nonneg.mpr hV.le)
  refine ⟨S,hS,hcap,?_,?_⟩
  · have hh : holes S / H ≤ 1 := by rw [div_eq_mul_inv]; linarith
    simpa using (div_le_iff hH).mp hh
  · have hv : potential S / V ≤ 1 := by rw [div_eq_mul_inv]; linarith
    simpa using (div_le_iff hV).mp hv

theorem afterCut_sum_eq (line : I → Finset P) (A : Finset P) (t : ℕ)
    {Z : Type*} (s : Finset Z) (f : Z → Finset P → ℝ) :
    afterCut line A t (fun S => ∑ z ∈ s, f z S) = ∑ z ∈ s, afterCut line A t (f z) := by
  simp only [afterCut, mul_sum]
  rw [sum_comm]

/-- Passing from one-line estimates to the bounded set required by
`Plane.complete_repair`. The second mean is for the clipped raw load, hence
it requires no independence between the potential and the uncovered lines. -/
theorem plane_seed {q : ℕ} (G : Plane q P) (U : Finset P)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℕ) (ε ω H V : ℝ)
    (hH : 0 < H) (hV : 0 < V) (hsub : ∀ J ∈ G.lines, J ⊆ U)
    (he : ∀ j : G.lines, trial U p (fun A =>
      afterCut (fun i : G.lines => i.val) A t (emptyIndicator j.val)) ≤ ε)
    (hw : (∑ s ∈ range (q+2), binomialMass (q+1) s p *
      ((4:ℝ)^(min s t) / 4^t)) ≤ ω)
    (hc1 : (G.lines.card : ℝ) * ε ≤ H / 2) (hc2 : (G.lines.card : ℝ) * ω ≤ V / 2) :
    ∃ S ⊆ U, (∀ J ∈ G.lines, (J ∩ S).card ≤ t) ∧
      ((G.holes S).card : ℝ) ≤ H ∧ G.potential t S ≤ V := by
  classical
  let line := fun i : G.lines => i.val
  have holes_sum (S : Finset P) : ((G.holes S).card : ℝ) =
      ∑ J ∈ G.lines, emptyIndicator J S := by
    simp only [emptyIndicator, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one,
      Plane.holes, card_eq_zero, inter_comm S]
  have hmean : trial U p (fun A => afterCut line A t (fun S => ((G.holes S).card : ℝ))) ≤
      H / 2 := by
    simp_rw [holes_sum, afterCut_sum_eq]
    rw [trial_sum_eq]
    apply le_trans (sum_le_sum (fun J hJ => he ⟨J,hJ⟩))
    simpa using hc1
  let clip := fun s : ℕ => (4:ℝ)^(min s t) / 4^t
  have jm (J : Finset P) (hJ : J ∈ G.lines) :
      trial U p (fun A => afterCut line A t (fun S => Plane.weight t S J)) ≤ ω := by
    calc
      _ ≤ trial U p (fun A => clip (A ∩ J).card) := by
        apply trial_mono hp hp'
        intro A _
        rw [← afterCut_const line A t (clip (A ∩ J).card)]
        apply afterCut_mono
        intro R hR
        have h1 := cleaned_cap line A t hR ⟨J,hJ⟩
        have h2 : (cleaned line A R ∩ J).card ≤ (A ∩ J).card :=
          card_le_card fun x hx => mem_inter.mpr
            ⟨cleaned_subset line A R (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
        unfold Plane.weight
        dsimp only [clip]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply pow_le_pow_right (by norm_num : (1:ℝ) ≤ 4)
        rw [inter_comm J]
        apply le_min h2 h1
      _ = trial J p (fun A => clip A.card) := trial_restrict (hsub J hJ) p (fun A => clip A.card)
      _ ≤ ω := by rw [trial_binomial, G.line_card J hJ]; exact hw
  have vmean : trial U p (fun A => afterCut line A t (G.potential t)) ≤ V/2 := by
    change trial U p (fun A => afterCut line A t
      (fun S => ∑ J ∈ G.lines, Plane.weight t S J)) ≤ V/2
    simp_rw [afterCut_sum_eq]
    rw [trial_sum_eq]
    exact (sum_le_sum jm).trans (by simpa using hc2)
  have nonnegative (S : Finset P) : 0 ≤ G.potential t S :=
    sum_nonneg fun _ _ => div_nonneg (by positivity) (by positivity)
  obtain ⟨S,hU,hcap,hs,hv⟩ := exists_cleaned_two_bounds line U p hp hp' t
    (fun S => ((G.holes S).card : ℝ)) (G.potential t) H V hH hV
    (fun _ => Nat.cast_nonneg _) nonnegative hmean vmean
  exact ⟨S,hU,fun J hJ => by simpa [line, inter_comm] using hcap ⟨J,hJ⟩,hs,hv⟩

#print axioms mark_fraction
#print axioms witness_mark_probability
#print axioms empty_bound_from_fixed_witness
#print axioms plane_seed

end Trim
end Erdos1159
