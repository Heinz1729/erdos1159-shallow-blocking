import RepairPotential
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Deterministic repair of a bounded set in a finite linear incidence structure. -/
namespace Erdos1159

open Finset
open scoped BigOperators

/-- The two incidence properties of a projective plane used by the repair. -/
structure Plane (q : ℕ) (P : Type*) [DecidableEq P] where
  lines : Finset (Finset P)
  line_card : ∀ J ∈ lines, J.card = q + 1
  meet_le_one : ∀ J ∈ lines, ∀ H ∈ lines, J ≠ H → (J ∩ H).card ≤ 1

namespace Plane

variable {q : ℕ} {P : Type*} [DecidableEq P]

def holes (G : Plane q P) (S : Finset P) : Finset (Finset P) :=
  G.lines.filter fun J => (J ∩ S).card = 0

noncomputable def weight (t : ℕ) (S J : Finset P) : ℝ :=
  (4 : ℝ) ^ (J ∩ S).card / 4 ^ t

noncomputable def potential (G : Plane q P) (t : ℕ) (S : Finset P) : ℝ :=
  ∑ J ∈ G.lines, weight t S J

private theorem weight_nonneg (t : ℕ) (S J : Finset P) : 0 ≤ weight t S J := by
  unfold weight
  positivity

private theorem hit_insert (S J : Finset P) (x : P) (hx : x ∉ S) (hJ : x ∈ J) :
    (J ∩ insert x S).card = (J ∩ S).card + 1 := by
  rw [inter_insert_of_mem hJ, card_insert_of_not_mem]
  exact fun h => hx (mem_inter.mp h).2

private theorem potential_insert (G : Plane q P) (t : ℕ) (S : Finset P)
    (x : P) (hx : x ∉ S) :
    G.potential t (insert x S) = G.potential t S + 3 * repairCost G.lines (weight t S) x := by
  unfold potential repairCost
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro J _
  unfold weight
  by_cases hJ : x ∈ J
  · rw [hit_insert S J x hx hJ, if_pos hJ, pow_succ]
    ring
  · rw [inter_insert_of_not_mem hJ, if_neg hJ]
    ring

/-- A single repair strictly reduces the number of empty lines and preserves the cap. -/
theorem repair_step (G : Plane q P) (S J : Finset P) (t : ℕ)
    (hq : 0 < q) (ht : 0 < t) (hJ : J ∈ G.holes S)
    (hcap : ∀ H ∈ G.lines, (H ∩ S).card ≤ t)
    (hsmall : G.potential t S < (q : ℝ) / 2) :
    ∃ x ∈ J, S ⊆ insert x S ∧
      (∀ H ∈ G.lines, (H ∩ insert x S).card ≤ t) ∧
      (G.holes (insert x S)).card < (G.holes S).card ∧
      G.potential t (insert x S) ≤ (1 + 6 / (q : ℝ)) * G.potential t S + 3 / 4^t := by
  classical
  obtain ⟨hJline,hJempty⟩ := mem_filter.mp hJ
  let sat := G.lines.filter fun H => (H ∩ S).card = t
  let bad := sat.biUnion fun H => J ∩ H
  let eligible := J \ bad
  have hsat : (sat.card : ℝ) ≤ G.potential t S := by
    calc
      (sat.card : ℝ) = ∑ H ∈ sat, weight t S H := by
        have hw : ∀ H ∈ sat, weight t S H = 1 := by
          intro H h
          simp [weight, (mem_filter.mp h).2]
        simp [sum_congr rfl hw]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun H _ _ => weight_nonneg _ _ _)
  have hbad : bad.card ≤ sat.card := by
    have bound := card_biUnion_le_card_mul sat (fun H => J ∩ H) 1 (by
      intro H hH
      obtain ⟨hline,hs⟩ := mem_filter.mp hH
      apply G.meet_le_one J hJline H hline
      rintro rfl
      omega)
    simpa [bad] using bound
  have helig : (q : ℝ) / 2 ≤ eligible.card := by
    have hn : J.card ≤ eligible.card + bad.card := card_le_card_sdiff_add_card
    rw [G.line_card J hJline] at hn
    have hnr : (q : ℝ) + 1 ≤ eligible.card + bad.card := by exact_mod_cast hn
    have hbr : (bad.card : ℝ) ≤ sat.card := by exact_mod_cast hbad
    linarith
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : eligible.Nonempty := by
    apply card_pos.mp
    exact_mod_cast (show (0 : ℝ) < eligible.card by linarith)
  obtain ⟨x,hx,hcost⟩ := exists_low_cost_repair eligible (G.lines.erase J) (weight t S) hn
    (fun H _ => weight_nonneg _ _ _) (by
      intro H hH
      apply le_trans (card_le_card (inter_subset_inter_right (sdiff_subset J bad)))
      exact G.meet_le_one J hJline H (mem_erase.mp hH).2 (Ne.symm (mem_erase.mp hH).1))
  obtain ⟨hxJ,hxgood⟩ := mem_sdiff.mp hx
  have hxS : x ∉ S := by
    intro hxS
    have := card_pos.mpr (show (J ∩ S).Nonempty from ⟨x, mem_inter.mpr ⟨hxJ,hxS⟩⟩)
    omega
  refine ⟨x,hxJ,subset_insert x S,?_,?_,?_⟩
  · intro H hH
    by_cases h : x ∈ H
    · rw [hit_insert S H x hxS h]
      have hlt : (H ∩ S).card ≠ t := by
        intro he
        exact hxgood (mem_biUnion.mpr ⟨H,mem_filter.mpr ⟨hH,he⟩,mem_inter.mpr ⟨hxJ,h⟩⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (hcap H hH) hlt)
    · rw [inter_insert_of_not_mem h]
      exact hcap H hH
  · have hincl : G.holes (insert x S) ⊆ (G.holes S).erase J := by
      intro H hH
      obtain ⟨hline,he⟩ := mem_filter.mp hH
      apply mem_erase.mpr
      constructor
      · rintro rfl
        rw [hit_insert S H x hxS hxJ] at he
        omega
      · apply mem_filter.mpr
        refine ⟨hline,?_⟩
        have hle := card_le_card (inter_subset_inter_left (s := H) (subset_insert x S))
        omega
    exact lt_of_le_of_lt (card_le_card hincl) (card_erase_lt_of_mem hJ)
  · let cost := repairCost (G.lines.erase J) (weight t S) x
    have hc0 : 0 ≤ cost := by
      dsimp only [cost, repairCost]
      exact sum_nonneg fun H _ => by split_ifs <;> first | exact weight_nonneg _ _ _ | exact le_rfl
    have hothers : (∑ H ∈ G.lines.erase J, weight t S H) ≤ G.potential t S :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun H _ _ => weight_nonneg _ _ _)
    have hc1 : (q : ℝ)/2 * cost ≤ G.potential t S :=
      (mul_le_mul_of_nonneg_right helig hc0).trans (hcost.trans hothers)
    have hc2 : cost ≤ 2 / (q : ℝ) * G.potential t S := by
      rw [div_mul_eq_mul_div, le_div_iff hqr]
      linarith [mul_comm (q : ℝ) cost]
    have hsplit : repairCost G.lines (weight t S) x = cost + 1 / 4^t := by
      dsimp only [cost, repairCost]
      rw [← sum_erase_add _ _ hJline]
      simp [repairCost, hxJ, weight, hJempty]
    rw [potential_insert G t S x hxS, hsplit]
    calc
      _ ≤ G.potential t S + 3 * ((2 / (q : ℝ)) * G.potential t S + 1 / 4^t) := by linarith only [hc2]
      _ = _ := by ring

/-- A finite induction through every original hole, given an upper bound for the
potential envelope at each prefix. -/
theorem complete_repair_of_budget (G : Plane q P) (S : Finset P) (t : ℕ)
    (hq : 0 < q) (ht : 0 < t) (hcap : ∀ J ∈ G.lines, (J ∩ S).card ≤ t)
    (budget : ∀ i ≤ (G.holes S).card, (1 + 6 / (q : ℝ))^i *
      (G.potential t S + (i : ℝ) * (3 / 4^t)) < q / 2) :
    ∃ T : Finset P, S ⊆ T ∧ ∀ J ∈ G.lines, 1 ≤ (J ∩ T).card ∧ (J ∩ T).card ≤ t := by
  classical
  let M := (G.holes S).card
  let a : ℝ := 3 / 4^t
  let f : ℝ := 1 + 6 / (q : ℝ)
  let B (i : ℕ) := f^i * (G.potential t S + i*a)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hf : 1 ≤ f := by
    dsimp [f]
    exact le_add_of_nonneg_right (by positivity)
  have hf0 : 0 ≤ f := by linarith
  have hW : 0 ≤ G.potential t S := sum_nonneg fun J _ => weight_nonneg _ _ _
  have hB (i : ℕ) : 0 ≤ B i := by dsimp [B]; positivity
  have stepB (i : ℕ) : f * B i + a ≤ B (i+1) := by
    have hfa : 1*a ≤ f^(i+1)*a := mul_le_mul_of_nonneg_right (one_le_pow_of_one_le hf _) ha
    dsimp [B]
    push_cast
    rw [pow_succ] at hfa ⊢
    linarith only [hfa]
  have walk : ∀ i ≤ M, ∃ T : Finset P, S ⊆ T ∧
      (∀ J ∈ G.lines, (J ∩ T).card ≤ t) ∧ (G.holes T).card ≤ M-i ∧ G.potential t T ≤ B i := by
    intro i
    induction i with
    | zero => intro _; exact ⟨S,Subset.rfl,hcap,by simp [M],by simp [B]⟩
    | succ i ih =>
      intro hi
      have hi' : i ≤ M := by omega
      obtain ⟨T,hST,hTcap,hnum,hpot⟩ := ih hi'
      by_cases hdone : (G.holes T).card = 0
      · refine ⟨T,hST,hTcap,by omega,?_⟩
        have hprod := mul_le_mul_of_nonneg_right hf (hB i)
        exact hpot.trans (le_trans (by linarith only [hprod,ha]) (stepB i))
      · obtain ⟨J,hJ⟩ := card_pos.mp (Nat.pos_of_ne_zero hdone)
        obtain ⟨x,_,hTT,hnewcap,hfewer,hnewpot⟩ := G.repair_step T J t hq ht hJ hTcap
          (lt_of_le_of_lt hpot (budget i hi'))
        exact ⟨insert x T,hST.trans hTT,hnewcap,by omega,
          hnewpot.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hpot hf0) a).trans (stepB i))⟩
  obtain ⟨T,hST,hT,hzero,_⟩ := walk M le_rfl
  have hempty : G.holes T = ∅ := card_eq_zero.mp (by omega)
  refine ⟨T,hST,fun J hJ => ⟨?_,hT J hJ⟩⟩
  by_contra! hz
  have hmem : J ∈ G.holes T := mem_filter.mpr ⟨hJ,by omega⟩
  simp [hempty] at hmem

/-- The numerical bound keeping every prefix of the greedy repair below half the order. -/
theorem repair_budget {q t i : ℕ} {w : ℝ} (hq : 0 < q) (ht : 64 ≤ t)
    (hi : i ≤ 8*q) (hw0 : 0 ≤ w) (hw : w ≤ 20*(q:ℝ)*Real.exp (-64)) :
    (1+6/(q:ℝ))^i * (w+(i:ℝ)*(3/4^t)) < (q:ℝ)/2 := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hir : (i:ℝ) ≤ 8*(q:ℝ) := by exact_mod_cast hi
  have hpow : (1+6/(q:ℝ))^i ≤ Real.exp 48 := by
    calc
      _ ≤ (Real.exp (6/(q:ℝ)))^i := pow_le_pow_left (by positivity)
        (by linarith only [Real.add_one_le_exp (6/(q:ℝ))]) i
      _ = Real.exp ((i:ℝ) * (6/(q:ℝ))) := (Real.exp_nat_mul _ i).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [← mul_div_assoc, div_le_iff hqr]; linarith)
  have he1 : Real.exp 1 ≤ 4 := by
    have h := Real.abs_exp_sub_one_le (x := 1) (by norm_num)
    rw [abs_one] at h
    linarith only [(abs_le.mp h).2]
  have h64 : Real.exp 64 ≤ (4:ℝ)^t := by
    calc
      _ = (Real.exp 1)^64 := by convert Real.exp_nat_mul (1:ℝ) 64 using 1 <;> norm_num
      _ ≤ (4:ℝ)^64 := pow_le_pow_left (Real.exp_pos _).le he1 _
      _ ≤ _ := pow_le_pow_right (by norm_num) ht
  have hrecip : 1/(4:ℝ)^t ≤ Real.exp (-64) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) h64
  have hbase : w + (i:ℝ)*(3/4^t) ≤ 44*(q:ℝ)*Real.exp (-64) := by
    have h₁ := mul_le_mul_of_nonneg_left hrecip (Nat.cast_nonneg i : (0:ℝ) ≤ i)
    have h₂ := mul_le_mul_of_nonneg_right hir (Real.exp_pos (-64)).le
    calc
      _ = w + 3*((i:ℝ)*(1/4^t)) := by ring
      _ ≤ 20*(q:ℝ)*Real.exp (-64) + 3*(8*(q:ℝ)*Real.exp (-64)) :=
        add_le_add hw (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by norm_num))
      _ = _ := by ring
  have he16 : (88:ℝ) < Real.exp 16 := by
    have h : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    calc
      (88:ℝ) < (2:ℝ)^16 := by norm_num
      _ ≤ (Real.exp 1)^16 := pow_le_pow_left (by norm_num) h _
      _ = _ := by convert (Real.exp_nat_mul (1:ℝ) 16).symm using 1 <;> norm_num
  have he : Real.exp 48 * Real.exp (-64) = 1/Real.exp 16 := by
    rw [← Real.exp_add, show (48:ℝ) + -64 = -16 by norm_num, Real.exp_neg, one_div]
  calc
    _ ≤ Real.exp 48 * (44*(q:ℝ)*Real.exp (-64)) :=
      mul_le_mul hpow hbase (by positivity) (Real.exp_pos _).le
    _ = (44*(q:ℝ))/Real.exp 16 := by rw [← mul_one_div, ← he]; ring
    _ < _ := (div_lt_iff (Real.exp_pos _)).mpr (by nlinarith only [mul_lt_mul_of_pos_left he16 hqr])

/-- A cap-preserving repair of all holes from the two simultaneous bounds (4). -/
theorem complete_repair (G : Plane q P) (S : Finset P) (t : ℕ)
    (hq : 64 ≤ q) (ht : 64 ≤ t) (hcap : ∀ J ∈ G.lines, (J ∩ S).card ≤ t)
    (hh : (G.holes S).card ≤ 8*q)
    (hw : G.potential t S ≤ 20*(q:ℝ)*Real.exp (-64)) :
    ∃ T : Finset P, S ⊆ T ∧ ∀ J ∈ G.lines, 1 ≤ (J ∩ T).card ∧ (J ∩ T).card ≤ t := by
  apply G.complete_repair_of_budget S t (by omega) (by omega) hcap
  intro i hi
  exact repair_budget (by omega) ht (hi.trans hh)
    (sum_nonneg fun J _ => weight_nonneg _ _ _) hw

#print axioms complete_repair

end Plane
end Erdos1159
