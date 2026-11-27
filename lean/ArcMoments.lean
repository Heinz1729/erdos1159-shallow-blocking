import RedeiBarrier
import GeometryPair
import Mathlib.Tactic

/-! Polarized incidence moments and joint holes of nearly arc-like layers. -/
namespace Erdos1159.ArcMoments
open Finset Configuration
open ProjectivePlane (order)
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

private noncomputable def I (p : P) (l : L) : ℝ := if p ∈ l then 1 else 0

private theorem mark (S : Finset P) (l : L) :
    (Sublog.lineLoad S l : ℝ) = ∑ p ∈ S, I p l := by
  classical
  unfold I Sublog.lineLoad
  rw [← sum_filter]
  simp

private theorem incidence_pair (p r : P) [DecidableEq P] :
    ∑ l : L, I p l * I r l = 1 + if p=r then (order P L : ℝ) else 0 := by
  classical
  by_cases h : p=r
  · subst r
    have e (l : L) : I p l * I p l = I p l := by unfold I; split_ifs <;> norm_num
    simp_rw [e]
    unfold I
    rw [← sum_filter]
    simp [GeometryPair.pencil_size,add_comm]
  · obtain ⟨m,hm,hu⟩ := HasLines.existsUnique_line P L p r h
    have e (l : L) : I p l * I r l = if l=m then 1 else 0 := by
      unfold I
      split_ifs <;> simp_all
    simp [e,h]

theorem mixed [DecidableEq P] (S T : Finset P) :
    ∑ l : L, (Sublog.lineLoad S l : ℝ)*Sublog.lineLoad T l =
      (S.card : ℝ)*T.card + (order P L : ℝ)*(S∩T).card := by
  classical
  have e (l : L) : (Sublog.lineLoad S l : ℝ)*Sublog.lineLoad T l =
      ∑ p ∈ S, ∑ r ∈ T, I p l * I r l := by
    rw [mark,mark,sum_mul]
    simp only [mul_sum]
  simp_rw [e]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ S, ∑ r ∈ T, (1 + if p=r then (order P L : ℝ) else 0) := by
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      simp_rw [incidence_pair]
    _ = ∑ p ∈ S, ((T.card : ℝ) + if p ∈ T then (order P L : ℝ) else 0) := by
      apply sum_congr rfl
      intro p _
      simp [sum_add_distrib]
    _ = _ := by
      rw [sum_add_distrib,← sum_filter]
      have h : S.filter (fun p => p ∈ T) = S ∩ T := by ext p; simp
      simp [h,nsmul_eq_mul,mul_comm]

private theorem total_one :
    (∑ _l : L, (1:ℝ)) = (order P L : ℝ)^2+order P L+1 := by
  simp [ProjectivePlane.card_lines P L]

theorem defect_zero (S : Finset P) (size : S.card=order P L+2) :
    ∑ l : L, (Sublog.lineLoad S l : ℝ)*((Sublog.lineLoad S l : ℝ)-2) = 0 := by
  have h (l : L) : (Sublog.lineLoad S l : ℝ)*((Sublog.lineLoad S l : ℝ)-2) =
      (Sublog.lineLoad S l : ℝ)^2 - 2*Sublog.lineLoad S l := by ring
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum,Sublog.first_moment,Sublog.second_moment,size]
  push_cast
  ring

theorem binary_load (S : Finset P) (size : S.card=order P L+2)
    (cap : ∀ l : L, Sublog.lineLoad S l≤2) (l : L) :
    Sublog.lineLoad S l=0 ∨ Sublog.lineLoad S l=2 := by
  have z := defect_zero (L:=L) S size
  have neg (m : L) (_ : m ∈ (univ : Finset L)) :
      (Sublog.lineLoad S m : ℝ)*((Sublog.lineLoad S m : ℝ)-2) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    exact sub_nonpos.mpr (by exact_mod_cast cap m)
  have e := (sum_eq_zero_iff_of_nonpos neg).mp z l (mem_univ _)
  rcases mul_eq_zero.mp e with a|a
  · left; exact_mod_cast a
  · right; exact_mod_cast sub_eq_zero.mp a

theorem deficit_product [DecidableEq P] (S T : Finset P)
    (s : S.card=order P L+2) (t : T.card=order P L+2) :
    ∑ l : L, (2-(Sublog.lineLoad S l : ℝ))*(2-(Sublog.lineLoad T l : ℝ)) =
      (order P L : ℝ)^2 - 4*order P L + (order P L : ℝ)*(S∩T).card := by
  have e (l : L) : (2-(Sublog.lineLoad S l : ℝ))*(2-(Sublog.lineLoad T l : ℝ)) =
      (Sublog.lineLoad S l:ℝ)*Sublog.lineLoad T l - 2*Sublog.lineLoad S l -
        2*Sublog.lineLoad T l + 4*1 := by ring
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    ← mul_sum,mixed,Sublog.first_moment,Sublog.first_moment,total_one,s,t]
  push_cast
  ring

theorem joint_arc_holes [DecidableEq P] (S T : Finset P)
    (s : S.card=order P L+2) (t : T.card=order P L+2)
    (a : ∀ l : L, Sublog.lineLoad S l≤2) (b : ∀ l : L, Sublog.lineLoad T l≤2) :
    4*((univ.filter (fun l : L => Sublog.lineLoad S l=0 ∧ Sublog.lineLoad T l=0)).card : ℝ) =
      (order P L : ℝ)^2 - 4*order P L + (order P L : ℝ)*(S∩T).card := by
  rw [← deficit_product S T s t]
  have e (l : L) : (2-(Sublog.lineLoad S l : ℝ))*(2-(Sublog.lineLoad T l : ℝ)) =
      if Sublog.lineLoad S l=0 ∧ Sublog.lineLoad T l=0 then (4:ℝ) else 0 := by
    rcases binary_load S s a l with h|h <;> rcases binary_load T t b l with i|i <;> norm_num [h,i]
  simp_rw [e]
  rw [← sum_filter]
  simp [mul_comm]

end Erdos1159.ArcMoments
