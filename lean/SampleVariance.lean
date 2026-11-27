import SparseGainCover
import Mathlib.Tactic

namespace Erdos1159.SampleReuse
open Finset GridRepair PencilKernel
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [DecidableEq L]

abbrev deg (R : Finset L) (a : L → Equiv.Perm (Fin q)) (z : Cell q) :=
  (through R (BoardLines a) z).card

private noncomputable def flag (a : L → Equiv.Perm (Fin q)) (l : L) (z : Cell q) : ℝ :=
  if z∈graph (a l) then 1 else 0

private theorem as_sum (R : Finset L) (a : L → Equiv.Perm (Fin q)) (z : Cell q) :
    (deg R a z : ℝ) = ∑ l∈R, flag a l z := by
  classical
  unfold flag
  rw [← sum_filter]
  simp only [deg,through,BoardLines,sum_const,nsmul_eq_mul,mul_one]

private theorem mark_sum (a : L → Equiv.Perm (Fin q)) (l : L) :
    (∑ z, flag a l z) = q := by
  classical
  unfold flag
  rw [← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,graph_card]

theorem total (R : Finset L) (a : L → Equiv.Perm (Fin q)) :
    (∑ z, (deg R a z : ℝ))=(R.card:ℝ)*q := by
  simp_rw [as_sum]
  rw [sum_comm]
  simp only [mark_sum,sum_const,nsmul_eq_mul]

theorem second (R : Finset L) (a : L → Equiv.Perm (Fin q))
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) :
    (∑ z, (deg R a z : ℝ)^2) ≤ (R.card:ℝ)*(R.card+q) := by
  classical
  have one (l m : L) :
      (∑ z, flag a l z * flag a m z) ≤ 1 + if l=m then (q:ℝ) else 0 := by
    by_cases eq : l=m
    · subst m
      have idem (z) : flag a l z*flag a l z=flag a l z := by unfold flag; split_ifs <;> norm_num
      simp only [idem,mark_sum,if_true]; linarith
    · have bound : ((graph (a l))∩(graph (a m))).card≤1 := by
        apply card_le_one.mpr
        intro x hx y hy
        simp only [Finset.mem_inter,GridRepair.mem_graph] at hx hy
        have r := unique l m eq x.1 y.1 (hx.1.trans hx.2.symm) (hy.1.trans hy.2.symm)
        exact Prod.ext r (hx.1.symm.trans ((congrArg (a l) r).trans hy.1))
      have e (z : Cell q) : flag a l z*flag a m z =
          if z∈graph (a l) ∩ graph (a m) then (1:ℝ) else 0 := by
        unfold flag; simp only [mem_inter]; split_ifs <;> simp_all
      simp_rw [e]
      rw [← sum_filter]
      simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,eq,if_false,add_zero]
      exact_mod_cast bound
  have sqr (z) : (deg R a z : ℝ)^2=∑ l∈R, ∑ m∈R, flag a l z*flag a m z := by
    rw [as_sum,sq,sum_mul]
    simp only [mul_sum]
  simp_rw [sqr]
  rw [sum_comm]
  calc
    _ ≤ ∑ l∈R, ∑ m∈R, (1+if l=m then (q:ℝ) else 0) := by
      apply sum_le_sum
      intro l _
      rw [sum_comm]
      exact sum_le_sum (fun m _ => one l m)
    _ = ∑ _l∈R, ((R.card:ℝ)+q) := by
      apply sum_congr rfl
      intro l hl
      simp [sum_add_distrib,hl]
    _ = _ := by simp only [sum_const,nsmul_eq_mul]

/-- Dual incidence variance on the affine board, from pairwise line
    intersection alone. This is uniform for post hoc families of real misses. -/
theorem variance (R : Finset L) (a : L → Equiv.Perm (Fin q))
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) :
    (∑ z, ((q:ℝ)*deg R a z - R.card)^2) ≤ (q:ℝ)^3*R.card := by
  have h (z) : ((q:ℝ)*deg R a z-R.card)^2 =
      (q:ℝ)^2*(deg R a z:ℝ)^2-(2*(q:ℝ)*R.card)*(deg R a z:ℝ)+(R.card:ℝ)^2 := by ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,total]
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  have s := mul_le_mul_of_nonneg_left (second R a unique) (sq_nonneg (q:ℝ))
  nlinarith only [s]

noncomputable def irregular (R : Finset L) (a : L → Equiv.Perm (Fin q)) (η : ℝ) : Finset (Cell q) :=
  univ.filter (fun z => η * R.card < |(q:ℝ)*deg R a z - R.card|)

theorem crowd (R : Finset L) (a : L → Equiv.Perm (Fin q)) (η : ℝ) (hη : 0≤η)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (hr : 0<R.card) :
    ((irregular R a η).card : ℝ)*η^2*R.card ≤ (q:ℝ)^3 := by
  have h := variance R a unique
  have z : ∑ _v∈irregular R a η, (η*R.card)^2 ≤
      ∑ v : Cell q, ((q:ℝ)*deg R a v-R.card)^2 := by
    apply (sum_le_sum (g:=fun v => ((q:ℝ)*deg R a v -R.card)^2) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    intro v hv
    have hl := (mem_filter.mp hv).2
    exact (pow_le_pow_left (by positivity) hl.le 2).trans_eq (sq_abs _)
  simp only [sum_const,nsmul_eq_mul] at z
  have pos : 0<(R.card:ℝ) := by exact_mod_cast hr
  apply (mul_le_mul_right pos).mp
  nlinarith only [z.trans h]

#print axioms variance
#print axioms crowd
end Erdos1159.SampleReuse
