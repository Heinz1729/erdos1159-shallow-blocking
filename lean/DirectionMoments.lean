import ArcMoments

namespace Erdos1159.DirectionReuse
open Finset Configuration
open ProjectivePlane (order)
open Sublog (lineLoad)
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

noncomputable def exterior (A : Finset P) : Finset L :=
  univ.filter (fun l => lineLoad A l=0)

theorem exterior_count (A : Finset P) (sz : A.card=order P L+2)
    (cap : ∀ l : L, lineLoad A l≤2) :
    2*((exterior A : Finset L).card:ℝ) = (order P L:ℝ)^2-order P L := by
  classical
  have e (l : L) : (if lineLoad A l=0 then (2:ℝ) else 0) = 2-(lineLoad A l:ℝ) := by
    rcases ArcMoments.binary_load A sz cap l with h|h <;> norm_num [h]
  have z := sum_congr (s₁:=univ) rfl (fun (l : L) _ => e l)
  rw [← sum_filter,sum_sub_distrib,Sublog.first_moment,sz] at z
  simp only [sum_const,nsmul_eq_mul,card_univ,ProjectivePlane.card_lines P L] at z
  push_cast at z
  unfold exterior
  linarith only [z]

theorem exterior_mass [DecidableEq P] (A B : Finset P) (sz : A.card=order P L+2)
    (cap : ∀ l : L, lineLoad A l≤2) :
    2*(∑ l ∈ (exterior A : Finset L), (lineLoad B l:ℝ)) =
      (order P L:ℝ)*((B.card:ℝ)-(A∩B).card) := by
  classical
  have e (l : L) : (if lineLoad A l=0 then 2*(lineLoad B l:ℝ) else 0) =
      2*(lineLoad B l:ℝ)-(lineLoad A l:ℝ)*lineLoad B l := by
    rcases ArcMoments.binary_load A sz cap l with h|h <;> norm_num [h]
  have z := sum_congr (s₁:=univ) rfl (fun (l : L) _ => e l)
  rw [← sum_filter,sum_sub_distrib,← mul_sum,← mul_sum,ArcMoments.mixed,Sublog.first_moment,sz] at z
  push_cast at z
  unfold exterior
  linarith only [z]

theorem exterior_through (A : Finset P) (sz : A.card=order P L+2)
    (cap : ∀ l : L, lineLoad A l≤2) (p : P) (out : p∉A) :
    2*((((exterior A : Finset L).filter (fun l => p∈l)).card):ℝ)=order P L := by
  classical
  have z := exterior_mass A {p} sz cap
  have inter : A∩{p}=∅ := by ext; simp; aesop
  have load (l : L) : (lineLoad {p} l:ℝ) = if p∈l then (1:ℝ) else 0 := by
    by_cases pl : p∈l <;> simp [lineLoad,filter_singleton,pl]
  simp_rw [load] at z
  rw [← sum_filter,inter] at z
  simpa using z

end Erdos1159.DirectionReuse
