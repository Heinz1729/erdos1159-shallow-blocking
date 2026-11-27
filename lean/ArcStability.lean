import ArcMoments

namespace Erdos1159.ArcMoments
open Finset Configuration
open ProjectivePlane (order)
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

private theorem charge (u v : ℕ) :
    2*((2-(u:ℝ))*(2-(v:ℝ))) ≤
    (if u=0 ∧ v=0 then (8:ℝ) else 0) +
    ((u:ℝ)*((u:ℝ)-2) + if u=1 then (5:ℝ) else 0) +
    ((v:ℝ)*((v:ℝ)-2) + if v=1 then (5:ℝ) else 0) := by
  by_cases h : 4≤u+v
  · have pos : (4:ℝ)≤(u:ℝ)+v := by exact_mod_cast h
    split_ifs <;> nlinarith only [sq_nonneg ((u:ℝ)-v),pos]
  · have a : u≤3 := by omega
    have b : v≤3 := by omega
    interval_cases u <;> interval_cases v <;> norm_num

/-- Stability without any intersection cap. A pair with few ordinary lines
    must leave a positive fraction of all lines empty. -/
theorem stable_holes [DecidableEq P] (S T : Finset P)
    (s : S.card=order P L+2) (t : T.card=order P L+2) :
    2*((order P L : ℝ)^2-4*order P L+(order P L:ℝ)*(S∩T).card) ≤
      8*((univ.filter (fun l : L => Sublog.lineLoad S l=0 ∧ Sublog.lineLoad T l=0)).card : ℝ) +
      5*((univ.filter (fun l : L => Sublog.lineLoad S l=1)).card : ℝ) +
      5*((univ.filter (fun l : L => Sublog.lineLoad T l=1)).card : ℝ) := by
  classical
  have b := sum_le_sum (s:=univ) (fun (l : L) _ => charge (Sublog.lineLoad S l) (Sublog.lineLoad T l))
  rw [← mul_sum,deficit_product S T s t] at b
  simp only [sum_add_distrib,defect_zero S s,defect_zero T t,zero_add] at b
  simp only [← sum_filter,sum_const,nsmul_eq_mul] at b
  linarith only [b]

/-- Third correlation determines the common holes of three (q+2)-arcs.
    Taking the first as a seed restricts the counted holes to genuine seed holes. -/
theorem parity_test [DecidableEq P] (A B C : Finset P)
    (sa : A.card=order P L+2) (sb : B.card=order P L+2) (sc : C.card=order P L+2)
    (a : ∀ l : L, Sublog.lineLoad A l≤2) (b : ∀ l : L, Sublog.lineLoad B l≤2)
    (c : ∀ l : L, Sublog.lineLoad C l≤2) :
    8*((univ.filter (fun l : L => Sublog.lineLoad A l=0 ∧ Sublog.lineLoad B l=0 ∧
            Sublog.lineLoad C l=0)).card : ℝ) +
      (∑ l : L, ((Sublog.lineLoad A l:ℝ)-1)*((Sublog.lineLoad B l:ℝ)-1)*((Sublog.lineLoad C l:ℝ)-1)) =
      (order P L:ℝ)^2-8*order P L+1+
        (order P L:ℝ)*((A∩B).card+(A∩C).card+(B∩C).card:ℝ) := by
  classical
  let u (X : Finset P) (l : L) : ℝ := Sublog.lineLoad X l
  have h (l : L) :
      (if Sublog.lineLoad A l=0 ∧ Sublog.lineLoad B l=0 ∧ Sublog.lineLoad C l=0 then (8:ℝ) else 0) +
      (u A l-1)*(u B l-1)*(u C l-1) =
      u A l*u B l + u A l*u C l + u B l*u C l -
        3*u A l-3*u B l-3*u C l + 7*1 := by
    rcases binary_load A sa a l with i|i <;> rcases binary_load B sb b l with j|j <;>
      rcases binary_load C sc c l with k|k <;> norm_num [u,i,j,k]
  have z := sum_congr (s₁:=univ) rfl (fun (l : L) _ => h l)
  dsimp only [u] at z
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,mixed,Sublog.first_moment,
    ← sum_filter,sum_const,card_univ,nsmul_eq_mul,ProjectivePlane.card_lines P L,sa,sb,sc] at z
  push_cast at z
  linarith only [z]

#print axioms stable_holes
#print axioms parity_test
end Erdos1159.ArcMoments
