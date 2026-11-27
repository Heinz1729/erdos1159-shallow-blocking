import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Erdos1159.SampleReuse
open Finset Real
open scoped BigOperators

/-- The cumulative ratio of actual gain to current average pencil degree.
    This applies to *every* schedule, including adversarial or adaptive ones. -/
theorem log_budget (h : ℕ → ℝ) (n : ℕ) (τ : ℝ) (_t : 0≤τ) (t1 : τ<1)
    (pos : ∀ i≤n, 0<h i) (decr : ∀ i<n, h (i+1)≤h i)
    (cap : ∀ i<n, (1-τ)*h i≤h (i+1)) :
    (1-τ)*(log (h 0)-log (h n)) ≤ ∑ i∈range n, (h i-h (i+1))/h i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have rest := ih (fun i hi => pos i (by omega)) (fun i hi => decr i (by omega)) (fun i hi => cap i (by omega))
    have hp := pos n (by omega)
    have hn := pos (n+1) (by omega)
    have monot := decr n (by omega)
    have keep := cap n (by omega)
    have step := log_le_sub_one_of_pos (div_pos hp hn)
    rw [log_div hp.ne' hn.ne'] at step
    have mul := mul_le_mul_of_nonneg_left step (sub_nonneg.mpr t1.le)
    have bound : (1-τ)*(h n/h (n+1)-1)≤(h n-h (n+1))/h n := by
      have allowed := mul_le_mul_of_nonneg_right keep (sub_nonneg.mpr monot)
      apply (le_div_iff hp).mpr
      apply (mul_le_mul_right hn).mp
      field_simp
      nlinarith only [allowed]
    rw [sum_range_succ]
    linarith only [rest,mul.trans bound]

/-- If gains come from single points of maximum task degree Q, then
    near a polynomial target the loss coefficient can be made close to one. -/
theorem polynomial_gain (h : ℕ → ℝ) (n : ℕ) (q γ Q L : ℝ)
    (qp : 0<q) (_gp : 0≤γ) (Qp : 0≤Q) (QL : Q<L)
    (floorH : ∀ i≤n, L≤h i) (decr : ∀ i<n, h (i+1)≤h i)
    (degree : ∀ i<n, h i-h (i+1)≤Q)
    (feasible : h n*q^γ≤h 0) :
    (1-Q/L)*γ*log q*q ≤ ∑ i∈range n, q*((h i-h (i+1))/h i) := by
  have lp : 0<L := Qp.trans_lt QL
  have tau := (div_lt_one lp).mpr QL
  have pos (i) (hi : i≤n) := lp.trans_le (floorH i hi)
  have cap (i) (hi : i<n) : (1-Q/L)*h i≤h (i+1) := by
    have dilate := mul_le_mul_of_nonneg_left (floorH i (by omega)) (div_nonneg Qp lp.le)
    have cancel : Q/L*L=Q := by field_simp
    rw [cancel] at dilate
    nlinarith only [dilate,degree i hi]
  have hstep := log_budget h n (Q/L) (div_nonneg Qp lp.le) tau pos decr cap
  have hh := pos n le_rfl
  have logarithm := Real.log_le_log (mul_pos hh (rpow_pos_of_pos qp γ)) feasible
  rw [log_mul hh.ne' (rpow_pos_of_pos qp γ).ne',log_rpow qp] at logarithm
  have scale := mul_le_mul_of_nonneg_left (show γ*log q≤log (h 0)-log (h n) by linarith only [logarithm])
    (sub_nonneg.mpr tau.le)
  rw [← mul_sum]
  nlinarith only [mul_le_mul_of_nonneg_left (scale.trans hstep) qp.le]

#print axioms log_budget
#print axioms polynomial_gain
end Erdos1159.SampleReuse
