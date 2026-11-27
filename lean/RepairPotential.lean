import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Averaging the cost of a single repair in a finite linear incidence system. -/

namespace Erdos1159

open Finset
open scoped BigOperators

variable {P : Type*} [DecidableEq P]

/-- Total weight of the given lines through the point `x`. -/
noncomputable def repairCost (others : Finset (Finset P)) (w : Finset P → ℝ)
    (x : P) : ℝ := ∑ J ∈ others, if x ∈ J then w J else 0

/-- Each other line contributes its weight at most once across all eligible points. -/
theorem sum_repairCost_le (eligible : Finset P) (others : Finset (Finset P))
    (w : Finset P → ℝ) (hw : ∀ J ∈ others, 0 ≤ w J)
    (hmeet : ∀ J ∈ others, (eligible ∩ J).card ≤ 1) :
    ∑ x ∈ eligible, repairCost others w x ≤ ∑ J ∈ others, w J := by
  unfold repairCost
  rw [sum_comm]
  apply sum_le_sum
  intro J hJ
  have count : ((eligible ∩ J).card : ℝ) ≤ 1 := by exact_mod_cast hmeet J hJ
  calc
    (∑ x ∈ eligible, if x ∈ J then w J else 0)
        = ((eligible ∩ J).card : ℝ) * w J := by
          rw [← sum_filter]
          simp only [filter_mem_eq_inter, sum_const, nsmul_eq_mul]
    _ ≤ 1 * w J := mul_le_mul_of_nonneg_right count (hw J hJ)
    _ = w J := one_mul _

/-- Some eligible point costs at most the total line weight divided by the
number of eligible points, including when weights vanish or points carry no cost. -/
theorem exists_low_cost_repair (eligible : Finset P) (others : Finset (Finset P))
    (w : Finset P → ℝ) (hne : eligible.Nonempty) (hw : ∀ J ∈ others, 0 ≤ w J)
    (hmeet : ∀ J ∈ others, (eligible ∩ J).card ≤ 1) :
    ∃ x ∈ eligible, eligible.card * repairCost others w x ≤ ∑ J ∈ others, w J := by
  apply exists_le_of_sum_le hne
  rw [← mul_sum, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_repairCost_le eligible others w hw hmeet)
    (Nat.cast_nonneg _)

#print axioms exists_low_cost_repair

/-- Iterating the one-step increase, with the recurrence required only for the
steps actually taken. -/
theorem iterate_repair_potential (W : ℕ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n : ℕ) (hstep : ∀ i < n, W (i+1) ≤ (1+b) * W i + a) :
    W n ≤ (1+b)^n * (W 0 + n*a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun i hi => hstep i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hfac : 0 ≤ 1+b := by linarith
    have hpow : 1 ≤ (1+b)^(n+1) := one_le_pow_of_one_le (by linarith) _
    calc
      W (n+1) ≤ (1+b)*W n+a := hstep n (Nat.lt_succ_self n)
      _ ≤ (1+b)*((1+b)^n*(W 0 + n*a)) + (1+b)^(n+1)*a := by
        apply add_le_add (mul_le_mul_of_nonneg_left hprev hfac)
        simpa using mul_le_mul_of_nonneg_right hpow ha
      _ = (1+b)^(n+1)*(W 0 + (n+1:ℕ)*a) := by
        push_cast
        rw [pow_succ]
        ring

#print axioms iterate_repair_potential

end Erdos1159
