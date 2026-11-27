import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exponential tilting of a finite binomial distribution, including its endpoints. -/

namespace Erdos1159

open Finset
open scoped BigOperators

noncomputable def binomialMass (n k : ℕ) (p : ℝ) : ℝ :=
  n.choose k * p^k * (1-p)^(n-k)

/-- Tilting by `r^k` preserves the binomial family and changes its parameter
to `r*p / (1+(r-1)*p)`. -/
theorem binomial_tilt_at (n k : ℕ) (hk : k ≤ n) (p r : ℝ)
    (hz : 1+(r-1)*p ≠ 0) :
    r^k * binomialMass n k p =
    (1+(r-1)*p)^n * binomialMass n k (r*p/(1+(r-1)*p)) := by
  let z := 1+(r-1)*p
  change r^k * binomialMass n k p = z^n * binomialMass n k (r*p/z)
  have hzn : z ≠ 0 := hz
  have hq : 1-r*p/z = (1-p)/z := by
    apply (eq_div_iff hzn).mpr
    field_simp [hzn]
    dsimp [z]
    ring
  have hn : z^n = z^k * z^(n-k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  unfold binomialMass
  rw [hq,hn,div_pow,div_pow,mul_pow]
  field_simp [hzn]
  ring

/-- An arbitrary test procedure can be inserted into the tilted expectation.
Indicators give tail probabilities and positive-part functions give overshoot moments. -/
theorem binomial_tilt_expectation (n : ℕ) (p r : ℝ) (f : ℕ → ℝ)
    (hz : 1+(r-1)*p ≠ 0) :
    (∑ k ∈ range (n+1), r^k * binomialMass n k p * f k) =
    (1+(r-1)*p)^n * ∑ k ∈ range (n+1),
      binomialMass n k (r*p/(1+(r-1)*p)) * f k := by
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [binomial_tilt_at n k (Nat.le_of_lt_succ (mem_range.mp hk)) p r hz, mul_assoc]

/-- For exponential tilting, the normalizer stays positive on the whole
probability interval; no exclusion of `p = 0` or `p = 1` is needed. -/
theorem binomial_exp_tilt (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (f : ℕ → ℝ) :
    (∑ k ∈ range (n+1), Real.exp (k:ℝ) * binomialMass n k p * f k) =
    (1+(Real.exp 1-1)*p)^n * ∑ k ∈ range (n+1),
      binomialMass n k (Real.exp 1*p/(1+(Real.exp 1-1)*p)) * f k := by
  have h : 0 ≤ (Real.exp 1 - 1)*p :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by norm_num))) hp
  have pow_exp (k : ℕ) : Real.exp (k:ℝ) = (Real.exp 1)^k := by
    rw [← Real.exp_nat_mul]
    simp
  simpa only [pow_exp] using binomial_tilt_expectation n p (Real.exp 1) f (by linarith)

#print axioms binomial_exp_tilt

/-- On the shifted tail, uniform control of the tilted atom reduces every
nonnegative weighted overshoot to a finite exponentially damped sum. -/
theorem weighted_binomial_tail (n k : ℕ) (J : Finset ℕ) (p M : ℝ) (hp : 0 ≤ p)
    (f : ℕ → ℝ) (hf : ∀ j ∈ J, 0 ≤ f j) (hsupp : ∀ j ∈ J, k+j ≤ n)
    (hatom : ∀ j ∈ J, binomialMass n (k+j)
      (Real.exp 1*p/(1+(Real.exp 1-1)*p)) ≤ M) :
    ∑ j ∈ J, f j * binomialMass n (k+j) p ≤
      (1+(Real.exp 1-1)*p)^n * Real.exp (-(k:ℝ)) * M *
        ∑ j ∈ J, f j * Real.exp (-(j:ℝ)) := by
  let z := 1+(Real.exp 1-1)*p
  let q := Real.exp 1*p/z
  have hprod : 0 ≤ (Real.exp 1-1)*p :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by norm_num))) hp
  have hz : 0 < z := by dsimp [z]; linarith
  change _ ≤ z^n * Real.exp (-(k:ℝ)) * M * _
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have ht : Real.exp ((k+j:ℕ):ℝ) * binomialMass n (k+j) p =
      z^n * binomialMass n (k+j) q := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      binomial_tilt_at n (k+j) (hsupp j hj) p (Real.exp 1) hz.ne'
  have hb : binomialMass n (k+j) p =
      Real.exp (-(k:ℝ)) * Real.exp (-(j:ℝ)) * (z^n * binomialMass n (k+j) q) := by
    rw [← ht, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, Nat.cast_add]
    rw [show -(k:ℝ) + -(j:ℝ) + (k+j) = 0 by ring, Real.exp_zero, one_mul]
  have hnonneg : 0 ≤ f j * Real.exp (-(k:ℝ)) * Real.exp (-(j:ℝ)) * z^n :=
    mul_nonneg (mul_nonneg (mul_nonneg (hf j hj) (Real.exp_pos _).le) (Real.exp_pos _).le)
      (pow_nonneg hz.le _)
  calc
    _ = (f j * Real.exp (-(k:ℝ)) * Real.exp (-(j:ℝ)) * z^n) *
        binomialMass n (k+j) q := by rw [hb]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hatom j hj) hnonneg).trans_eq (by ring)

#print axioms weighted_binomial_tail

end Erdos1159
