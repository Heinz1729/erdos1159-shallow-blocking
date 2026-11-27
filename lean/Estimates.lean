import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact finite-product exponential moment bounds for the blocking-set argument. -/

namespace Erdos1159
open Finset
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- Probability of sampling exactly `A` from `U` with independent inclusion
probabilities `p i`, when `A ⊆ U`. -/
noncomputable def sampleWeight (U A : Finset ι) (p : ι → ℝ) : ℝ :=
  (∏ i ∈ A, p i) * ∏ i ∈ U \ A, (1 - p i)

theorem sampleWeight_nonneg (U A : Finset ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) : 0 ≤ sampleWeight U A p :=
  mul_nonneg (prod_nonneg fun i _ => hp i)
    (prod_nonneg fun i _ => sub_nonneg.mpr (hp' i))

theorem sampling_total_weight (U : Finset ι) (p : ι → ℝ) :
    ∑ A ∈ U.powerset, sampleWeight U A p = 1 := by
  simp only [sampleWeight, ← Finset.prod_add]
  simp

/-- The exact moment generating function for weights on independent sampled
points, including weights greater than one at intersections of witness lines. -/
theorem sampling_mgf (U : Finset ι) (p w : ι → ℝ) :
    ∑ A ∈ U.powerset, sampleWeight U A p * Real.exp (∑ i ∈ A, w i) =
    ∏ i ∈ U, (1 - p i + p i * Real.exp (w i)) := by
  simp_rw [add_comm (1 - p _) (_ * _)]
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro A _
  simp only [sampleWeight, Real.exp_sum, Finset.prod_mul_distrib]
  ring

theorem sampling_mgf_le (U : Finset ι) (p w : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    ∑ A ∈ U.powerset, sampleWeight U A p * Real.exp (∑ i ∈ A, w i) ≤
    Real.exp (∑ i ∈ U, p i * (Real.exp (w i) - 1)) := by
  rw [sampling_mgf, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i _
    exact add_nonneg (sub_nonneg.mpr (hp' i)) (mul_nonneg (hp i) (Real.exp_pos _).le)
  · intro i _
    linarith [Real.add_one_le_exp (p i * (Real.exp (w i) - 1))]

/-- Exponential Markov bound on a finite independent Bernoulli product,
with no independence or moment assumptions left as hypotheses. -/
theorem sampling_tail (U : Finset ι) (p w : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (a : ℝ) :
    ∑ A ∈ U.powerset, (if a ≤ ∑ i ∈ A, w i then sampleWeight U A p else 0) ≤
    Real.exp ((∑ i ∈ U, p i * (Real.exp (w i) - 1)) - a) := by
  classical
  have term (A : Finset ι) :
      (if a ≤ ∑ i ∈ A, w i then sampleWeight U A p else 0) * Real.exp a ≤
      sampleWeight U A p * Real.exp (∑ i ∈ A, w i) := by
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (sampleWeight_nonneg _ _ _ hp hp')
    · simp [mul_nonneg (sampleWeight_nonneg U A p hp hp') (Real.exp_pos _).le]
  rw [Real.exp_sub, le_div_iff (Real.exp_pos a), Finset.sum_mul]
  exact (Finset.sum_le_sum fun A _ => term A).trans (sampling_mgf_le U p w hp hp')

/-- For an overloaded line, the chance of marking one specified sampled
point when keeping a uniform subset of size `t` admits this exponential bound. -/
theorem trimming_probability_le {h t : ℝ} (ht : 0 < t) (hh : t ≤ h) :
    (h - t) / h ≤ Real.exp (h - t) / t := by
  have d : h - t ≤ Real.exp (h-t) := by linarith [Real.add_one_le_exp (h-t)]
  calc
    (h-t)/h ≤ (h-t)/t := div_le_div_of_nonneg_left (sub_nonneg.mpr hh) ht hh
    _ ≤ _ := (div_le_div_right ht).mpr d

/-- In a weighted moment, multiplicities zero or one contribute exactly
`(e-1)m`. Only collisions require the term `exp k`. -/
theorem collision_mgf_le (U : Finset ι) (m : ι → ℕ) (k : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : ∀ i ∈ U, m i ≤ k) :
    ∑ A ∈ U.powerset, sampleWeight U A (fun _ => p) *
        Real.exp (∑ i ∈ A, (m i : ℝ)) ≤
    Real.exp (p * ((Real.exp 1 - 1) * (∑ i ∈ U, (m i : ℝ)) +
        ((U.filter fun i => 2 ≤ m i).card : ℝ) * Real.exp k)) := by
  classical
  apply (sampling_mgf_le U (fun _ => p) (fun i => (m i : ℝ)) (fun _ => hp)
    (fun _ => hp')).trans
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hp
  have pointwise (i : ι) (hi : i ∈ U) :
      Real.exp (m i : ℝ) - 1 ≤ (Real.exp 1 - 1) * (m i : ℝ) +
        (if 2 ≤ m i then Real.exp k else 0) := by
    by_cases hm : 2 ≤ m i
    · rw [if_pos hm]
      have hpos : 0 ≤ (Real.exp 1 - 1) * (m i : ℝ) :=
        mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by norm_num))) (Nat.cast_nonneg _)
      have hle : Real.exp (m i : ℝ) ≤ Real.exp (k : ℝ) :=
        Real.exp_le_exp.mpr (by exact_mod_cast hk i hi)
      linarith
    · have h : m i = 0 ∨ m i = 1 := by omega
      rcases h with h | h <;> simp [h]
  calc
    _ ≤ ∑ i ∈ U, ((Real.exp 1 - 1) * (m i : ℝ) +
        (if 2 ≤ m i then Real.exp k else 0)) := sum_le_sum pointwise
    _ = _ := by
      rw [sum_add_distrib, Finset.mul_sum, ← Finset.sum_filter]
      simp

/-- The multiplicative potential for a single adaptive Bernoulli step. -/
theorem correction_mgf_step {w p b : ℝ} (hw : 0 ≤ w) (hp : p ≤ b) :
    w * ((1-p) + p * Real.exp 1) ≤ w * Real.exp (b * (Real.exp 1 - 1)) := by
  apply mul_le_mul_of_nonneg_left _ hw
  have h := mul_le_mul_of_nonneg_right hp
    (sub_nonneg.mpr (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)))
  linarith [Real.add_one_le_exp (b * (Real.exp 1 - 1))]

/-- A concrete bound used when repairing holes. -/
theorem repair_union_factor_lt_one {u : ℝ} (hu : 4 ≤ u) :
    2 * Real.exp (10 - 3*u) < 1 := by
  have h : 2 < Real.exp (3*u - 10) :=
    lt_of_lt_of_le (by linarith : (2:ℝ) < (3*u - 10) + 1) (Real.add_one_le_exp _)
  rw [show 10 - 3*u = -(3*u - 10) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_iff (Real.exp_pos _), one_mul]
  exact h

end Erdos1159

#print axioms Erdos1159.sampling_tail
#print axioms Erdos1159.trimming_probability_le
#print axioms Erdos1159.collision_mgf_le
#print axioms Erdos1159.correction_mgf_step
#print axioms Erdos1159.repair_union_factor_lt_one
