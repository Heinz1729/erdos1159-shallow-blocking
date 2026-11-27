import Atom
import Parameters

/-! The single-line sampling bounds for the selected projective-plane parameters. -/
namespace Erdos1159.Parameters
open Finset
open scoped BigOperators

private theorem local_estimates {q n : ℕ} (hq : 64 ≤ q)
    (hlo : q+1 ≤ 2*n) (hhi : n ≤ q+1) :
    (∀ w : ℕ, (∑ j ∈ range (n+1), ((j+w-t q:ℕ):ℝ)*binomialMass n j (p q))
      ≤ A0 q*Real.exp w) ∧
    (∑ j ∈ (range (n+1)).filter (fun j => t q < j), binomialMass n j (p q)) ≤ A0 q ∧
    (∑ j ∈ range (n+1), ((4:ℝ)^(min j (t q))/4^(t q))*binomialMass n j (p q))
      ≤ 4*A0 q := by
  have hprob := probability_bounds hq
  have hm : ((q:ℝ)+1)*p q = L q := by unfold p; field_simp
  have h1 : (q:ℝ)+1 ≤ 2*(n:ℝ) := by exact_mod_cast hlo
  have h2 : (n:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hhi
  apply binomial_line_estimates n (t q) (p q) (L q) hprob.1 hprob.2 (L_pos (by omega))
  · rw [←hm]
    exact mul_le_mul_of_nonneg_right h1 hprob.1
  · rw [←hm]
    exact mul_le_mul_of_nonneg_right h2 hprob.1

/-- Excess on the private points of a witness line. -/
theorem private_excess {q k n : ℕ} (hq : 64 ≤ q) (hk : k ≤ K q)
    (hl : q+1 ≤ n+k) (hu : n ≤ q) (w : ℕ) :
    (∑ j ∈ range (n+1), binomialMass n j (p q)*((j+w-t q:ℕ):ℝ)) ≤ A0 q*Real.exp w := by
  have hr := (K_bounds hq).2.2
  have h := (local_estimates (q:=q) (n:=n) hq (by omega) (by omega)).1 w
  simpa only [mul_comm (binomialMass n _ (p q))] using h

/-- Initially overloaded complete lines. -/
theorem full_tail {q : ℕ} (hq : 64 ≤ q) :
    (∑ j ∈ (range (q+2)).filter (fun j => t q < j), binomialMass (q+1) j (p q)) ≤ A0 q :=
  (local_estimates (q:=q) (n:=q+1) hq (by omega) le_rfl).2.1

/-- Expected clipped potential on a complete line. -/
theorem full_clipped {q : ℕ} (hq : 64 ≤ q) :
    (∑ s ∈ range (q+2), binomialMass (q+1) s (p q) *
      ((4:ℝ)^(min s (t q))/4^(t q))) ≤ 4*A0 q := by
  have h := (local_estimates (q:=q) (n:=q+1) hq (by omega) le_rfl).2.2
  simpa only [mul_comm (binomialMass (q+1) _ (p q))] using h

#print axioms private_excess
#print axioms full_tail
#print axioms full_clipped
end Erdos1159.Parameters
