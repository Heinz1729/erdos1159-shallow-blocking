import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Erdos1159.SparsePotential
open Finset
open scoped BigOperators

/-- An allowed point whose incidental load and multiplicative potential
    increase are both bounded by the averaging step. The task's own hit is
    excluded from the potential. All inequalities use exact integers. -/
theorem choose_step {P L : Type*} [DecidableEq P] [DecidableEq L]
    (A : Finset P) (M : Finset L) (t : L) (inc : L → P → Prop)
    [∀ l, DecidablePred (inc l)] (w : L → ℕ) (a : ℕ) (nonempty : A.Nonempty)
    (unique : ∀ l ∈ M, l ≠ t → (A.filter (inc l)).card ≤ 1) :
    ∃ x ∈ A,
      A.card * (∑ l ∈ (M.erase t).filter (fun l => inc l x), w l) ≤ ∑ l ∈ M, w l ∧
      A.card * (∑ l ∈ M, if l ≠ t ∧ inc l x then a * w l else w l) ≤
        (A.card + (a-1)) * (∑ l ∈ M, w l) := by
  classical
  let load (x : P) := ∑ l ∈ M, if l ≠ t ∧ inc l x then w l else 0
  let total := ∑ l ∈ M, w l
  have combined : ∑ x ∈ A, load x ≤ total := by
    change (∑ x ∈ A, ∑ l ∈ M, if l ≠ t ∧ inc l x then w l else 0) ≤ ∑ l ∈ M, w l
    rw [sum_comm]
    apply sum_le_sum
    intro l hl
    by_cases dif : l ≠ t
    · simp only [ne_eq, dif, not_false_eq_true, true_and]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      simpa using Nat.mul_le_mul_right (w l) (unique l hl dif)
    · simp [dif]
  obtain ⟨x, hx, light⟩ : ∃ x ∈ A, A.card * load x ≤ total := by
    by_contra! none
    have strict : (∑ _x ∈ A, total) < ∑ x ∈ A, A.card * load x :=
      sum_lt_sum_of_nonempty nonempty fun x hx => none x hx
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at strict
    exact strict.not_le (Nat.mul_le_mul_left A.card combined)
  have form : (M.erase t).filter (fun l => inc l x) = M.filter (fun l => l ≠ t ∧ inc l x) := by
    ext l
    simp [and_assoc, and_left_comm, and_comm]
  refine ⟨x, hx, ?_, ?_⟩
  · simpa only [form, sum_filter, load, total] using light
  · have update : (∑ l ∈ M, if l ≠ t ∧ inc l x then a * w l else w l) ≤
          total + (a-1) * load x := by
      dsimp [total, load]
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro l _
      by_cases hit : l ≠ t ∧ inc l x
      · cases a with
        | zero => simp [hit]
        | succ a => simp [hit, Nat.succ_mul, Nat.add_comm]
      · simp [hit]
    calc
      _ ≤ A.card * (total + (a-1) * load x) := Nat.mul_le_mul_left _ update
      _ = A.card * total + (a-1) * (A.card * load x) := by ring
      _ ≤ A.card * total + (a-1) * total :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ light) _
      _ = (A.card + (a-1)) * total := by ring

#print axioms choose_step
end Erdos1159.SparsePotential
