import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

namespace Erdos1159.ResidualChoice
open Finset
open scoped BigOperators

/-- Divide the current nonparallel holes by their intersection with a handoff
    line. If the exceptional and low-yield positions cannot account for all
    of these holes, some admissible position repairs more than k of them. -/
theorem large_fiber_after_exclusions {L P : Type*} [DecidableEq P]
    (holes : Finset L) (good bad : Finset P) (intercept : L → P)
    (k capacity : ℕ) (separate : Disjoint good bad)
    (onLine : ∀ l ∈ holes, intercept l ∈ good ∪ bad)
    (bounded : ∀ p ∈ bad, (holes.filter (fun l => intercept l = p)).card ≤ capacity)
    (many : good.card*k + bad.card*capacity < holes.card) :
    ∃ p ∈ good, k < (holes.filter (fun l => intercept l = p)).card := by
  classical
  by_contra! small
  have split := card_eq_sum_card_fiberwise onLine
  rw [sum_union separate] at split
  have sumGood := sum_le_sum (s:=good) small
  have sumBad := sum_le_sum (s:=bad) bounded
  simp only [sum_const,nsmul_eq_mul] at sumGood sumBad
  exact (not_le_of_gt many) (split.le.trans (Nat.add_le_add sumGood sumBad))

#print axioms large_fiber_after_exclusions
end Erdos1159.ResidualChoice
