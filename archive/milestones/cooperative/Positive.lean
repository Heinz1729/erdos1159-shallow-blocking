import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Erdos1159.Cooperative
open Finset

/-- Each task can register exactly q colored copies of available cells. Extra
copies pay for cells removed at high task degree. Two tasks which meet in at
most one physical cell share at most two registered choices. -/
theorem two_board_registration {P L : Type*} [DecidableEq P] [DecidableEq L]
    (T : Finset L) (line : L → Finset P) (bad reserve : Finset P) (q r : ℕ)
    (length : ∀ l ∈ T, (line l).card = q)
    (room : ∀ l ∈ T, 2 * (line l ∩ bad).card ≤ (line l ∩ reserve).card)
    (meet : ∀ l ∈ T, ∀ m ∈ T, l ≠ m → (line l ∩ line m).card ≤ 1)
    (rank : ∀ x, x ∉ bad → (T.filter (fun l => x ∈ line l)).card ≤ r) :
    ∃ choice : L → Finset (P ⊕ P),
      (∀ l ∈ T, (choice l).card = q ∧
        choice l ⊆ (line l \ bad).disjSum ((line l ∩ reserve) \ bad)) ∧
      (∀ l ∈ T, ∀ m ∈ T, l ≠ m → ((choice l) ∩ (choice m)).card ≤ 2) ∧
      (∀ s, (T.filter (fun l => s ∈ choice l)).card ≤ r) := by
  classical
  let board (l : L) := (line l \ bad).disjSum ((line l ∩ reserve) \ bad)
  have enough (l : L) (hl : l ∈ T) : q ≤ (board l).card := by
    have h₁ := card_sdiff_add_card_inter (line l) bad
    have h₂ := card_sdiff_add_card_inter (line l ∩ reserve) bad
    have h₃ : ((line l ∩ reserve) ∩ bad).card ≤ (line l ∩ bad).card := by
      apply card_le_card
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩
    have h₄ := room l hl
    have h₅ := length l hl
    simp only [board, card_disjSum]
    omega
  have select (l : L) : ∃ f ⊆ board l, l ∈ T → f.card = q := by
    by_cases h : l ∈ T
    · obtain ⟨f, hf, n⟩ := le_card_iff_exists_subset_card.mp (enough l h)
      exact ⟨f, hf, fun _ => n⟩
    · exact ⟨∅, empty_subset _, fun h' => (h h').elim⟩
  choose f hf hn using select
  refine ⟨f,fun l h => ⟨hn l h,hf l⟩,?_,?_⟩
  · intro l hl m hm ne
    let common := line l ∩ line m
    have sub : f l ∩ f m ⊆ common.disjSum common := by
      intro s hs
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hs
      have g₁ := hf l h₁
      have g₂ := hf m h₂
      cases s with
      | inl x =>
          simp only [board, inl_mem_disjSum, mem_sdiff] at g₁ g₂
          exact inl_mem_disjSum.mpr (mem_inter.mpr ⟨g₁.1,g₂.1⟩)
      | inr x =>
          simp only [board, inr_mem_disjSum, mem_sdiff, mem_inter] at g₁ g₂
          exact inr_mem_disjSum.mpr (mem_inter.mpr ⟨g₁.1.1,g₂.1.1⟩)
    have h := card_le_card sub
    simp only [card_disjSum] at h
    have small : common.card ≤ 1 := meet l hl m hm ne
    omega
  · intro s
    let x := Sum.elim id id s
    have valid (l : L) (hs : s ∈ f l) : x ∈ line l ∧ x ∉ bad := by
      have h := hf l hs
      cases s with
      | inl y => simpa [board,x] using h
      | inr y =>
          simp only [board,inr_mem_disjSum,mem_sdiff,mem_inter] at h
          exact ⟨h.1.1,h.2⟩
    by_cases b : x ∈ bad
    · have h : T.filter (fun l => s ∈ f l) = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro l hl
        exact (valid l (mem_filter.mp hl).2).2 b
      simp [h]
    · apply le_trans _ (rank x b)
      apply card_le_card
      intro l hl
      exact mem_filter.mpr ⟨(mem_filter.mp hl).1,(valid l (mem_filter.mp hl).2).1⟩

#print axioms two_board_registration

/-- Applying a variance budget to the actual residual lines discards few
exceptional lines and provides all q registered choices simultaneously on
the remaining ones. The geometric plane identities can be substituted for
the displayed second-moment input. -/
theorem adaptive_registration {P L : Type*} [DecidableEq P] [DecidableEq L]
    (T : Finset L) (line : L → Finset P) (bad reserve : Finset P) (q r K : ℕ)
    (μ E : ℝ) (mean : μ ≤ K)
    (variance : ∑ l ∈ T, (((line l ∩ bad).card : ℝ)-μ)^2 ≤ E)
    (length : ∀ l ∈ T, (line l).card = q)
    (reserveSize : ∀ l ∈ T, 2*K ≤ (line l ∩ reserve).card)
    (meet : ∀ l ∈ T, ∀ m ∈ T, l ≠ m → (line l ∩ line m).card ≤ 1)
    (rank : ∀ x, x ∉ bad → (T.filter (fun l => x ∈ line l)).card ≤ r) :
    ∃ exc ⊆ T, (exc.card : ℝ)*((K:ℝ)-μ)^2 ≤ E ∧
    ∃ choice : L → Finset (P ⊕ P),
      (∀ l ∈ T \ exc, (choice l).card = q ∧
        choice l ⊆ (line l \ bad).disjSum ((line l ∩ reserve) \ bad)) ∧
      (∀ l ∈ T \ exc, ∀ m ∈ T \ exc, l ≠ m → ((choice l) ∩ (choice m)).card ≤ 2) ∧
      (∀ s, ((T \ exc).filter (fun l => s ∈ choice l)).card ≤ r) := by
  classical
  let exc := T.filter fun l => K < (line l ∩ bad).card
  have sub : exc ⊆ T := filter_subset _ _
  have bound : (exc.card : ℝ)*((K:ℝ)-μ)^2 ≤ E := by
    calc
      _ = ∑ _l ∈ exc, ((K:ℝ)-μ)^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ l ∈ exc, (((line l ∩ bad).card : ℝ)-μ)^2 := by
        apply sum_le_sum
        intro l hl
        have h₀ : K < (line l ∩ bad).card := (mem_filter.mp hl).2
        have h₁ : (K:ℝ) ≤ ((line l ∩ bad).card : ℝ) := by exact_mod_cast h₀.le
        nlinarith [mul_nonneg (sub_nonneg.mpr h₁)
          (show 0 ≤ ((line l ∩ bad).card : ℝ)+(K:ℝ)-2*μ by linarith)]
      _ ≤ ∑ l ∈ T, (((line l ∩ bad).card : ℝ)-μ)^2 :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
      _ ≤ E := variance
  refine ⟨exc,sub,bound,?_⟩
  apply two_board_registration (T \ exc) line bad reserve q r
  · intro l hl
    exact length l (mem_sdiff.mp hl).1
  · intro l hl
    obtain ⟨inT, notExc⟩ := mem_sdiff.mp hl
    have small : (line l ∩ bad).card ≤ K := by
      by_contra h
      exact notExc (mem_filter.mpr ⟨inT,by omega⟩)
    exact (Nat.mul_le_mul_left 2 small).trans (reserveSize l inT)
  · intro l hl m hm
    exact meet l (mem_sdiff.mp hl).1 m (mem_sdiff.mp hm).1
  · intro x hx
    exact (card_le_card (filter_subset_filter _ (sdiff_subset _ _))).trans (rank x hx)

#print axioms adaptive_registration
end Erdos1159.Cooperative
