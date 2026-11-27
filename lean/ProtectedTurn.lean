import Mathlib.Data.Finset.Card

namespace Erdos1159.ProtectedTurn
open Finset
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [DecidableEq P]

/-- Retire two layers, keep the common witnesses, then insert the two new
    layers. Every intermediate subset between the retained and final sets
    inherits both witness protection and the final upper load bound. -/
theorem exchange (inc : P → L → Prop) (R U V A B : Finset P) (T : Finset L)
    (q oldCap newCap : ℕ) (ruv : Disjoint R (U∪V)) (uv : Disjoint U V)
    (rab : Disjoint R (A∪B)) (ab : Disjoint A B)
    (su : U.card=q) (sv : V.card=q) (sa : A.card=q) (sb : B.card=q)
    (guard : ∀ l, (∃ p∈R∪(U∪V), inc p l) → ∃ p∈R, inc p l)
    (base : ∀ l, (R.filter (fun p => inc p l)).card≤oldCap)
    (add : ∀ l, ((A∪B).filter (fun p => inc p l)).card≤newCap)
    (hits : ∀ l∈T, ∃ p∈A∪B, inc p l) :
    (R∪(A∪B)).card=(R∪(U∪V)).card ∧
    (∀ l∈T, ∃ p∈R∪(A∪B), inc p l) ∧
    (∀ M : Finset P, R⊆M → M⊆R∪(A∪B) →
      (∀ l, (∃ p∈R∪(U∪V), inc p l) → ∃ p∈M, inc p l) ∧
      (∀ l, (M.filter (fun p => inc p l)).card≤oldCap+newCap)) := by
  classical
  refine ⟨?_,?_,?_⟩
  · rw [card_union_of_disjoint rab,card_union_of_disjoint ruv,card_union_of_disjoint ab,
      card_union_of_disjoint uv,su,sv,sa,sb]
  · intro l hl
    obtain ⟨p,hp,h⟩ := hits l hl
    exact ⟨p,mem_union_right _ hp,h⟩
  · intro M rM Mf
    constructor
    · intro l hl
      obtain ⟨p,hp,h⟩ := guard l hl
      exact ⟨p,rM hp,h⟩
    · intro l
      apply (card_le_card (filter_subset_filter (fun p => inc p l) Mf)).trans
      rw [filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add (base l) (add l))

#print axioms exchange
end Erdos1159.ProtectedTurn
