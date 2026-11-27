import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Erdos1159.PatchCover

open Finset Function
open scoped BigOperators

/-- A square residual board with at most d forbidden cells in each row and
    column admits a full matching when n ≥ 2d. -/
theorem dense_completion {P : Type*} [Fintype P] [DecidableEq P]
    (good : P → Finset P) (d : ℕ) (enough : 2*d ≤ Fintype.card P)
    (rows : ∀ x, Fintype.card P ≤ (good x).card+d)
    (cols : ∀ y, (univ.filter (fun x => y ∉ good x)).card ≤ d) :
    ∃ f : P ≃ P, ∀ x, f x ∈ good x := by
  classical
  have hall : ∀ S : Finset P, S.card ≤ (S.biUnion good).card := by
    intro S
    by_cases hsmall : S.card ≤ d
    · rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
      · simp [h]
      have hs : good x ⊆ S.biUnion good :=
        fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩
      have hle := card_le_card hs
      have hr := rows x
      omega
    · have hAll : S.biUnion good = univ := by
        apply eq_univ_of_forall
        intro y
        by_contra hy
        have hs : S ⊆ univ.filter (fun x => y ∉ good x) := by
          intro x hx
          exact mem_filter.mpr ⟨mem_univ _, fun h => hy (mem_biUnion.mpr ⟨x,hx,h⟩)⟩
        exact hsmall ((card_le_card hs).trans (cols y))
      rw [hAll,card_univ]
      exact card_le_univ S
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' good).mp hall
  exact ⟨Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩,hf⟩

/-- The free rows and free columns are indexed by the same finite subtype
    using any provisional bijection. Repair just this subboard. -/
theorem extend_fixed {P : Type*} [Fintype P] [DecidableEq P]
    (initial : P ≃ P) (free : Finset P) (good : P → Finset P) (d : ℕ)
    (anchor : ∀ x ∉ free, initial x ∈ good x)
    (enough : 2*d ≤ free.card)
    (rows : ∀ x : free, free.card ≤
      (univ.filter (fun y : free => initial y ∈ good x)).card+d)
    (cols : ∀ y : free, (univ.filter (fun x : free => initial y ∉ good x)).card ≤ d) :
    ∃ f : P ≃ P, (∀ x ∉ free, f x = initial x) ∧ ∀ x, f x ∈ good x := by
  classical
  let allowed (x : free) := univ.filter (fun y : free => initial y ∈ good x)
  have col : ∀ y : free, (univ.filter (fun x : free => y ∉ allowed x)).card ≤ d := by
    intro y
    simpa [allowed] using cols y
  obtain ⟨g,hg⟩ := dense_completion allowed d (by simpa using enough)
    (fun x => by simpa [allowed] using rows x) col
  let change (x : P) : P := if h : x ∈ free then (g ⟨x,h⟩ : P) else x
  have outside (x : P) (hx : x ∉ free) : change x=x := by simp [change,hx]
  have inside (x : P) (hx : x ∈ free) : change x=(g ⟨x,hx⟩ : P) := by simp [change,hx]
  have inj : Injective change := by
    intro x y h
    by_cases hx : x ∈ free <;> by_cases hy : y ∈ free
    · rw [inside x hx,inside y hy] at h
      exact congrArg Subtype.val (g.injective (Subtype.ext h))
    · rw [inside x hx,outside y hy] at h
      exact False.elim (hy (h ▸ (g ⟨x,hx⟩).property))
    · rw [outside x hx,inside y hy] at h
      exact False.elim (hx (h.symm ▸ (g ⟨y,hy⟩).property))
    · simpa only [outside x hx,outside y hy] using h
  let e : P ≃ P := Equiv.ofBijective change ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨e.trans initial,fun x hx => congrArg initial (outside x hx), ?_⟩
  intro x
  change initial (change x) ∈ good x
  by_cases hx : x ∈ free
  · rw [inside x hx]
    exact (mem_filter.mp (hg ⟨x,hx⟩)).2
  · rw [outside x hx]
    exact anchor x hx

section Rectangles
variable {R C : Type*} [Fintype R] [DecidableEq R] [DecidableEq C]

attribute [local instance] Classical.propDecidable

/-- The two local forbidden degrees use only the B by g(B) subboard. -/
structure LocalDegree (g : R ≃ C) (B : Finset R) (bad : R → C → Prop) (d : ℕ) : Prop where
  row : ∀ x : B, (univ.filter (fun y : B => bad x (g y))).card ≤ d
  col : ∀ y : B, (univ.filter (fun x : B => bad x (g y))).card ≤ d

def changeRows (f g : R ≃ C) : Finset R := univ.filter (fun x => f x ≠ g x)

/-- A repaired permutation avoids every forbidden square and fixes all rows
outside the chosen block. The Hamming bound is part of the conclusion. -/
structure Repaired (g f : R ≃ C) (B : Finset R) (bad : R → C → Prop) : Prop where
  outside : ∀ x ∉ B, f x = g x
  clean : ∀ x, ¬bad x (f x)
  moves : (changeRows f g).card ≤ B.card

theorem patch_permutation (g : R ≃ C) (B : Finset R) (bad : R → C → Prop) (d : ℕ)
    (safe : ∀ x ∉ B, ¬bad x (g x)) (enough : 2*d ≤ B.card)
    (degree : LocalDegree g B bad d) : ∃ f : R ≃ C, Repaired g f B bad := by
  classical
  let good := fun x : R => univ.filter (fun y : R => ¬bad x (g y))
  have row (x : B) : B.card ≤
      (univ.filter (fun y : B => Equiv.refl R y ∈ good x)).card+d := by
    let clear := univ.filter (fun y : B => Equiv.refl R y ∈ good x)
    let blocked := univ.filter (fun y : B => bad x (g y))
    have cover : (univ : Finset B) ⊆ clear ∪ blocked := by
      intro y _
      by_cases hy : bad x (g y)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hy⟩)
      · exact mem_union_left _ (by simp [clear,good,hy])
    have ub := ((card_le_card cover).trans (card_union_le clear blocked)).trans
      (Nat.add_le_add_left (degree.row x) clear.card)
    simpa only [card_univ,Fintype.card_coe] using ub
  obtain ⟨p,hp,hgood⟩ := extend_fixed (Equiv.refl R) B good d
    (fun x hx => by simpa [good] using safe x hx) enough row
    (fun y => by simpa [good] using degree.col y)
  let f := p.trans g
  have outside (x) (hx : x ∉ B) : f x = g x := congrArg g (hp x hx)
  refine ⟨f,outside,fun x => (mem_filter.mp (hgood x)).2,card_le_card ?_⟩
  intro x hx
  exact Classical.byContradiction (fun h => (mem_filter.mp hx).2 (outside x h))

private theorem filter_enlarge {A : Type*} [Fintype A] [DecidableEq A]
    (p s t : A → Prop) (h : ∀ x, t x → p x ∨ s x)
    (unique : ∀ x y, s x → s y → x = y) :
    (univ.filter t).card ≤ (univ.filter p).card + 1 := by
  classical
  have sub : univ.filter t ⊆ univ.filter p ∪ univ.filter s := by
    intro x hx
    rcases h x (mem_filter.mp hx).2 with hp | hs
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hs⟩)
  have small : (univ.filter s).card ≤ 1 := card_le_one.mpr
    (fun x hx y hy => unique x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_left small _)

/-- Forbidding any subset of another permutation graph increases both
restricted degrees by at most one. -/
theorem add_graph {g : R ≃ C} {B : Finset R} {bad : R → C → Prop} {d : ℕ}
    (degree : LocalDegree g B bad d) (p : R ≃ C)
    (newbad : R → C → Prop) (sub : ∀ x y, newbad x y → bad x y ∨ y=p x) :
    LocalDegree g B newbad (d+1) := by
  classical
  constructor
  · intro x
    exact (filter_enlarge (fun y : B => bad x (g y)) (fun y : B => g y = p x)
      (fun y : B => newbad x (g y)) (fun y => sub x (g y))
      (fun a b ha hb => Subtype.ext (g.injective (ha.trans hb.symm)))).trans
        (Nat.add_le_add_right (degree.row x) 1)
  · intro y
    exact (filter_enlarge (fun x : B => bad x (g y)) (fun x : B => g y = p x)
      (fun x : B => newbad x (g y)) (fun x => sub x (g y))
      (fun a b ha hb => Subtype.ext (p.injective (ha.symm.trans hb)))).trans
        (Nat.add_le_add_right (degree.col y) 1)

/-- Two repairs on possibly different blocks. Initially the two layers need
only be disjoint where both rows are frozen. Their final graphs are disjoint
everywhere. Every initial witness on either frozen part survives. -/
theorem patch_two (g h : R ≃ C) (B E : Finset R) (bad : R → C → Prop) (d e : ℕ)
    (safeg : ∀ x ∉ B, ¬bad x (g x)) (safeh : ∀ x ∉ E, ¬bad x (h x))
    (apart : ∀ x ∉ B, x ∉ E → g x ≠ h x)
    (budgetg : 2*(d+1) ≤ B.card) (budgeth : 2*(e+1) ≤ E.card)
    (degG : LocalDegree g B bad d) (degH : LocalDegree h E bad e) :
    ∃ f j : R ≃ C, Repaired g f B bad ∧ Repaired h j E bad ∧
      (∀ x, f x ≠ j x) ∧
      (∀ (line : R → C → Prop), ((∃ x ∉ B, line x (g x)) ∨
        (∃ x ∉ E, line x (h x))) → ∃ x, line x (f x) ∨ line x (j x)) := by
  classical
  let first := fun (x : R) (y : C) => bad x y ∨ x ∉ E ∧ y = h x
  obtain ⟨f,hf⟩ := patch_permutation g B first (d+1)
    (fun x hx hit => hit.elim (safeg x hx) (fun p => apart x hx p.1 p.2))
    budgetg (add_graph degG h first (fun _ _ hit => hit.imp_right And.right))
  let second := fun (x : R) (y : C) => bad x y ∨ y = f x
  obtain ⟨j,hj⟩ := patch_permutation h E second (e+1)
    (fun x hx hit => hit.elim (safeh x hx) (fun eq => hf.clean x (Or.inr ⟨hx,eq.symm⟩)))
    budgeth (add_graph degH f second (fun _ _ hit => hit))
  refine ⟨f,j,⟨hf.outside,fun x hit => hf.clean x (Or.inl hit),hf.moves⟩,
    ⟨hj.outside,fun x hit => hj.clean x (Or.inl hit),hj.moves⟩,
    fun x eq => hj.clean x (Or.inr eq.symm),?_⟩
  intro line old
  rcases old with ⟨x,hx,hline⟩ | ⟨x,hx,hline⟩
  · exact ⟨x,Or.inl ((hf.outside x hx).symm ▸ hline)⟩
  · exact ⟨x,Or.inr ((hj.outside x hx).symm ▸ hline)⟩

/-- Every monitored line gains at most one point per changed row, and
reversing this inequality also bounds how many old hits can be lost. -/
theorem monitor_stability {f g : R ≃ C} {B : Finset R} {bad : R → C → Prop}
    (repair : Repaired g f B bad) (line : R → C → Prop) :
    let newHits := (univ.filter (fun x => line x (f x))).card
    let oldHits := (univ.filter (fun x => line x (g x))).card
    newHits ≤ oldHits+B.card ∧ oldHits ≤ newHits+B.card := by
  classical
  let newSet := univ.filter (fun x => line x (f x))
  let oldSet := univ.filter (fun x => line x (g x))
  have up : newSet ⊆ oldSet ∪ B := by
    intro x hx
    by_cases h : x ∈ B
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
        repair.outside x h ▸ (mem_filter.mp hx).2⟩)
  have down : oldSet ⊆ newSet ∪ B := by
    intro x hx
    by_cases h : x ∈ B
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
        (repair.outside x h).symm ▸ (mem_filter.mp hx).2⟩)
  exact ⟨(card_le_card up).trans (card_union_le _ _),
    (card_le_card down).trans (card_union_le _ _)⟩

end Rectangles
#print axioms patch_permutation
#print axioms add_graph
#print axioms patch_two
#print axioms monitor_stability
end Erdos1159.PatchCover
