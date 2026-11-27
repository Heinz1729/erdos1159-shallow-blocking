import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace Erdos1159.PencilKernel
open Finset
variable {P L : Type*} [Fintype P] [DecidableEq P] [DecidableEq L]

/-- Degree in the input task family, measured at an allowable cell. -/
def through (T : Finset L) (pts : L → Finset P) (x : P) : Finset L :=
  T.filter (fun l => x ∈ pts l)

/-- The algorithm extracts the centers from the tasks, without a supplied cover. -/
def centers (T : Finset L) (pts : L → Finset P) (s : ℕ) : Finset P :=
  univ.filter (fun x => s < (through T pts x).card)

/-- Lines still unhit after all extracted centers are frozen. -/
def residual (T : Finset L) (pts : L → Finset P) (F : Finset P) : Finset L :=
  T.filter (fun l => Disjoint F (pts l))

/-- The dual point-line-cover kernel. The input's small cover can have arbitrary
    axis loads and arbitrary collinearities. -/
theorem kernel (T : Finset L) (pts : L → Finset P) (W : Finset P) (s : ℕ)
    (size : W.card ≤ s) (covers : ∀ t ∈ T, ∃ x ∈ W, x ∈ pts t)
    (linear : ∀ l ∈ T, ∀ m ∈ T, l ≠ m → ∀ x ∈ pts l, ∀ y ∈ pts l,
      x ∈ pts m → y ∈ pts m → x=y) :
    centers T pts s ⊆ W ∧ (residual T pts (centers T pts s)).card ≤
      (s-(centers T pts s).card)*s := by
  classical
  let F := centers T pts s
  have forced : F ⊆ W := by
    intro p hp
    by_contra miss
    let pencil := through T pts p
    let pair := fun w => pencil.filter (fun l => w ∈ pts l)
    have one (w) (hw : w∈W) : (pair w).card≤1 := by
      apply card_le_one.mpr
      intro l hl m hm
      obtain ⟨hlp,hlw⟩ := mem_filter.mp hl
      obtain ⟨hmp,hmw⟩ := mem_filter.mp hm
      obtain ⟨hTl,hpl⟩ := mem_filter.mp hlp
      obtain ⟨hTm,hpm⟩ := mem_filter.mp hmp
      by_contra ne
      have e := linear l hTl m hTm ne p hpl w hlw hpm hmw
      exact miss (e.symm ▸ hw)
    have sub : pencil ⊆ W.biUnion pair := by
      intro l hl
      obtain ⟨w,hw,hw'⟩ := covers l (mem_filter.mp hl).1
      exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hl,hw'⟩⟩
    have atMost : pencil.card ≤ W.card := by
      simpa using (card_le_card sub).trans (card_biUnion_le_card_mul W pair 1 one)
    exact (not_lt_of_ge (atMost.trans size)) (mem_filter.mp hp).2
  refine ⟨forced,?_⟩
  have sub : residual T pts F ⊆ (W \ F).biUnion (through T pts) := by
    intro l hl
    obtain ⟨hlT,disj⟩ := mem_filter.mp hl
    obtain ⟨w,hw,hit⟩ := covers l hlT
    exact mem_biUnion.mpr ⟨w,mem_sdiff.mpr ⟨hw,fun h => disjoint_left.mp disj h hit⟩,
      mem_filter.mpr ⟨hlT,hit⟩⟩
  have light (w) (hw : w∈W \ F) : (through T pts w).card≤s := by
    by_contra! h
    exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have residualSize := (card_le_card sub).trans (card_biUnion_le_card_mul (W \ F) _ s light)
  rw [card_sdiff forced] at residualSize
  exact residualSize.trans (Nat.mul_le_mul_right s (Nat.sub_le_sub_right size _))

/-- Rich centers are supported on a task, including when the threshold is zero. -/
theorem center_supported (T : Finset L) (pts : L → Finset P) (s : ℕ) {p : P}
    (hp : p∈centers T pts s) : ∃ t∈T, p∈pts t := by
  have pos := lt_of_le_of_lt (Nat.zero_le s) (mem_filter.mp hp).2
  obtain ⟨t,ht⟩ := card_pos.mp pos
  exact ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2⟩

#print axioms kernel
#print axioms center_supported
end Erdos1159.PencilKernel
