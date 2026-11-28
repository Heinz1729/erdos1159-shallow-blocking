import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace Erdos1159.MovingHandoff
open Finset
variable {P : Type*} [DecidableEq P]

/-- Exactly the old lines that would lose their last point if D left now. -/
def debt (L : Finset (Finset P)) (S D : Finset P) : Finset (Finset P) :=
  L.filter (fun l => (l ∩ S).Nonempty ∧ Disjoint l (S \ D))

def privateLines (L : Finset (Finset P)) (S : Finset P) (x : P) : Finset (Finset P) :=
  L.filter (fun l => l ∩ S = {x})

theorem debt_iff (L : Finset (Finset P)) (S D A : Finset P) :
    (∀ l ∈ L, (l ∩ S).Nonempty → (l ∩ ((S \ D) ∪ A)).Nonempty) ↔
    ∀ l ∈ debt L S D, (l ∩ A).Nonempty := by
  classical
  constructor
  · intro cover l hl
    obtain ⟨inL,old,none⟩ := mem_filter.mp hl
    obtain ⟨x,hx⟩ := cover l inL old
    obtain ⟨hitLine,member⟩ := mem_inter.mp hx
    rcases mem_union.mp member with retained | fresh
    · exact (disjoint_left.mp none hitLine retained).elim
    · exact ⟨x,mem_inter.mpr ⟨hitLine,fresh⟩⟩
  · intro cover l hl old
    by_cases empty : Disjoint l (S \ D)
    · obtain ⟨x,hx⟩ := cover l (mem_filter.mpr ⟨hl,old,empty⟩)
      exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_union_right _ (mem_inter.mp hx).2⟩⟩
    · obtain ⟨x,hitLine,kept⟩ := not_disjoint_iff.mp empty
      exact ⟨x,mem_inter.mpr ⟨hitLine,mem_union_left _ kept⟩⟩

/-- Each nonsingleton debt line can be charged to a distinct ordered pair of donors. -/
theorem debt_charge (L : Finset (Finset P)) (S D : Finset P)
    (join : ∀ l ∈ L, ∀ m ∈ L, ∀ x ∈ l, ∀ y ∈ l, x ≠ y → x ∈ m → y ∈ m → l=m) :
    (debt L S D).card ≤ (∑ x ∈ D, (privateLines L S x).card) + D.card^2 := by
  classical
  let E := debt L S D
  let F := E.filter (fun l => ∃ x ∈ l ∩ S, ∃ y ∈ l ∩ S, x ≠ y)
  have reps (l : Finset P) (hl : l ∈ F) :
      ∃ p ∈ D ×ˢ D, p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 ≠ p.2 := by
    obtain ⟨hE,x,hx,y,hy,ne⟩ := mem_filter.mp hl
    have none := (mem_filter.mp hE).2.2
    have don {z : P} (hz : z ∈ l ∩ S) : z ∈ D := by
      by_contra outside
      exact disjoint_left.mp none (mem_inter.mp hz).1 (mem_sdiff.mpr ⟨(mem_inter.mp hz).2,outside⟩)
    exact ⟨(x,y),mk_mem_product (don hx) (don hy),(mem_inter.mp hx).1,(mem_inter.mp hy).1,ne⟩
  choose f hf using reps
  -- Use the map hitLine subtypes so no default point of P is needed.
  have pairBound : F.card ≤ D.card^2 := by
    let g : (l : ↥F) → ↥(D ×ˢ D) := fun l => ⟨f l l.property,(hf l l.property).1⟩
    have inj : Function.Injective g := by
      intro l m same
      have e : f l l.property = f m m.property := congrArg Subtype.val same
      obtain ⟨_,xl,yl,ne⟩ := hf l l.property
      obtain ⟨_,xm,ym,_⟩ := hf m m.property
      rw [←e] at xm ym
      exact Subtype.ext (join _ (mem_filter.mp (mem_filter.mp l.property).1).1 _
        (mem_filter.mp (mem_filter.mp m.property).1).1 _ xl _ yl ne xm ym)
    simpa [card_product,pow_two] using Fintype.card_le_of_injective g inj
  have sub : E ⊆ (D.biUnion (privateLines L S)) ∪ F := by
    intro l hl
    by_cases many : ∃ x ∈ l ∩ S, ∃ y ∈ l ∩ S, x ≠ y
    · exact mem_union_right _ (mem_filter.mpr ⟨hl,many⟩)
    obtain ⟨hL,nonempty,none⟩ := mem_filter.mp hl
    obtain ⟨x,hx⟩ := nonempty
    have xd : x ∈ D := by
      by_contra out
      exact disjoint_left.mp none (mem_inter.mp hx).1 (mem_sdiff.mpr ⟨(mem_inter.mp hx).2,out⟩)
    have eq : l ∩ S = {x} := by
      ext y
      simp only [mem_singleton]
      exact ⟨fun hy => Classical.byContradiction (fun ne => many ⟨y,hy,x,hx,ne⟩),fun e => e ▸ hx⟩
    exact mem_union_left _ (mem_biUnion.mpr ⟨x,xd,mem_filter.mpr ⟨hL,eq⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_biUnion_le) pairBound))

#print axioms debt_iff
#print axioms debt_charge

/-- An incoming point off the retiring batch's debts can only become
the unique witness of a previously empty line. -/
theorem private_after (L : Finset (Finset P)) (S D A : Finset P) (p : P)
    (fresh : p ∉ S) (off : ∀ l ∈ debt L S D, p ∉ l) :
    privateLines L ((S \ D) ∪ A) p ⊆ L.filter (fun l => p ∈ l ∧ Disjoint l S) := by
  classical
  intro l hl
  obtain ⟨inL,only⟩ := mem_filter.mp hl
  have exactOne : ∀ x, x ∈ l ∩ ((S \ D) ∪ A) ↔ x=p := by
    intro x; rw [only,mem_singleton]
  have hitLine := (mem_inter.mp ((exactOne p).mpr rfl)).1
  refine mem_filter.mpr ⟨inL,hitLine,disjoint_left.mpr ?_⟩
  intro x hxl hxS
  have none : Disjoint l (S \ D) := by
    apply disjoint_left.mpr
    intro z hzl hzret
    have eq := (exactOne z).mp (mem_inter.mpr ⟨hzl,mem_union_left _ hzret⟩)
    exact fresh (eq ▸ (mem_sdiff.mp hzret).1)
  exact off l (mem_filter.mpr ⟨inL,⟨x,mem_inter.mpr ⟨hxl,hxS⟩⟩,none⟩) hitLine

#print axioms private_after

/-- Actual debts at the next withdrawal, with a freshly chosen guard and named
lines whose unique witnesses must be handed off. All counts are finite. -/
theorem next_debts (L : Finset (Finset P)) (S D A W : Finset P) (k : ℕ)
    (join : ∀ l ∈ L, ∀ m ∈ L, ∀ x ∈ l, ∀ y ∈ l, x ≠ y → x ∈ m → y ∈ m → l=m)
    (fresh : ∀ p ∈ W, p ∉ S)
    (off : ∀ p ∈ W, ∀ l ∈ debt L S D, p ∉ l)
    (degree : ∀ p ∈ W, (L.filter (fun l => p ∈ l ∧ Disjoint l S)).card ≤ k) :
    let T := (S \ D) ∪ A
    (debt L T W).card ≤ W.card*k + W.card^2 ∧
    (∀ p ∈ W, ∀ l ∈ privateLines L T p, l ∈ debt L T W) := by
  dsimp only
  constructor
  · apply (debt_charge L _ W join).trans
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _p ∈ W, k := sum_le_sum (fun p hp => (card_le_card
        (private_after L S D A p (fresh p hp) (off p hp))).trans (degree p hp))
      _ = _ := by simp
  · intro p hp l hl
    obtain ⟨inL,unique⟩ := mem_filter.mp hl
    have present : p ∈ l ∩ ((S \ D) ∪ A) := by rw [unique]; simp
    apply mem_filter.mpr
    refine ⟨inL,⟨p,present⟩,disjoint_left.mpr ?_⟩
    intro z hzl hz
    have eq : z=p := by
      have hz' := mem_inter.mpr ⟨hzl,(mem_sdiff.mp hz).1⟩
      rw [unique,mem_singleton] at hz'
      exact hz'
    exact (mem_sdiff.mp hz).2 (eq.symm ▸ hp)

#print axioms next_debts
end Erdos1159.MovingHandoff
