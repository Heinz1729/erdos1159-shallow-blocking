import Mathlib.Data.Finset.Card

namespace Erdos1159.TwoLayer
open Finset

variable {P : Type*} [DecidableEq P]

def load (S l : Finset P) : ℕ := (S ∩ l).card

private theorem mono {S T : Finset P} (st : S ⊆ T) (l : Finset P) :
    load S l ≤ load T l := by
  apply card_le_card
  intro x hx
  exact mem_inter.mpr ⟨st (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩

private theorem subadd (S T l : Finset P) : load (S∪T) l ≤ load S l + load T l := by
  unfold load
  rw [union_inter_distrib_right]
  exact card_union_le _ _

/-- The first alternative is an observed exceptional direction. The second
covers ordinary slopes and the line at infinity; the third covers verticals.
G is the retained graph together with the chosen point at infinity. -/
def Profile (G D B l : Finset P) (s : ℕ) : Prop :=
  (load G l ≤ s ∧ load D l ≤ s ∧ load B l = 1) ∨
  (load G l = 1 ∧ load D l ≤ 1 ∧ load B l ≤ s) ∨
  (1 ≤ load G l ∧ load G l ≤ 2 ∧ load D l ≤ 1 ∧ load B l ≤ 1)

structure Exchange (G D B : Finset P) (lines : Finset (Finset P)) (q s : ℕ) : Prop where
  initialSize : (G ∪ D).card = 2*q+1
  finalSize : (G ∪ B).card = 2*q
  inserted : (B \ (G∪D)).card = q-2
  removed : (D \ (G∪B)).card = q-1
  peakSize : ((G∪D)∪B).card = 3*q-1
  finalBounds : ∀ l ∈ lines, 1 ≤ load (G∪B) l ∧ load (G∪B) l ≤ s+1
  install : ∀ I ⊆ B, ∀ l ∈ lines,
    load (G∪D) l ≤ load ((G∪D)∪I) l ∧ load ((G∪D)∪I) l ≤ 2*s+1
  retire : ∀ J ⊆ D, ∀ l ∈ lines,
    1 ≤ load ((G∪B)∪J) l ∧ load ((G∪B)∪J) l ≤ 2*s+1
  /-- Every original hole is assigned to one incoming point. Its coverage
  time in any insertion ordering is exactly that point's insertion time. -/
  uniqueOwner : ∀ l ∈ lines, load (G∪D) l = 0 →
    ∃ x ∈ B \ (G∪D), ∀ I ⊆ B, 0 < load ((G∪D)∪I) l ↔ x ∈ I

/-- Sufficient finite incidence certificate for a batch exchange. No
assumption in the theorem asserts coverage of the proposed end state. -/
theorem two_layer_exchange (G D B : Finset P) (lines : Finset (Finset P)) (q s : ℕ)
    (hs : 3≤s) (gsize : G.card=q+1) (dsize : D.card=q) (bsize : B.card=q)
    (gd : Disjoint G D) (gb : (G∩B).card=1) (db : (D∩B).card=1)
    (profile : ∀ l ∈ lines, Profile G D B l s) : Exchange G D B lines q s := by
  classical
  have hgd : G∩D=∅ := disjoint_iff_inter_eq_empty.mp gd
  have gdcount := card_union_add_card_inter G D
  rw [hgd,card_empty] at gdcount
  have gbcount := card_union_add_card_inter G B
  have bd : Disjoint (G∩B) (D∩B) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (disjoint_left.mp gd) (mem_inter.mp hp).1 (mem_inter.mp hq).1
  have bc : ((G∪D)∩B).card = 2 := by
    rw [union_inter_distrib_right, card_union_of_disjoint bd, gb, db]
  have U := card_union_add_card_inter (G∪D) B
  have adds := card_sdiff_add_card_inter B (G∪D)
  rw [inter_comm B (G∪D),bc] at adds
  have dc : (D∩(G∪B)).card=1 := by
    rw [inter_union_distrib_left,inter_comm D G,hgd,empty_union,db]
  have dels := card_sdiff_add_card_inter D (G∪B)
  have endBound (l) (hl : l ∈ lines) :
      1 ≤ load (G∪B) l ∧ load (G∪B) l ≤ s+1 := by
    have g := mono (subset_union_left (s₁:=G) (s₂:=B)) l
    have b := mono (subset_union_right (s₁:=G) (s₂:=B)) l
    have u := subadd G B l
    rcases profile l hl with h|h|h <;> obtain ⟨h1,h2,h3⟩ := h <;> omega
  have top (l) (hl : l ∈ lines) : load ((G∪D)∪B) l ≤ 2*s+1 := by
    have u := subadd (G∪D) B l
    have v := subadd G D l
    rcases profile l hl with h|h|h <;> obtain ⟨h1,h2,h3⟩ := h <;> omega
  refine ⟨by omega,by omega,by omega,by omega,by omega,endBound,?_,?_,?_⟩
  · intro I hI l hl
    refine ⟨mono (subset_union_left ..) l, le_trans (mono ?_ l) (top l hl)⟩
    exact union_subset_union_right hI
  · intro J hJ l hl
    refine ⟨(endBound l hl).1.trans (mono (subset_union_left ..) l), ?_⟩
    apply le_trans (mono ?_ l) (top l hl)
    intro p hp
    rcases mem_union.mp hp with e|j
    · rcases mem_union.mp e with g|b
      · exact mem_union_left _ (mem_union_left _ g)
      · exact mem_union_right _ b
    · exact mem_union_left _ (mem_union_right _ (hJ j))
  · intro l hl he
    have g := mono (subset_union_left (s₁:=G) (s₂:=D)) l
    have b1 : load B l = 1 := by
      rcases profile l hl with h|h|h
      · exact h.2.2
      · omega
      · omega
    have empty : (G∪D)∩l=∅ := card_eq_zero.mp he
    have nobody {p : P} (pl : p∈l) : p∉G∪D := by
      intro pg
      have hm : p∈(G∪D)∩l := mem_inter.mpr ⟨pg,pl⟩
      simp [empty] at hm
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(B∩l).card by change 0<load B l; omega)
    have xb := (mem_inter.mp hx).1
    have xl := (mem_inter.mp hx).2
    refine ⟨x,mem_sdiff.mpr ⟨xb,nobody xl⟩,?_⟩
    intro I hI
    constructor
    · intro hi
      obtain ⟨y,hy⟩ := card_pos.mp hi
      obtain ⟨hsel,yl⟩ := mem_inter.mp hy
      have yi := (mem_union.mp hsel).resolve_left (nobody yl)
      have ybl : y∈B∩l := mem_inter.mpr ⟨hI yi,yl⟩
      have eq : y=x := card_le_one_iff.mp (show (B∩l).card≤1 from b1.le) ybl hx
      exact eq ▸ yi
    · intro xi
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_union_right _ xi,xl⟩⟩

end Erdos1159.TwoLayer

#print axioms Erdos1159.TwoLayer.two_layer_exchange
