import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace Erdos1159.HistoryHeavy
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Fintype P] [DecidableEq P]

/-- Ordered-pair packing in a linear set system on a finite board. -/
theorem pair_packing {C : Type*} [DecidableEq C] (H : Finset L) (board : Finset C)
    (marks : L → Finset C) (v : ℕ)
    (inside : ∀ l ∈ H, marks l ⊆ board) (heavy : ∀ l ∈ H, v ≤ (marks l).card)
    (linear : ∀ l ∈ H, ∀ m ∈ H, l ≠ m → ∀ x ∈ marks l, ∀ y ∈ marks l,
      x ∈ marks m → y ∈ marks m → x=y) :
    H.card*(v*(v-1)) ≤ board.card*(board.card-1) := by
  classical
  let pairs := fun l => (marks l).offDiag
  have sz (F : Finset C) : F.offDiag.card=F.card*(F.card-1) := by
    rw [offDiag_card,Nat.mul_sub_left_distrib,mul_one]
  have disj (l) (hl : l ∈ H) (m) (hm : m ∈ H) (ne : l ≠ m) :
      Disjoint (pairs l) (pairs m) := by
    apply disjoint_left.mpr
    intro e e₁ e₂
    obtain ⟨x₁,y₁,diff⟩ := mem_offDiag.mp e₁
    obtain ⟨x₂,y₂,_⟩ := mem_offDiag.mp e₂
    exact diff (linear l hl m hm ne _ x₁ _ y₁ x₂ y₂)
  have inc : H.biUnion pairs ⊆ board.offDiag := by
    intro e he
    obtain ⟨l,hl,vv⟩ := mem_biUnion.mp he
    exact offDiag_mono (inside l hl) vv
  calc
    H.card*(v*(v-1)) = ∑ _l ∈ H, v*(v-1) := by simp
    _ ≤ ∑ l ∈ H, (pairs l).card := by
      apply sum_le_sum
      intro l hl
      change v*(v-1) ≤ (marks l).offDiag.card
      rw [sz]
      exact Nat.mul_le_mul (heavy l hl) (Nat.sub_le_sub_right (heavy l hl) 1)
    _ = (H.biUnion pairs).card := (card_biUnion disj).symm
    _ ≤ board.offDiag.card := card_le_card inc
    _ = _ := sz board

private theorem board_bound (T : Finset L) (a : L → P → P) (bad : P → P → Prop) (g v : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (linear : ∀ l∈T, ∀ m∈T, l≠m → ∀ x y, a l x=a m x → a l y=a m y → x=y) :
    (T.filter (fun l => v ≤ (univ.filter (fun x => bad x (a l x))).card)).card*(v*(v-1)) ≤
      (Fintype.card P*g)*(Fintype.card P*g-1) := by
  classical
  let B (x : P) := (univ.filter (bad x)).image (Prod.mk x)
  let all := univ.biUnion B
  let rows l := univ.filter (fun x => bad x (a l x))
  let marks l := (rows l).image (fun x => (x,a l x))
  let H := T.filter (fun l => v ≤ (rows l).card)
  have board : all.card ≤ Fintype.card P*g := by
    simpa only [all,card_univ] using card_biUnion_le_card_mul univ B g
      (fun x _ => card_image_le.trans (row x))
  have size (l) : (marks l).card=(rows l).card :=
    card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)
  have marked {l : L} {w : P×P} (h : w∈marks l) : w.2=a l w.1 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    rfl
  have bound := pair_packing H all marks v (by
    intro l _ w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr
      ⟨a l x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,rfl⟩⟩)
    (fun l hl => (mem_filter.mp hl).2.trans_eq (size l).symm) (by
      intro l hl m hm ne x xl y yl xm ym
      have e := linear l (mem_filter.mp hl).1 m (mem_filter.mp hm).1 ne x.1 y.1
        ((marked xl).symm.trans (marked xm)) ((marked yl).symm.trans (marked ym))
      exact Prod.ext e ((marked xl).trans ((congrArg (a l) e).trans (marked yl).symm)))
  exact bound.trans (Nat.mul_le_mul board (Nat.sub_le_sub_right board 1))

/-- At most one common row between any two tasks. Row degrees alone suffice. -/
theorem heavy_bound (T : Finset L) (a : L → Equiv.Perm P) (bad : P → P → Prop) (g v : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (linear : ∀ l∈T, ∀ m∈T, l≠m → ∀ x y, a l x=a m x → a l y=a m y → x=y) :
    (T.filter (fun l => v ≤ (univ.filter (fun x => bad x (a l x))).card)).card*(v*(v-1)) ≤
      (Fintype.card P*g)*(Fintype.card P*g-1) :=
  board_bound T (fun l x => a l x) bad g v row linear

theorem heavy_bound_card (T : Finset L) (a : L → P → P) (bad : P → P → Prop) (g v : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (linear : ∀ l∈T, ∀ m∈T, l≠m → (univ.filter (fun x => a l x=a m x)).card ≤ 1) :
    (T.filter (fun l => v ≤ (univ.filter (fun x => bad x (a l x))).card)).card*v*(v-1) ≤
      (Fintype.card P*g)*(Fintype.card P*g-1) := by
  rw [Nat.mul_assoc]
  refine board_bound T a bad g v row ?_
  intro l hl m hm ne x y ex ey
  exact card_le_one_iff.mp (linear l hl m hm ne) (mem_filter.mpr ⟨mem_univ x,ex⟩)
    (mem_filter.mpr ⟨mem_univ y,ey⟩)

#print axioms heavy_bound
end Erdos1159.HistoryHeavy
