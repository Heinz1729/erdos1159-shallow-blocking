import DirectionPatch

namespace Erdos1159.DirectionReuse
open Finset Configuration
open ProjectivePlane (order)
open Sublog (lineLoad)
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

/-- Each singleton among the exceptional exterior lines saves exactly one
    unit in the lower bound on the incidence cost of covering those lines. -/
theorem singleton_defect [DecidableEq P] (A B D : Finset P) (horizon : L)
    (sz : A.card=order P L+2) (cap : ∀ l : L, lineLoad A l≤2)
    (cross : lineLoad A horizon≠0) (ideal : ∀ z∈D, z∈horizon)
    (out : Disjoint D A) (size : B.card=order P L)
    (regular : ∀ l∈(exterior A : Finset L), l∉band A D → 1≤lineLoad B l) :
    (order P L:ℝ)*((D.card:ℝ)-1+(A∩B).card) ≤
      4*(((band A D : Finset L).filter (fun l => lineLoad B l=0)).card:ℝ) +
      2*(((band A D : Finset L).filter (fun l => lineLoad B l=1)).card:ℝ) := by
  classical
  let E : Finset L := exterior A
  let U : Finset L := band A D
  have sub : U ⊆ E := band_sub A D
  have inside := sum_le_sum (s:=U) (f:=fun _ : L => (2:ℝ))
    (g:=fun l => (lineLoad B l:ℝ) + (if lineLoad B l=0 then (2:ℝ) else 0) +
      (if lineLoad B l=1 then (1:ℝ) else 0)) (by
        intro l _
        by_cases hn : lineLoad B l=0
        · norm_num [hn]
        by_cases ho : lineLoad B l=1
        · norm_num [ho]
        simp only [hn,ho,if_false,add_zero]
        exact_mod_cast (show 2 ≤ lineLoad B l by omega))
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter] at inside
  have outside : (∑ _l∈E\U,(1:ℝ)) ≤ ∑ l∈E\U,(lineLoad B l:ℝ) := by
    apply sum_le_sum
    intro l hl
    exact_mod_cast regular l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2
  simp only [sum_const,nsmul_eq_mul,mul_one,card_sdiff sub,
    Nat.cast_sub (card_le_card sub)] at inside outside
  have split := sum_sdiff sub (f:=fun l : L => (lineLoad B l:ℝ))
  have mass := exterior_mass A B sz cap
  rw [size] at mass
  change 2*(∑ l∈E,(lineLoad B l:ℝ))=_ at mass
  have ec : 2*(E.card:ℝ)=(order P L:ℝ)^2-order P L := exterior_count A sz cap
  have uc : 2*(U.card:ℝ)=D.card*(order P L:ℝ) := band_size A D horizon sz cap cross ideal out
  change _ ≤ 4*((U.filter (fun l => lineLoad B l=0)).card:ℝ) +
    2*((U.filter (fun l => lineLoad B l=1)).card:ℝ)
  linarith only [inside,outside,split,mass,ec,uc]

/-- Robust bound with singleton defect, overlap and arbitrary affine edits.
    Only new points of C need to be charged for extinguished old holes. -/
theorem perturbed_defect [DecidableEq P] (A B C D : Finset P) (horizon : L)
    (sz : A.card=order P L+2) (cap : ∀ l : L, lineLoad A l≤2) (cross : lineLoad A horizon≠0)
    (ideal : ∀ z∈D, z∈horizon) (out : Disjoint D A) (size : B.card=order P L)
    (regular : ∀ l∈(exterior A : Finset L), l∉band A D → 1≤lineLoad B l)
    (aff : ∀ p∈C\B, p∉horizon) :
    (order P L:ℝ)*((D.card:ℝ)-1+(A∩B).card) ≤
      4*(((exterior A : Finset L).filter (fun l => lineLoad C l=0)).card:ℝ) +
      4*((C\B).card:ℝ)*D.card +
      2*(((band A D : Finset L).filter (fun l => lineLoad B l=1)).card:ℝ) := by
  classical
  let U : Finset L := band A D
  let Z := U.filter (fun l => lineLoad B l=0)
  let W := (exterior A : Finset L).filter (fun l => lineLoad C l=0)
  let K := fun p : P => U.filter (fun l => p∈l)
  have sub : Z ⊆ W ∪ (C\B).biUnion K := by
    intro l hl
    obtain ⟨lu, bl⟩ := mem_filter.mp hl
    by_cases cl : lineLoad C l=0
    · exact mem_union_left _ (mem_filter.mpr ⟨band_sub A D lu, cl⟩)
    · obtain ⟨p,ph⟩ := card_pos.mp (Nat.pos_of_ne_zero cl)
      obtain ⟨pc,pl⟩ := mem_filter.mp ph
      have pb : p∉B := fun h => (Nat.ne_of_gt (card_pos.mpr ⟨p,mem_filter.mpr ⟨h,pl⟩⟩)) bl
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨pc,pb⟩,mem_filter.mpr ⟨lu,pl⟩⟩)
  have count := card_biUnion_le_card_mul (C\B) K D.card (fun p h =>
    local_changes A D horizon p (aff p h) ideal)
  have small : Z.card ≤ W.card+(C\B).card*D.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left count _))
  have sm : (Z.card:ℝ)≤(W.card:ℝ)+(C\B).card*D.card := by exact_mod_cast small
  have old := singleton_defect A B D horizon sz cap cross ideal out size regular
  change _ ≤ 4*(Z.card:ℝ)+_ at old
  change _ ≤ 4*(W.card:ℝ)+_+_
  linarith only [sm,old]

#print axioms singleton_defect
#print axioms perturbed_defect
end Erdos1159.DirectionReuse
