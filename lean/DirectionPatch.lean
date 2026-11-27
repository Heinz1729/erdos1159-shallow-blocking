import DirectionBarrier

namespace Erdos1159.DirectionReuse
open Finset Configuration
open ProjectivePlane (order)
open Sublog (lineLoad)
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

private theorem same_ray {horizon : L} {p z : P} (aff : p∉horizon) (ideal : z∈horizon)
    {l m : L} (pl : p∈l) (zl : z∈l) (pm : p∈m) (zm : z∈m) : l=m :=
  (Nondegenerate.eq_or_eq pl zl pm zm).resolve_left (fun e => aff (e ▸ ideal))

theorem local_changes (A D : Finset P) (horizon : L) (p : P)
    (aff : p∉horizon) (ideal : ∀ z∈D, z∈horizon) :
    (((band A D : Finset L).filter (fun l => p∈l)).card) ≤ D.card := by
  classical
  let T (z : P) := univ.filter (fun l : L => p∈l ∧ z∈l)
  have sub : (band A D).filter (fun l : L => p∈l) ⊆ D.biUnion T := by
    intro l hl
    obtain ⟨bl,pl⟩ := mem_filter.mp hl
    obtain ⟨z,hz,el⟩ := mem_biUnion.mp bl
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,pl,(mem_filter.mp el).2⟩⟩
  have one (z) (hz : z∈D) : (T z).card≤1 := by
    apply card_le_one.mpr
    intro l hl m hm
    exact same_ray aff (ideal z hz) (mem_filter.mp hl).2.1 (mem_filter.mp hl).2.2
      (mem_filter.mp hm).2.1 (mem_filter.mp hm).2.2
  simpa using (card_le_card sub).trans (card_biUnion_le_card_mul D T 1 one)

/-- The exceptional directions retain their global hole count under arbitrary
    changes at few affine positions, even when the modified layer is nonlinear. -/
theorem perturbed [DecidableEq P] (A B C D : Finset P) (horizon : L)
    (sz : A.card=order P L+2) (cap : ∀ l : L, lineLoad A l≤2) (cross : lineLoad A horizon≠0)
    (ideal : ∀ z∈D, z∈horizon) (out : Disjoint D A) (size : B.card=order P L)
    (regular : ∀ l∈(exterior A : Finset L), l∉band A D → 1≤lineLoad B l)
    (heavy : ∀ l∈(band A D : Finset L), lineLoad B l≠1)
    (aff : ∀ p∈C\B, p∉horizon) :
    (order P L:ℝ)*((D.card:ℝ)-1) ≤
      4*(((exterior A : Finset L).filter (fun l => lineLoad C l=0)).card:ℝ) +
      4*((C\B).card:ℝ)*D.card := by
  classical
  let U : Finset L := band A D
  let Z := U.filter (fun l => lineLoad B l=0)
  let W := (exterior A : Finset L).filter (fun l => lineLoad C l=0)
  let K := fun p : P => U.filter (fun l => p∈l)
  have sub : Z ⊆ W ∪ (C\B).biUnion K := by
    intro l hl
    obtain ⟨lu,bl⟩ := mem_filter.mp hl
    by_cases cl : lineLoad C l=0
    · exact mem_union_left _ (mem_filter.mpr ⟨band_sub A D lu,cl⟩)
    · obtain ⟨p,ph⟩ := card_pos.mp (Nat.pos_of_ne_zero cl)
      obtain ⟨pc,pl⟩ := mem_filter.mp ph
      have pb : p∉B := by
        intro h
        exact (Nat.ne_of_gt (card_pos.mpr ⟨p,mem_filter.mpr ⟨h,pl⟩⟩)) bl
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨pc,pb⟩,mem_filter.mpr ⟨lu,pl⟩⟩)
  have count := card_biUnion_le_card_mul (C\B) K D.card (fun p h => local_changes A D horizon p (aff p h) ideal)
  have small : Z.card ≤ W.card+(C\B).card*D.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left count _))
  have sm : (Z.card:ℝ)≤(W.card:ℝ)+(C\B).card*D.card := by exact_mod_cast small
  have old : (order P L:ℝ)*((D.card:ℝ)-1)≤4*(Z.card:ℝ) :=
    no_singleton A B D horizon sz cap cross ideal out size regular heavy
  change _ ≤ 4*(W.card:ℝ)+_
  linarith only [sm,old]

/-- A pencil based at a selected affine point witnesses many exceptional
    directions whenever a q-point layer has a small global cap. -/
theorem direction_lower [DecidableEq P] (B D : Finset P) (horizon : L) (k : ℕ)
    (size : B.card=order P L) (aff : ∀ p∈B, p∉horizon) (ideal : ∀ z∈D, z∈horizon)
    (cap : ∀ l : L, lineLoad B l≤k)
    (secants : ∀ l : L, 2≤lineLoad B l → ∃ z∈D, z∈l) :
    order P L-1 ≤ D.card*(k-1) := by
  classical
  have nz := ProjectivePlane.one_lt_order P L
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<B.card by omega)
  let J (z : P) (hz : z∈D) : L := HasLines.mkLine (show p≠z by
    intro e
    exact aff p hp (e ▸ ideal z hz))
  let V (z : P) := if h : z∈D then (B.filter (fun x => x∈J z h)).erase p else ∅
  have bound (z) (hz : z∈D) : (V z).card≤k-1 := by
    have e := HasLines.mkLine_ax (P:=P) (L:=L) (show p≠z by intro v; exact aff p hp (v ▸ ideal z hz))
    have pJ : p ∈ B.filter (fun x => x∈J z hz) := mem_filter.mpr ⟨hp,e.1⟩
    simp only [V,dif_pos hz,card_erase_of_mem pJ]
    exact Nat.sub_le_sub_right (cap _) _
  have sub : B.erase p⊆D.biUnion V := by
    intro x hx
    obtain ⟨xp,xb⟩ := mem_erase.mp hx
    let l : L := HasLines.mkLine xp
    have pair := HasLines.mkLine_ax (L:=L) xp
    have marks : ({x,p} : Finset P)⊆B.filter (fun y => y∈l) := by
      intro y hy
      rcases (show y=x ∨ y=p by simpa using hy) with rfl|rfl
      exact mem_filter.mpr ⟨xb,pair.1⟩
      exact mem_filter.mpr ⟨hp,pair.2⟩
    obtain ⟨z,hz,zl⟩ := secants l (by simpa [lineLoad,xp] using card_le_card marks)
    have e := HasLines.mkLine_ax (P:=P) (L:=L) (show p≠z by intro v; exact aff p hp (v ▸ ideal z hz))
    have jl : l=J z hz := same_ray (aff p hp) (ideal z hz) pair.2 zl e.1 e.2
    apply mem_biUnion.mpr
    refine ⟨z,hz,?_⟩
    simp only [V,dif_pos hz,mem_erase,mem_filter]
    exact ⟨xp,xb,jl ▸ pair.1⟩
  simpa only [card_erase_of_mem hp,size] using
    (card_le_card sub).trans (card_biUnion_le_card_mul D V (k-1) bound)

#print axioms perturbed
#print axioms direction_lower
end Erdos1159.DirectionReuse
