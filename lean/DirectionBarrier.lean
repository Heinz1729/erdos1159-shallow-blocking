import DirectionMoments

namespace Erdos1159.DirectionReuse
open Finset Configuration
open ProjectivePlane (order)
open Sublog (lineLoad)
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

noncomputable def band (A D : Finset P) : Finset L := by
  classical exact D.biUnion (fun p => (exterior A : Finset L).filter (fun l => p∈l))

theorem band_sub (A D : Finset P) : (band A D : Finset L)⊆exterior A := by
  classical
  intro l hl
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hl
  exact (mem_filter.mp h).1

theorem band_size (A D : Finset P) (horizon : L) (sz : A.card=order P L+2)
    (cap : ∀ l : L, lineLoad A l≤2) (cross : lineLoad A horizon≠0)
    (onH : ∀ z∈D, z∈horizon) (out : Disjoint D A) :
    2*((band A D : Finset L).card:ℝ) = D.card*(order P L:ℝ) := by
  classical
  let S := fun p : P => (exterior A : Finset L).filter (fun l => p∈l)
  have dis : (D : Set P).Pairwise (Disjoint on S) := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro l xl yl
    obtain ⟨e,pl⟩ := mem_filter.mp xl
    have eq := (Nondegenerate.eq_or_eq pl (mem_filter.mp yl).2 (onH x hx) (onH y hy)).resolve_left ne
    exact cross (eq ▸ (mem_filter.mp e).2)
  change 2*((D.biUnion S).card:ℝ)=_
  rw [card_biUnion dis,Nat.cast_sum,mul_sum]
  calc
    _ = ∑ _p∈D, (order P L:ℝ) := by
      apply sum_congr rfl
      intro p hp
      exact exterior_through A sz cap p (disjoint_left.mp out hp)
    _ = _ := by simp [nsmul_eq_mul]

/-- In each exceptional direction with no singleton, a hit spends at least
    two incidences. Every external line outside the band costs one incidence. -/
theorem no_singleton (A B D : Finset P) (horizon : L) (sz : A.card=order P L+2)
    (cap : ∀ l : L, lineLoad A l≤2) (cross : lineLoad A horizon≠0)
    (onH : ∀ z∈D, z∈horizon) (out : Disjoint D A) (size : B.card=order P L)
    (regular : ∀ l∈(exterior A : Finset L), l∉band A D → 1≤lineLoad B l)
    (heavy : ∀ l∈(band A D : Finset L), lineLoad B l≠1) :
    (order P L:ℝ)*((D.card:ℝ)-1) ≤
      4*(((band A D : Finset L).filter (fun l => lineLoad B l=0)).card:ℝ) := by
  classical
  let E : Finset L := exterior A
  let U : Finset L := band A D
  let Z := U.filter (fun l => lineLoad B l=0)
  have sub : U⊆E := band_sub A D
  have zu : Z⊆U := filter_subset _ _
  have inside : (∑ _l∈U\Z, (2:ℝ)) ≤ ∑ l∈U\Z, (lineLoad B l:ℝ) := by
    apply sum_le_sum
    intro l hl
    obtain ⟨lu,nz⟩ := mem_sdiff.mp hl
    have h : lineLoad B l≠0 := fun x => nz (mem_filter.mpr ⟨lu,x⟩)
    have notone := heavy l lu
    exact_mod_cast (show 2≤lineLoad B l by omega)
  have outside : (∑ _l∈E\U,(1:ℝ)) ≤ ∑ l∈E\U,(lineLoad B l:ℝ) := by
    apply sum_le_sum
    intro l hl
    exact_mod_cast regular l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2
  have bigger := sum_le_sum_of_subset_of_nonneg (f:=fun l : L => (lineLoad B l:ℝ))
    (sdiff_subset U Z) (fun _ _ _ => Nat.cast_nonneg _)
  have split := sum_sdiff sub (f:=fun l : L => (lineLoad B l:ℝ))
  have mass := exterior_mass A B sz cap
  have lim : (order P L:ℝ)*((A∩B).card:ℝ)≥0 := by positivity
  rw [size] at mass
  have allSize : 2*(E.card:ℝ)=(order P L:ℝ)^2-order P L := exterior_count A sz cap
  have us : 2*(U.card:ℝ)=D.card*(order P L:ℝ) := band_size A D horizon sz cap cross onH out
  simp only [sum_const,nsmul_eq_mul,mul_one,card_sdiff zu,card_sdiff sub,
    Nat.cast_sub (card_le_card zu),Nat.cast_sub (card_le_card sub)] at inside outside
  change _ ≤ 4*(Z.card:ℝ)
  change 2*(∑ l∈E,(lineLoad B l:ℝ))=_ at mass
  linarith only [inside,outside,bigger,split,mass,allSize,us,lim]

end Erdos1159.DirectionReuse
