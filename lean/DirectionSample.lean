import DirectionPatch
import HardFamily

namespace Erdos1159.DirectionReuse
open Finset Configuration
open ProjectivePlane (order)
open Sublog (lineLoad)
attribute [local instance] Classical.propDecidable
variable {P L I : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
variable [DecidableEq P] [DecidableEq L]

/-- Explicit cap form of the direction obstruction. At most h edits may be
    made to the original second layer, including after the sample is seen. -/
theorem cap_patch (A B C D : Finset P) (hor : L) (k h : ℕ)
    (sz : A.card=order P L+2) (cap : ∀ l : L, lineLoad A l≤2) (cross : lineLoad A hor≠0)
    (ideal : ∀ z∈D, z∈hor) (out : Disjoint D A) (size : B.card=order P L)
    (base : ∀ z∈B, z∉hor) (add : ∀ z∈C\B, z∉hor) (extra : (C\B).card≤h)
    (regular : ∀ l∈(exterior A : Finset L), l∉band A D → 1≤lineLoad B l)
    (heavy : ∀ l∈(band A D : Finset L), lineLoad B l≠1)
    (maxLoad : ∀ l : L, lineLoad B l≤k)
    (secants : ∀ l : L, 2≤lineLoad B l → ∃ z∈D, z∈l)
    (kh : 1≤k) (width : 4*h≤order P L) :
    ((order P L:ℝ)-1)*((order P L:ℝ)-4*h) ≤
      ((k:ℝ)-1)*(4*(((exterior A : Finset L).filter (fun l => lineLoad C l=0)).card:ℝ)+order P L) := by
  classical
  have old := perturbed A B C D hor sz cap cross ideal out size regular heavy add
  have dl := direction_lower B D hor k size base ideal maxLoad secants
  have qp := (ProjectivePlane.one_lt_order P L).le
  have dd : (order P L:ℝ)-1≤(D.card:ℝ)*((k:ℝ)-1) := by
    have dd' : ((order P L-1:ℕ):ℝ) ≤ (D.card:ℝ)*((k-1:ℕ):ℝ) := by exact_mod_cast dl
    simpa only [Nat.cast_sub qp,Nat.cast_sub kh,Nat.cast_one] using dd'
  have w : 0≤(order P L:ℝ)-4*h := sub_nonneg.mpr (by exact_mod_cast width)
  have kk : 0≤(k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast kh)
  have ex := mul_le_mul_of_nonneg_right (show (((C\B).card:ℝ))≤h by exact_mod_cast extra)
    (Nat.cast_nonneg D.card : (0:ℝ)≤D.card)
  have bound : (D.card:ℝ)*((order P L:ℝ)-4*h) ≤
      4*(((exterior A : Finset L).filter (fun l => lineLoad C l=0)).card:ℝ)+order P L := by
    linarith only [old,ex]
  nlinarith only [mul_le_mul_of_nonneg_right dd w,mul_le_mul_of_nonneg_left bound kk]

/-- Double counting quantifies how often any specified repair class can
    succeed on samples of a fixed pool if every full output misses u lines. -/
theorem sample_obstruction (H : Finset L) (F : Finset I) (G : I → Finset L)
    (E : Finset (Finset L)) (m t r : ℕ) (u : ℝ)
    (legal : E ⊆ H.powersetCard m) (within : ∀ b∈F, G b⊆H)
    (solve : ∀ S∈E, ∃ b∈F, (S\G b).card≤t) (ne : E.Nonempty)
    (hm : m≤H.card) (half : 2*r≤m) (quarter : 4*t≤m) (hr : 0<r)
    (lb : ∀ b∈F, u≤((H\G b).card:ℝ)) :
    (r:ℝ)*u/H.card ≤ Real.log ((H.card.choose m:ℝ)/E.card) + Real.log (F.card:ℝ) + t*Real.log 4 := by
  obtain ⟨b,hb,h⟩ := HardFamily.robust_log H F G E m t r legal within solve ne hm half quarter hr
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lb b hb) (Nat.cast_nonneg r))
    (Nat.cast_nonneg H.card)).trans h

#print axioms cap_patch
#print axioms sample_obstruction
end Erdos1159.DirectionReuse
