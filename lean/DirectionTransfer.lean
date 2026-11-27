import DirectionSample

namespace Erdos1159.DirectionReuse
open Finset Configuration
open ProjectivePlane (order)
open Sublog (lineLoad)
attribute [local instance] Classical.propDecidable
variable {P L I : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
variable [DecidableEq P] [DecidableEq L]

/-- The best output may depend on every line of the sample. The same first
    hyperoval and horizon are used for the entire named sample space. -/
theorem template_sample_bound (A : Finset P) (hor : L) (B C D : I → Finset P) (F : Finset I)
    (k h m t r : ℕ) (E : Finset (Finset L))
    (sz : A.card=order P L+2) (cap : ∀ l : L, lineLoad A l≤2) (cross : lineLoad A hor≠0)
    (kh : 1≤k) (width : 4*h≤order P L)
    (ideal : ∀ i∈F, ∀ z∈D i, z∈hor) (out : ∀ i∈F, Disjoint (D i) A)
    (size : ∀ i∈F, (B i).card=order P L) (base : ∀ i∈F, ∀ z∈B i, z∉hor)
    (add : ∀ i∈F, ∀ z∈C i\B i, z∉hor) (extra : ∀ i∈F, (C i\B i).card≤h)
    (regular : ∀ i∈F, ∀ l∈(exterior A : Finset L), l∉band A (D i) → 1≤lineLoad (B i) l)
    (heavy : ∀ i∈F, ∀ l∈(band A (D i) : Finset L), lineLoad (B i) l≠1)
    (maxLoad : ∀ i∈F, ∀ l : L, lineLoad (B i) l≤k)
    (secants : ∀ i∈F, ∀ l : L, 2≤lineLoad (B i) l → ∃ z∈D i, z∈l)
    (legal : E ⊆ (exterior A).powersetCard m)
    (solve : ∀ S∈E, ∃ i∈F, (S.filter (fun l => lineLoad (C i) l=0)).card≤t)
    (ne : E.Nonempty) (hm : m≤(exterior A : Finset L).card)
    (half : 2*r≤m) (quarter : 4*t≤m) (hr : 0<r) :
    (r:ℝ)*(((order P L:ℝ)-1)*((order P L:ℝ)-4*h)-((k:ℝ)-1)*order P L) ≤
      4*((k:ℝ)-1)*((exterior A : Finset L).card:ℝ)*
        (Real.log (((exterior A : Finset L).card.choose m:ℝ)/E.card) +
        Real.log (F.card:ℝ) + t*Real.log 4) := by
  classical
  let H : Finset L := exterior A
  let G (i : I) := H.filter (fun l => lineLoad (C i) l≠0)
  have diff (S : Finset L) (i : I) (sub : S⊆H) :
      S\G i=S.filter (fun l => lineLoad (C i) l=0) := by
    ext l
    by_cases hl : l∈S
    · simp [G,hl,sub hl]
    · simp [hl]
  have sols (S) (hs : S∈E) : ∃ i∈F, (S\G i).card≤t := by
    obtain ⟨i,hi,good⟩ := solve S hs
    exact ⟨i,hi,by rwa [diff S i (mem_powersetCard.mp (legal hs)).1]⟩
  obtain ⟨i,hi,g⟩ := HardFamily.robust_log H F G E m t r legal (fun _ _ => filter_subset _ _)
    sols ne hm half quarter hr
  rw [diff H i (Subset.rfl)] at g
  have M := cap_patch A (B i) (C i) (D i) hor k h sz cap cross (ideal i hi) (out i hi)
    (size i hi) (base i hi) (add i hi) (extra i hi) (regular i hi) (heavy i hi)
    (maxLoad i hi) (secants i hi) kh width
  have hH : 0<H.card := by change m≤H.card at hm; omega
  have pos : (0:ℝ)<H.card := by exact_mod_cast hH
  have kk : (0:ℝ)≤4*((k:ℝ)-1) := by
    have k' : (1:ℝ)≤k := by exact_mod_cast kh
    linarith
  have bound := mul_le_mul_of_nonneg_left ((div_le_iff pos).mp g) kk
  change _ ≤ ((k:ℝ)-1)*(4*((H.filter (fun l => lineLoad (C i) l=0)).card:ℝ)+order P L) at M
  change _ ≤ 4*((k:ℝ)-1)*(H.card:ℝ)*_
  nlinarith only [bound,mul_le_mul_of_nonneg_left M (Nat.cast_nonneg r : (0:ℝ)≤r)]

#print axioms template_sample_bound
end Erdos1159.DirectionReuse
