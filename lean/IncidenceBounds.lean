import LineWitness
import Trim
import Parameters

namespace Erdos1159
open Finset
open scoped BigOperators
namespace Plane

variable {q : ℕ} {P : Type*} [DecidableEq P]

theorem off_base_degree (G : Plane q P) (J : G.lines) (x : P) (hx : x ∈ J.val)
    (hdeg : (G.lines.filter fun M => x ∈ M).card ≤ q+1) :
    (Trim.throughExcept (fun i : G.lines => i.val) J x).card ≤ q := by
  classical
  let D := (univ : Finset G.lines).filter fun i => x ∈ i.val
  have hJ : J ∈ D := mem_filter.mpr ⟨mem_univ _,hx⟩
  have hi : D.image Subtype.val ⊆ G.lines.filter fun M => x ∈ M := by
    intro M hM
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hM
    exact mem_filter.mpr ⟨s.property,(mem_filter.mp hs).2⟩
  have hcard : D.card ≤ q+1 := by
    calc
      D.card = (D.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ _ := (card_le_card hi).trans hdeg
  have he : Trim.throughExcept (fun i : G.lines => i.val) J x ⊆ D.erase J := by
    intro i hi
    obtain ⟨_,hn,hx⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have h1 := card_le_card he
  have h2 := card_erase_add_one hJ
  omega

variable [Fintype P]

/-- Introduce the one common weight used for every tuple of a given length,
and apply the exact conditional trimming/union bound. -/
theorem empty_line_envelope (G : Plane q P) (J : G.lines)
    (hdeg : ∀ x ∈ J.val, (G.lines.filter fun M => x ∈ M).card ≤ q+1)
    (t K : ℕ) (ht : 0 < t) (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a)
    (hexcess : ∀ k ≤ K, ∀ n : ℕ, q+1 ≤ n+k → n ≤ q → ∀ v : ℕ,
      (∑ j ∈ range (n+1), binomialMass n j p * ((j+v-t : ℕ) : ℝ)) ≤ a*Real.exp v) :
    let M := fun k : ℕ => (a/t)^k * Real.exp ((k:ℝ)+p*(k:ℝ)^2*Real.exp k)
    trial univ p (fun A => Trim.afterCut (fun i : G.lines => i.val) A t
      (Trim.emptyIndicator J.val)) ≤
      ∑ s ∈ range (q+2), binomialMass (q+1) s p *
        (if s≤t then (q:ℝ)^(min K s) * M (min K s) else 1) := by
  dsimp only
  let M := fun k : ℕ => (a/t)^k * Real.exp ((k:ℝ)+p*(k:ℝ)^2*Real.exp k)
  have hf (B : Finset P) (hB : B ⊆ J.val) (_ : B.card ≤ t) (X : Finset P) (hX : X ⊆ B)
      (hk : X.card = min K B.card) (w : X → G.lines)
      (hw : w ∈ Fintype.piFinset (fun x : X => Trim.throughExcept (fun i : G.lines => i.val) J x)) :
      trial (univ \ J.val) p (fun V => ∏ x : X, Trim.rate t ((B ∪ V) ∩ (w x).val).card) ≤ M X.card := by
    have hk' := hk.trans_le (min_le_left _ _)
    apply G.line_witness J B X hB hX w _ t ht p a hp hp' ha (hexcess X.card hk')
    intro x
    exact (mem_filter.mp (Fintype.mem_piFinset.mp hw x)).2
  have h := Trim.empty_bound_from_fixed_witness (fun i : G.lines => i.val) univ p hp hp' t q K J
    (subset_univ _) (fun i hi => G.meet_le_one _ i.property _ J.property (fun e => hi (Subtype.ext e)))
    (fun x hx => G.off_base_degree J x hx (hdeg x hx)) M (fun k => by dsimp [M]; positivity) hf
  simpa only [G.line_card _ J.property] using h

end Plane
end Erdos1159
