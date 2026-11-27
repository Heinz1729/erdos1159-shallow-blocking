import WitnessMoment
import PlaneRepair

namespace Erdos1159
open Finset
open scoped BigOperators
namespace Plane
variable {q : ℕ} {P : Type*} [DecidableEq P] [Fintype P]

/-- Condition on an exact pattern B on the base line. A witness contains
exactly one of these points, even when other witness lines are concurrent. -/
theorem line_witness (G : Plane q P) (J : G.lines) (B X : Finset P)
    (hB : B ⊆ J.val) (hX : X ⊆ B) (w : X → G.lines)
    (hw : ∀ x, w x ≠ J ∧ x.val ∈ (w x).val)
    (t : ℕ) (ht : 0 < t) (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a)
    (hexcess : ∀ n : ℕ, q+1 ≤ n+X.card → n ≤ q → ∀ v : ℕ,
      (∑ j ∈ range (n+1), binomialMass n j p * ((j+v-t : ℕ) : ℝ)) ≤ a*Real.exp v) :
    trial (univ \ J.val) p (fun V => ∏ x : X,
        (↑(((B ∪ V) ∩ (w x).val).card-t) : ℝ) / ↑(((B ∪ V) ∩ (w x).val).card)) ≤
      (a/t)^X.card * Real.exp ((X.card : ℝ) + p*(X.card:ℝ)^2*Real.exp X.card) := by
  classical
  let H := fun x : X => (w x).val \ J.val
  have hle (x : X) : ((w x).val ∩ J.val).card ≤ 1 :=
    G.meet_le_one _ (w x).property _ J.property (fun e => (hw x).1 (Subtype.ext e))
  have hbase (x : X) : x.val ∈ J.val := hB (hX x.property)
  have h1 (x : X) : ((w x).val ∩ J.val).card = 1 := by
    have hpos := card_pos.mpr ⟨x.val,mem_inter.mpr ⟨(hw x).2,hbase x⟩⟩
    exact le_antisymm (hle x) hpos
  have hinj : Function.Injective w := by
    intro x y hxy
    apply Subtype.ext
    apply card_le_one_iff.mp (hle x)
    · exact mem_inter.mpr ⟨(hw x).2,hbase x⟩
    · exact mem_inter.mpr ⟨hxy ▸ (hw y).2,hbase y⟩
  have hsize (x : X) : (H x).card = q := by
    have h := card_sdiff_add_card_inter (w x).val J.val
    rw [h1 x, G.line_card _ (w x).property] at h
    exact Nat.add_right_cancel h
  have hinter (x y : X) (hne : x ≠ y) : (H x ∩ H y).card ≤ 1 := by
    apply (card_le_card (inter_subset_inter (sdiff_subset ..) (sdiff_subset ..))).trans
    exact G.meet_le_one _ (w x).property _ (w y).property (fun h => hne (hinj (Subtype.ext h)))
  have he (V : Finset P) (hv : V ⊆ univ \ J.val) (x : X) :
      ((B ∪ V) ∩ (w x).val).card = (V ∩ H x).card+1 := by
    have hbi : (B ∩ (w x).val).card = 1 := by
      have hl : (B ∩ (w x).val).card ≤ 1 := by
        rw [inter_comm]
        exact (card_le_card (inter_subset_inter (Subset.refl _) hB)).trans (hle x)
      exact le_antisymm hl (card_pos.mpr ⟨x.val,mem_inter.mpr ⟨hX x.property,(hw x).2⟩⟩)
    have hd : Disjoint B V := (disjoint_sdiff (s := J.val) (t := univ)).mono hB hv
    have hdi := hd.mono (inter_subset_left B (w x).val) (inter_subset_left V (w x).val)
    have hvi : V ∩ H x = V ∩ (w x).val := by
      ext y
      simp only [H,mem_inter,mem_sdiff]
      have hn : y ∈ V → y ∉ J.val := fun hy => (mem_sdiff.mp (hv hy)).2
      tauto
    rw [union_inter_distrib_right, card_union_of_disjoint hdi, hbi,hvi,Nat.add_comm]
  have aux := fixed_witness_moment (univ \ J.val) (univ : Finset X) H q t ht p a hp hp' ha
    (fun x _ => sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    (fun x _ => hsize x) (fun x _ y _ => hinter x y) (by simpa using hexcess)
  apply le_trans (le_of_eq (trial_congr (U := univ \ J.val) (p := p)
    (f := fun V => ∏ x : X, (↑(((B ∪ V) ∩ (w x).val).card-t) : ℝ) /
        ↑(((B ∪ V) ∩ (w x).val).card))
    (g := fun V => ∏ x : X, (↑(((V ∩ H x).card+1)-t) : ℝ) / ↑((V ∩ H x).card+1))
    (fun V hv => prod_congr rfl fun x _ => by rw [he V hv x])))
  simpa using aux

end Plane
end Erdos1159
