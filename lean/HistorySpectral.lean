import HistoryGeometry
import HistoryVariance

namespace Erdos1159.HistorySpectral
open Finset Configuration GeometryPair GeometryAdaptive HistoryRepair
open ProjectivePlane (order)
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

/-- The two-layer theorem with arbitrary designated lines in a finite projective plane
    of arbitrary order. The monitored set is the entire line set and both
    residual bounds are stated using the physical incidence relation. -/
theorem spectral_exchange (F : Frame P L) (T : Finset (Across F)) (bad : P → Prop)
    (g v d b c k r s : ℕ) (hk : 1<k) (hv : g<v) (depth : d+v≤order P L+1)
    (history : ∀ l : L, (F.r ∈ l ∨ F.c ∈ l) → l ≠ F.horizon →
      (univ.filter (fun p : P => p ∈ l ∧ p ∉ F.horizon ∧ bad p)).card ≤ g)
    (room₁ : b+2*(g+2)+2 ≤ order P L) (room₂ : c+k+2*(g+1) ≤ order P L+1)
    (first : let n := order P L
      (T.card*(n^2)^d)*c^k < (r+1)*(n^2+b)^d*(c^k-(n^2-n)*n.choose k))
    (second : let n := order P L
      (r*(n^2)^d)*c^k < (s+1)*(n^2+b)^d*(c^k-(n^2-n)*n.choose k)) :
    ∃ A B : Finset P, A.card=order P L ∧ B.card=order P L ∧ Disjoint A B ∧
      (∀ p ∈ A ∪ B, p ∉ F.horizon ∧ ¬bad p) ∧
      (∀ l : L, (A.filter (fun p => p ∈ l)).card < k ∧ (B.filter (fun p => p ∈ l)).card < k) ∧
      (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) →
        (A.filter (fun p => p ∈ l)).card ≤ 1 ∧ (B.filter (fun p => p ∈ l)).card ≤ 1) ∧
      (T.filter (fun l => ∀ p ∈ A, p ∉ l.val)).card ≤ r+((order P L)^2*g/(v-g)^2) ∧
      (T.filter (fun l => ∀ p ∈ A ∪ B, p ∉ l.val)).card ≤ s+((order P L)^2*g/(v-g)^2) := by
  classical
  let a := linePerm F
  let block := fun x y => bad (pt F x y)
  obtain ⟨row,col⟩ := coordinate_history F bad g history
  have count := across_count F
  have monitors : (univ : Finset (Across F)).card=(order P L)^2-order P L := by rw [card_univ]; omega
  have n := axis_size _ _ F.hr
  have few : (T.filter (fun l => v≤(univ.filter (fun x => block x (a l x))).card)).card ≤
      (order P L)^2*g/(v-g)^2 := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.sub_pos_of_lt hv))).mpr
    exact HistoryVariance.history_tail F T bad g v hv.le row
  obtain ⟨f,j,clean,low,rem,remainder⟩ := HistoryRepair.from_heavy T a block univ
    (fun l x => a l x) g v d b c k r s _ few (by rwa [n]) row col (by rwa [n]) (by rwa [n])
    (by simpa only [n,monitors] using first) (by simpa only [n,monitors] using second)
  exact lift_layers F T bad k _ _ hk f j clean low rem remainder

#print axioms spectral_exchange
end Erdos1159.HistorySpectral
