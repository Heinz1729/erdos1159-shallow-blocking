import HistoryRepair
import GeometryAdaptive

namespace Erdos1159.HistoryGeometry
open Finset Configuration GeometryPair GeometryAdaptive HistoryRepair
open ProjectivePlane (order)
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

theorem crossing (F : Frame P L) (l m : Across F) (ne : l≠m)
    (x y : Axis F.r F.horizon) (hx : linePerm F l x=linePerm F m x)
    (hy : linePerm F l y=linePerm F m y) : x=y := by
  have h := Nondegenerate.eq_or_eq
    ((pt_incidence F l x _).mpr rfl) ((pt_incidence F l y _).mpr rfl)
    ((pt_incidence F m x _).mpr hx) ((pt_incidence F m y _).mpr hy)
  exact (pt_coords F (h.resolve_right (fun e => ne (Subtype.ext e)))).1

/-- The two-layer theorem with arbitrary designated lines in a finite projective plane
    of arbitrary order. The monitored set is the entire line set and both
    residual bounds are stated using the physical incidence relation. -/
theorem arbitrary_history (F : Frame P L) (T : Finset (Across F)) (bad : P → Prop)
    (g v d b c k r s : ℕ) (hk : 1<k) (hv : 2≤v) (depth : d+v≤order P L+1)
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
      (T.filter (fun l => ∀ p ∈ A, p ∉ l.val)).card ≤ r+allowance (order P L) g v ∧
      (T.filter (fun l => ∀ p ∈ A ∪ B, p ∉ l.val)).card ≤ s+allowance (order P L) g v := by
  classical
  let a := linePerm F
  let block := fun x y => bad (pt F x y)
  obtain ⟨row,col⟩ := coordinate_history F bad g history
  have count := across_count F
  have monitors : (univ : Finset (Across F)).card=(order P L)^2-order P L := by rw [card_univ]; omega
  have n := axis_size _ _ F.hr
  obtain ⟨f,j,clean,low,rem,remainder⟩ := HistoryRepair.arbitrary_tasks T a block (fun l _ m _ ne => crossing F l m ne) univ
    (fun l x => a l x) g v d b c k r s hv (by rwa [n]) row col (by rwa [n]) (by rwa [n])
    (by simpa only [n,monitors] using first) (by simpa only [n,monitors] using second)
  exact lift_layers F T bad k _ _ hk f j clean low (by simpa only [n] using rem) (by simpa only [n] using remainder)

#print axioms arbitrary_history
end Erdos1159.HistoryGeometry
