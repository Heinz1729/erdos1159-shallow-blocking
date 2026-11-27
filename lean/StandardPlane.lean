import PlaneRepair
import Mathlib.Combinatorics.Configuration

namespace Erdos1159
open Finset
open Configuration
namespace Standard

variable (P L : Type*) [Membership P L] [ProjectivePlane P L]
variable [Fintype P] [Fintype L] [DecidableEq P]

noncomputable def points (l : L) : Finset P := by
  classical
  exact univ.filter fun x : P => x ∈ l

@[simp] theorem mem_points {l : L} {x : P} : x ∈ points P L l ↔ x ∈ l := by
  classical
  simp [points]

theorem points_card (l : L) : (points P L l).card = ProjectivePlane.order P L + 1 := by
  classical
  calc
    _ = Fintype.card {p : P // p ∈ l} := by simp [points, Fintype.card_subtype]
    _ = _ := by rw [← Nat.card_eq_fintype_card]; exact ProjectivePlane.pointCount_eq P l

noncomputable def model : Plane (ProjectivePlane.order P L) P where
  lines := univ.image (points P L)
  line_card := by
    intro J hJ
    obtain ⟨l,_,rfl⟩ := mem_image.mp hJ
    exact points_card P L l
  meet_le_one := by
    intro J hJ H hH hne
    obtain ⟨l,_,rfl⟩ := mem_image.mp hJ
    obtain ⟨m,_,rfl⟩ := mem_image.mp hH
    apply card_le_one_iff.mpr
    intro x y hx hy
    simp only [mem_inter,mem_points] at hx hy
    exact (Nondegenerate.eq_or_eq hx.1 hy.1 hx.2 hy.2).resolve_right
      (fun h => hne (congrArg _ h))

theorem lines_bound : (model P L).lines.card ≤
    (ProjectivePlane.order P L)^2 + ProjectivePlane.order P L + 1 := by
  calc
    _ ≤ (univ : Finset L).card := card_image_le
    _ = _ := by rw [card_univ, ProjectivePlane.card_lines P L]

theorem degree_bound (x : P) : ((model P L).lines.filter fun J => x ∈ J).card ≤
    ProjectivePlane.order P L + 1 := by
  classical
  let F := (univ : Finset L).filter fun l => x ∈ l
  have he : ((model P L).lines.filter fun J => x ∈ J) ⊆ F.image (points P L) := by
    intro J hJ
    obtain ⟨hJ,hx⟩ := mem_filter.mp hJ
    obtain ⟨l,_,rfl⟩ := mem_image.mp hJ
    exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,(mem_points P L).mp hx⟩,rfl⟩
  calc
    _ ≤ F.card := (card_le_card he).trans card_image_le
    _ = Fintype.card {l : L // x ∈ l} := by simp [F, Fintype.card_subtype]
    _ = _ := by rw [← Nat.card_eq_fintype_card]; exact ProjectivePlane.lineCount_eq L x

theorem line_member (l : L) : points P L l ∈ (model P L).lines := mem_image_of_mem _ (mem_univ l)

end Standard
end Erdos1159
