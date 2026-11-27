import ArcStability

namespace Erdos1159.ArcFrame
open Finset Configuration GeometryPair ArcMoments
open ProjectivePlane (order)
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] [DecidableEq P]

private theorem off (F : Frame P L) (f : Equiv.Perm (Axis F.r F.horizon))
    {p : P} (h : p ∈ graph F f) : p ∉ F.horizon := by
  obtain ⟨x,rfl⟩ := (mem_graph F f _).mp h
  exact cell_affine F x _

private def tips (F : Frame P L) : Finset P := {F.r,F.c}

private theorem tip_card (F : Frame P L) : (tips F).card=2 := by simp [tips,F.diff]

private theorem on_horizon (F : Frame P L) {p : P} (h : p∈tips F) : p∈F.horizon := by
  rcases (show p=F.r ∨ p=F.c by simpa [tips] using h) with rfl|rfl
  exact F.hr
  exact F.hc

private theorem aug_size (F : Frame P L) (f : Equiv.Perm (Axis F.r F.horizon)) :
    (graph F f ∪ tips F).card=order P L+2 := by
  rw [card_union_of_disjoint (disjoint_left.mpr (fun p h k => off F f h (on_horizon F k))),
      graph_size,tip_card]

private theorem aug_cap (F : Frame P L) (f : Equiv.Perm (Axis F.r F.horizon))
    (cap : ∀ l : L, Sublog.lineLoad (graph F f) l≤2) (l : L) :
    Sublog.lineLoad (graph F f ∪ tips F) l≤2 := by
  classical
  unfold Sublog.lineLoad
  rw [filter_union]
  by_cases e : l=F.horizon
  · subst l
    have h : (graph F f).filter (fun p : P => p∈F.horizon)=∅ :=
      filter_eq_empty_iff.mpr (fun _ h => off F f h)
    rw [h,empty_union]
    exact (card_le_card (filter_subset _ _)).trans_eq (tip_card F)
  · by_cases ax : F.r∈l ∨ F.c∈l
    · have h : ((tips F).filter (fun p : P => p∈l)).card≤1 := by
        have notboth : ¬(F.r∈l ∧ F.c∈l) := fun h =>
          e ((Nondegenerate.eq_or_eq h.1 h.2 F.hr F.hc).resolve_left F.diff)
        unfold tips
        by_cases r : F.r∈l <;> by_cases c : F.c∈l <;> simp_all [filter_insert,filter_singleton]
      exact (card_union_le _ _).trans (Nat.add_le_add (graph_axis F f l ax) h)
    · have r := (not_or.mp ax).1
      have c := (not_or.mp ax).2
      simpa [tips,r,c,filter_insert,filter_singleton,Sublog.lineLoad] using cap l

/-- An arbitrary pair of disjoint full permutation graphs with individual
    cap two misses exactly q(q-2)/4 non-axis lines, irrespective of adaptation. -/
theorem disjoint_pair (F : Frame P L) (f j : Equiv.Perm (Axis F.r F.horizon))
    (apart : Disjoint (graph F f) (graph F j))
    (a : ∀ l : L, Sublog.lineLoad (graph F f) l ≤ 2)
    (b : ∀ l : L, Sublog.lineLoad (graph F j) l ≤ 2) :
    4*((univ.filter (fun l : L => F.r∉l ∧ F.c∉l ∧
      Sublog.lineLoad (graph F f) l=0 ∧ Sublog.lineLoad (graph F j) l=0)).card : ℝ) =
      (order P L : ℝ)*((order P L : ℝ)-2) := by
  classical
  have inter : (graph F f ∪ tips F) ∩ (graph F j ∪ tips F) = tips F := by
    ext p
    have ne : p∈graph F f → p∉graph F j := fun h => disjoint_left.mp apart h
    simp only [mem_inter,mem_union]
    tauto
  have eq : (univ.filter (fun l : L => Sublog.lineLoad (graph F f ∪ tips F) l=0 ∧
      Sublog.lineLoad (graph F j ∪ tips F) l=0)) =
      univ.filter (fun l : L => F.r∉l ∧ F.c∉l ∧ Sublog.lineLoad (graph F f) l=0 ∧
      Sublog.lineLoad (graph F j) l=0) := by
    ext l
    by_cases r : F.r∈l <;> by_cases c : F.c∈l <;>
      simp [Sublog.lineLoad,filter_union,tips,filter_insert,filter_singleton,r,c]
    intro h
    have hit : F.c ∈ (graph F f).filter (fun p => p∈l) ∪ {F.c} := mem_union_right _ (mem_singleton_self _)
    rw [h] at hit
    exact (not_mem_empty _ hit).elim
  have z := joint_arc_holes (graph F f ∪ tips F) (graph F j ∪ tips F)
    (aug_size F f) (aug_size F j) (aug_cap F f a) (aug_cap F j b)
  rw [inter,tip_card,eq] at z
  rw [z]
  push_cast
  ring

#print axioms disjoint_pair
end Erdos1159.ArcFrame
