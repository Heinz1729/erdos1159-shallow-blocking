import Mathlib.Combinatorics.Configuration
import NibbleAdaptive

namespace Erdos1159.GeometryPair
open Finset Configuration Nondegenerate
open HasPoints (mkPoint mkPoint_ax)
open HasLines (mkLine mkLine_ax)
open ProjectivePlane (order)
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

structure Frame (P L : Type*) [Membership P L] where
  horizon : L
  r : P
  c : P
  hr : r ∈ horizon
  hc : c ∈ horizon
  diff : r ≠ c

abbrev Axis (z : P) (h : L) := {v : L // z ∈ v ∧ v ≠ h}
abbrev Across (F : Frame P L) := {l : L // F.r ∉ l ∧ F.c ∉ l}

theorem pencil_size (z : P) :
    (univ.filter (fun a : L => z ∈ a)).card = order P L + 1 := by
  classical
  calc
    _ = Fintype.card {l : L // z ∈ l} := by simp [Fintype.card_subtype]
    _ = _ := by rw [← Nat.card_eq_fintype_card]; exact ProjectivePlane.lineCount_eq L z

theorem axis_size (z : P) (h : L) (hz : z ∈ h) :
    Fintype.card (Axis z h) = order P L := by
  classical
  let S := univ.filter (fun l : L => z ∈ l)
  have hs : (S.erase h).card+1=S.card := card_erase_add_one (mem_filter.mpr ⟨mem_univ _,hz⟩)
  have equal : univ.filter (fun l : L => z ∈ l ∧ l ≠ h) = S.erase h := by
    ext l
    simp [S,and_comm]
  rw [Fintype.card_subtype, equal]
  have size : S.card = order P L + 1 := pencil_size z
  omega

theorem across_count (F : Frame P L) :
    Fintype.card (Across F) + 2*(order P L)+1 = (order P L)^2 + order P L+1 := by
  classical
  let R := univ.filter (fun l : L => F.r ∈ l)
  let C := univ.filter (fun l : L => F.c ∈ l)
  have hi : R ∩ C = {F.horizon} := by
    ext l
    simp only [R,C,mem_inter,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro ⟨u,v⟩
      exact (eq_or_eq u v F.hr F.hc).resolve_left F.diff
    · rintro rfl
      exact ⟨F.hr,F.hc⟩
  have hu := card_union_add_card_inter R C
  rw [hi,card_singleton] at hu
  have hR : R.card = order P L+1 := pencil_size F.r
  have hC : C.card = order P L+1 := pencil_size F.c
  have hd : univ.filter (fun l : L => F.r ∉ l ∧ F.c ∉ l) = univ \ (R ∪ C) := by
    ext l
    simp [R,C,not_or]
  rw [Fintype.card_subtype, hd,card_sdiff (subset_univ _),card_univ,ProjectivePlane.card_lines P L]
  have total := card_le_card (subset_univ (R ∪ C))
  rw [card_univ,ProjectivePlane.card_lines P L] at total
  omega

noncomputable def relabel (F : Frame P L) : Axis F.r F.horizon ≃ Axis F.c F.horizon :=
  Fintype.equivOfCardEq ((axis_size _ _ F.hr).trans (axis_size _ _ F.hc).symm)

theorem axes_distinct (F : Frame P L) (x : Axis F.r F.horizon) (y : Axis F.c F.horizon) :
    x.val ≠ y.val := by
  intro h
  exact x.prop.2 ((eq_or_eq x.prop.1 (h ▸ y.prop.1) F.hr F.hc).resolve_left F.diff)

noncomputable def cell (F : Frame P L) (x : Axis F.r F.horizon) (y : Axis F.c F.horizon) : P :=
  mkPoint (axes_distinct F x y)

theorem cell_ax (F : Frame P L) (x : Axis F.r F.horizon) (y : Axis F.c F.horizon) :
    cell F x y ∈ x.val ∧ cell F x y ∈ y.val := mkPoint_ax _

theorem cell_affine (F : Frame P L) (x : Axis F.r F.horizon) (y : Axis F.c F.horizon) :
    cell F x y ∉ F.horizon := by
  intro h
  have a := ((eq_or_eq (cell_ax F x y).1 x.prop.1 h F.hr).resolve_right x.prop.2)
  have b := ((eq_or_eq (cell_ax F x y).2 y.prop.1 h F.hc).resolve_right y.prop.2)
  exact F.diff (a.symm.trans b)

theorem pencil_unique {h : L} {z p : P} (hz : z ∈ h) (hp : p ∉ h)
    (x y : Axis z h) (hx : p ∈ x.val) (hy : p ∈ y.val) : x=y := by
  apply Subtype.ext
  exact (eq_or_eq hx x.prop.1 hy y.prop.1).resolve_left (fun e => hp (e ▸ hz))

noncomputable def projectAcross (F : Frame P L) (l : Across F) (x : Axis F.r F.horizon) :
    Axis F.c F.horizon := by
  have ne : x.val ≠ l.val := fun h => l.prop.1 (h ▸ x.prop.1)
  let p : P := mkPoint ne
  have hp : p ∈ x.val ∧ p ∈ l.val := mkPoint_ax ne
  have cp : F.c ≠ p := fun h => l.prop.2 ((congrArg (fun t : P => t ∈ l.val) h).mpr hp.2)
  have ap : p ∉ F.horizon := by
    intro h
    have pr := (eq_or_eq hp.1 x.prop.1 h F.hr).resolve_right x.prop.2
    exact l.prop.1 ((congrArg (fun t : P => t ∈ l.val) pr).mp hp.2)
  exact ⟨mkLine cp,(mkLine_ax cp).1,fun e => ap (e ▸ (mkLine_ax cp).2)⟩

theorem project_inc (F : Frame P L) (l : Across F) (x : Axis F.r F.horizon) :
    cell F x (projectAcross F l x) ∈ l.val := by
  have ne : x.val ≠ l.val := fun h => l.prop.1 (h ▸ x.prop.1)
  let p : P := mkPoint ne
  have hp : p ∈ x.val ∧ p ∈ l.val := mkPoint_ax ne
  have cp : F.c ≠ p := fun h => l.prop.2 ((congrArg (fun t : P => t ∈ l.val) h).mpr hp.2)
  have hp' : p ∈ (projectAcross F l x).val := (mkLine_ax cp).2
  have A := cell_ax F x (projectAcross F l x)
  have e := (eq_or_eq A.1 hp.1 A.2 hp').resolve_right (axes_distinct F _ _)
  exact e ▸ hp.2

theorem incidence_iff (F : Frame P L) (l : Across F) (x : Axis F.r F.horizon)
    (y : Axis F.c F.horizon) : cell F x y ∈ l.val ↔ y = projectAcross F l x := by
  constructor
  · intro hyp
    have ne : x.val ≠ l.val := fun h => l.prop.1 (h ▸ x.prop.1)
    have eq := (eq_or_eq (cell_ax F x y).1 (cell_ax F x _).1 hyp (project_inc F l x)).resolve_right ne
    exact pencil_unique F.hc (cell_affine F x y) _ _ (cell_ax F x y).2 (eq ▸ (cell_ax F x _).2)
  · rintro rfl
    exact project_inc F l x

noncomputable def linePerm (F : Frame P L) (l : Across F) : Equiv.Perm (Axis F.r F.horizon) :=
  Equiv.ofBijective (fun x => (relabel F).symm (projectAcross F l x)) (by
    apply Finite.injective_iff_bijective.mp
    intro x y e
    have out := (relabel F).symm.injective e
    let c := projectAcross F l x
    have incx := project_inc F l x
    have incy : cell F y c ∈ l.val := (incidence_iff F l y c).mpr out
    have ne : c.val ≠ l.val := fun h => l.prop.2 (h ▸ c.prop.1)
    have eq := (eq_or_eq (cell_ax F x c).2 (cell_ax F y c).2 incx incy).resolve_right ne
    exact pencil_unique F.hr (cell_affine F x c) x y (cell_ax F x c).1 (eq ▸ (cell_ax F y c).1))

noncomputable def pt (F : Frame P L) (x y : Axis F.r F.horizon) : P := cell F x (relabel F y)

theorem pt_incidence (F : Frame P L) (l : Across F) (x y : Axis F.r F.horizon) :
    pt F x y ∈ l.val ↔ y = linePerm F l x := by
  change cell F x (relabel F y) ∈ l.val ↔ y = (relabel F).symm (projectAcross F l x)
  rw [incidence_iff]
  exact (relabel F).eq_symm_apply.symm

theorem pt_coords (F : Frame P L) {u v x y : Axis F.r F.horizon}
    (e : pt F u v = pt F x y) : u=x ∧ v=y := by
  exact ⟨pencil_unique F.hr (cell_affine F u _) _ _ (cell_ax F u _).1
      ((congrArg (fun t : P => t ∈ x.val) e).mpr (cell_ax F x (relabel F y)).1),
    (relabel F).injective (pencil_unique F.hc (cell_affine F u _) _ _
      (cell_ax F u _).2 ((congrArg (fun t : P => t ∈ (relabel F y).val) e).mpr
        (cell_ax F x (relabel F y)).2))⟩

noncomputable def graph (F : Frame P L) (f : Equiv.Perm (Axis F.r F.horizon)) : Finset P := by
  classical exact univ.image (fun x => pt F x (f x))

theorem mem_graph (F : Frame P L) (f : Equiv.Perm (Axis F.r F.horizon)) (p : P) :
    p ∈ graph F f ↔ ∃ x, pt F x (f x) = p := by classical simp [graph]

theorem graph_size (F : Frame P L) (f : Equiv.Perm (Axis F.r F.horizon)) :
    (graph F f).card = order P L := by
  classical
  rw [graph,card_image_of_injective _ (fun _ _ e => (pt_coords F e).1),card_univ,axis_size _ _ F.hr]

theorem graph_hits (F : Frame P L) (f : Equiv.Perm (Axis F.r F.horizon)) (l : Across F) :
    ((graph F f).filter (fun p => p ∈ l.val)).card =
      (NibbleAdaptive.hits f (linePerm F l)).card := by
  classical
  let g := fun x => pt F x (f x)
  have eq : (graph F f).filter (fun p => p ∈ l.val) = (NibbleAdaptive.hits f (linePerm F l)).image g := by
    ext p
    simp only [graph,mem_filter,mem_image,mem_univ,true_and,NibbleAdaptive.hits]
    constructor
    · rintro ⟨⟨x,rfl⟩,h⟩
      exact ⟨x,(pt_incidence F l _ _).mp h,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact ⟨⟨x,rfl⟩,(pt_incidence F l _ _).mpr h⟩
  rw [eq,card_image_of_injective _ (fun _ _ e => (pt_coords F e).1)]

theorem graph_axis (F : Frame P L) (f : Equiv.Perm (Axis F.r F.horizon)) (l : L)
    (hal : F.r ∈ l ∨ F.c ∈ l) : ((graph F f).filter (fun p => p ∈ l)).card ≤ 1 := by
  classical
  apply card_le_one_iff.mpr
  intro p s hp hs
  obtain ⟨hp,pl⟩ := mem_filter.mp hp
  obtain ⟨hs,sl⟩ := mem_filter.mp hs
  obtain ⟨x,rfl⟩ := (mem_graph F f p).mp hp
  obtain ⟨y,rfl⟩ := (mem_graph F f s).mp hs
  by_cases same : l=F.horizon
  · exact (cell_affine F x _ (same ▸ pl)).elim
  · rcases hal with hr | hc
    · let a : Axis F.r F.horizon := ⟨l,hr,same⟩
      have ex := pencil_unique F.hr (cell_affine F x _) x a (cell_ax F x _).1 pl
      have ey := pencil_unique F.hr (cell_affine F y _) y a (cell_ax F y _).1 sl
      rw [ex.trans ey.symm]
    · let a : Axis F.c F.horizon := ⟨l,hc,same⟩
      have ex := pencil_unique F.hc (cell_affine F x _) _ a (cell_ax F x _).2 pl
      have ey := pencil_unique F.hc (cell_affine F y _) _ a (cell_ax F y _).2 sl
      have e := f.injective ((relabel F).injective (ex.trans ey.symm))
      rw [e]

theorem graph_missed (F : Frame P L) (T : Finset (Across F))
    (f j : Equiv.Perm (Axis F.r F.horizon)) :
    T.filter (fun l => ∀ p ∈ graph F f ∪ graph F j, p ∉ l.val) =
    T.filter (fun l => ∀ x, f x ≠ linePerm F l x ∧ j x ≠ linePerm F l x) := by
  classical
  apply filter_congr
  intro l _
  constructor
  · intro miss x
    exact ⟨fun eq => miss _ (mem_union_left _ ((mem_graph F f _).mpr ⟨x,rfl⟩))
        ((pt_incidence F l _ _).mpr eq),
      fun eq => miss _ (mem_union_right _ ((mem_graph F j _).mpr ⟨x,rfl⟩))
        ((pt_incidence F l _ _).mpr eq)⟩
  · intro miss p hp hp'
    rcases mem_union.mp hp with hf | hj
    · obtain ⟨x,rfl⟩ := (mem_graph F f _).mp hf
      exact (miss x).1 ((pt_incidence F l _ _).mp hp')
    · obtain ⟨x,rfl⟩ := (mem_graph F j _).mp hj
      exact (miss x).2 ((pt_incidence F l _ _).mp hp')

theorem filter_pull {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (inj : Function.Injective f) (A : β → Prop) (B : α → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ x, B x → A (f x)) : (univ.filter B).card ≤ (univ.filter A).card := by
  classical
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp hx).2⟩

/-- Two disjoint affine point sets in an arbitrary projective plane of order 101.
    The history and all conclusions here are predicates on actual physical points. -/
theorem geometric_order101 (F : Frame P L) (size : order P L = 101)
    (T : Finset (Across F)) (bad : P → Prop)
    (usable : ∀ l ∈ T, ∀ p : P, p ∈ l.val → ¬bad p)
    (history : ∀ l : L, (F.r ∈ l ∨ F.c ∈ l) → l ≠ F.horizon →
      (univ.filter (fun p : P => p ∈ l ∧ bad p)).card ≤ 2) :
    ∃ A B : Finset P, A.card=101 ∧ B.card=101 ∧ Disjoint A B ∧
      (∀ p ∈ A ∪ B, p ∉ F.horizon ∧ ¬bad p) ∧
      (∀ l : L, (A.filter (fun p => p ∈ l)).card ≤ 10 ∧ (B.filter (fun p => p ∈ l)).card ≤ 10) ∧
      (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) →
        (A.filter (fun p => p ∈ l)).card ≤ 1 ∧ (B.filter (fun p => p ∈ l)).card ≤ 1) ∧
      6*(T.filter (fun l => ∀ p ∈ A ∪ B, p ∉ l.val)).card ≤ T.card := by
  classical
  let a := linePerm F
  let b := fun x y => bad (pt F x y)
  have usable' (l) (hl : l ∈ T) (x) : ¬b x (a l x) :=
    usable l hl _ ((pt_incidence F l _ _).mpr rfl)
  have row (x) : (univ.filter (b x)).card ≤ 2 := by
    apply le_trans (filter_pull (pt F x) (fun _ _ e => (pt_coords F e).2)
      (fun p => p ∈ x.val ∧ bad p) (b x) (fun y hy => ⟨(cell_ax F x _).1,hy⟩))
    exact history x.val (Or.inl x.prop.1) x.prop.2
  have col (y) : (univ.filter (fun x => b x y)).card ≤ 2 := by
    apply le_trans (filter_pull (fun x => pt F x y) (fun _ _ e => (pt_coords F e).1)
      (fun p => p ∈ (relabel F y).val ∧ bad p) _ (fun x hx => ⟨(cell_ax F x _).2,hx⟩))
    exact history _ (Or.inr (relabel F y).prop.1) (relabel F y).prop.2
  have count := across_count F
  rw [size] at count
  have monitors : (univ : Finset (Across F)).card ≤ 10100 := by rw [card_univ]; omega
  obtain ⟨f,j,clean,low,remainder⟩ := NibbleAdaptive.order101 ((axis_size _ _ F.hr).trans size)
    T a b usable' univ (fun l x => a l x) monitors row col
  refine ⟨graph F f,graph F j,(graph_size F f).trans size,(graph_size F j).trans size,?_,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro p hp hj
    obtain ⟨x,rfl⟩ := (mem_graph F f _).mp hp
    obtain ⟨y,eq⟩ := (mem_graph F j _).mp hj
    obtain ⟨ex,ey⟩ := pt_coords F eq
    subst y
    exact (clean x).2.2 ey.symm
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨x,rfl⟩ := (mem_graph F f _).mp hp
      exact ⟨cell_affine F x _,(clean x).1⟩
    · obtain ⟨x,rfl⟩ := (mem_graph F j _).mp hp
      exact ⟨cell_affine F x _,(clean x).2.1⟩
  · intro l
    by_cases ax : F.r ∈ l ∨ F.c ∈ l
    · exact ⟨(graph_axis F f l ax).trans (by decide),(graph_axis F j l ax).trans (by decide)⟩
    · let t : Across F := ⟨l,not_or.mp ax⟩
      exact ⟨(graph_hits F f t).trans_le (low t (mem_univ _)).1,
        (graph_hits F j t).trans_le (low t (mem_univ _)).2⟩
  · exact fun l h => ⟨graph_axis F f l h,graph_axis F j l h⟩
  · rw [graph_missed]
    exact remainder

#print axioms geometric_order101

end Erdos1159.GeometryPair
