import GeometryPair

namespace Erdos1159.GeometryAdaptive
open Finset Configuration GeometryPair
open ProjectivePlane (order)
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

theorem coordinate_history (F : Frame P L) (bad : P → Prop) (g : ℕ)
    (history : ∀ l : L, (F.r ∈ l ∨ F.c ∈ l) → l ≠ F.horizon →
      (univ.filter (fun p : P => p ∈ l ∧ p ∉ F.horizon ∧ bad p)).card ≤ g) :
    (∀ x, (univ.filter (fun y => bad (pt F x y))).card ≤ g) ∧
    (∀ y, (univ.filter (fun x => bad (pt F x y))).card ≤ g) := by
  classical
  let block := fun x y => bad (pt F x y)
  have row (x) : (univ.filter (block x)).card ≤ g := by
    apply le_trans (filter_pull (pt F x) (fun _ _ e => (pt_coords F e).2)
      (fun p => p ∈ x.val ∧ p ∉ F.horizon ∧ bad p) (block x) (fun y hy => ⟨(cell_ax F x _).1,cell_affine F x _,hy⟩))
    exact history x.val (Or.inl x.prop.1) x.prop.2
  have col (y) : (univ.filter (fun x => block x y)).card ≤ g := by
    apply le_trans (filter_pull (fun x => pt F x y) (fun _ _ e => (pt_coords F e).1)
      (fun p => p ∈ (relabel F y).val ∧ p ∉ F.horizon ∧ bad p) _ (fun x hx => ⟨(cell_ax F x _).2,cell_affine F x _,hx⟩))
    exact history _ (Or.inr (relabel F y).prop.1) (relabel F y).prop.2
  exact ⟨row,col⟩

theorem lift_layers (F : Frame P L) (T : Finset (Across F)) (bad : P → Prop)
    (k r s : ℕ) (hk : 1<k) (f j : Equiv.Perm (Axis F.r F.horizon))
    (clean : ∀ x, ¬bad (pt F x (f x)) ∧ ¬bad (pt F x (j x)) ∧ f x≠j x)
    (low : ∀ i∈(univ : Finset (Across F)), (NibbleAdaptive.hits f (linePerm F i)).card<k ∧
      (NibbleAdaptive.hits j (linePerm F i)).card<k)
    (rem : (NibbleAdaptive.missed T (linePerm F) f).card≤r)
    (remainder : (T.filter (fun l => ∀ x, f x≠linePerm F l x ∧ j x≠linePerm F l x)).card≤s) :
    ∃ A B : Finset P, A.card=order P L ∧ B.card=order P L ∧ Disjoint A B ∧
      (∀ p ∈ A ∪ B, p ∉ F.horizon ∧ ¬bad p) ∧
      (∀ l : L, (A.filter (fun p => p ∈ l)).card < k ∧ (B.filter (fun p => p ∈ l)).card < k) ∧
      (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) →
        (A.filter (fun p => p ∈ l)).card ≤ 1 ∧ (B.filter (fun p => p ∈ l)).card ≤ 1) ∧
      (T.filter (fun l => ∀ p ∈ A, p ∉ l.val)).card ≤ r ∧
      (T.filter (fun l => ∀ p ∈ A ∪ B, p ∉ l.val)).card ≤ s := by
  classical
  let a := linePerm F
  refine ⟨graph F f,graph F j,graph_size F f,graph_size F j,?_,?_,?_,?_,?_,?_⟩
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
    · exact ⟨(graph_axis F f l ax).trans_lt hk,(graph_axis F j l ax).trans_lt hk⟩
    · let t : Across F := ⟨l,not_or.mp ax⟩
      exact ⟨(graph_hits F f t).trans_lt (low t (mem_univ _)).1,
        (graph_hits F j t).trans_lt (low t (mem_univ _)).2⟩
  · exact fun l h => ⟨graph_axis F f l h,graph_axis F j l h⟩
  · have rename : T.filter (fun l => ∀ p ∈ graph F f, p ∉ l.val) = NibbleAdaptive.missed T a f := by
      apply filter_congr
      intro l _
      constructor
      · intro h x e
        exact h _ ((mem_graph F f _).mpr ⟨x,rfl⟩) ((pt_incidence F l _ _).mpr e)
      · intro h p hp hit
        obtain ⟨x,rfl⟩ := (mem_graph F f _).mp hp
        exact h x ((pt_incidence F l _ _).mp hit)
    exact (congrArg Finset.card rename).trans_le rem
  · rw [graph_missed]
    exact remainder

/-- The two-layer theorem on actual points of a finite projective plane
    of arbitrary order. The monitored set is the entire line set and both
    residual bounds are stated using the physical incidence relation. -/
theorem adaptive_points (F : Frame P L) (T : Finset (Across F)) (bad : P → Prop)
    (g b c k r s : ℕ) (hk : 1<k)
    (usable : ∀ l ∈ T, ∀ p : P, p ∉ F.horizon → p ∈ l.val → ¬bad p)
    (history : ∀ l : L, (F.r ∈ l ∨ F.c ∈ l) → l ≠ F.horizon →
      (univ.filter (fun p : P => p ∈ l ∧ p ∉ F.horizon ∧ bad p)).card ≤ g)
    (room₁ : b+2*(g+2)+2 ≤ order P L) (room₂ : c+k+2*(g+1) ≤ order P L+1)
    (first : let n := order P L
      (T.card*(n^2)^n)*c^k < (r+1)*(n^2+b)^n*(c^k-(n^2-n)*n.choose k))
    (second : let n := order P L
      (r*(n^2)^n)*c^k < (s+1)*(n^2+b)^n*(c^k-(n^2-n)*n.choose k)) :
    ∃ A B : Finset P, A.card=order P L ∧ B.card=order P L ∧ Disjoint A B ∧
      (∀ p ∈ A ∪ B, p ∉ F.horizon ∧ ¬bad p) ∧
      (∀ l : L, (A.filter (fun p => p ∈ l)).card < k ∧ (B.filter (fun p => p ∈ l)).card < k) ∧
      (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) →
        (A.filter (fun p => p ∈ l)).card ≤ 1 ∧ (B.filter (fun p => p ∈ l)).card ≤ 1) ∧
      (T.filter (fun l => ∀ p ∈ A, p ∉ l.val)).card ≤ r ∧
      (T.filter (fun l => ∀ p ∈ A ∪ B, p ∉ l.val)).card ≤ s := by
  classical
  let a := linePerm F
  let block := fun x y => bad (pt F x y)
  have usable' (l) (hl : l ∈ T) (x) : ¬block x (a l x) :=
    usable l hl _ (cell_affine F x _) ((pt_incidence F l _ _).mpr rfl)
  obtain ⟨row,col⟩ := coordinate_history F bad g history
  have count := across_count F
  have monitors : (univ : Finset (Across F)).card=(order P L)^2-order P L := by rw [card_univ]; omega
  have n := axis_size _ _ F.hr
  obtain ⟨f,j,clean,low,rem,remainder⟩ := NibbleAdaptive.adaptive_pair T a block usable' univ
    (fun l x => a l x) g b c k r s row col (by rwa [n]) (by rwa [n])
    (by simpa only [n,monitors] using first) (by simpa only [n,monitors] using second)
  exact lift_layers F T bad k r s hk f j clean low rem remainder

#print axioms adaptive_points
end Erdos1159.GeometryAdaptive
