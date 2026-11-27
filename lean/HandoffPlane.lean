import HandoffBatch
import HistoryGeometry

namespace Erdos1159.Handoff
open Finset Configuration GeometryPair GeometryAdaptive HistoryGeometry
open ProjectivePlane (order)
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

/-- Designated tasks and all conclusions refer to actual incidence in any
    finite projective plane. For this corollary the designated tasks are
    empty throughout the forbidden history; the board theorem allows holes. -/
theorem plane_handoff (F : Frame P L) (T O : Finset (Across F)) (bad : P → Prop)
    (g b c k r s w b₂ K c₂ k₂ : ℕ) (hw : 1≤w) (hb : 0<b₂) (hk : 1<k) (hk₂ : 1<K+k₂)
    (untouched : ∀ l∈T∪O, ∀ p : P, p∉F.horizon → p∈l.val → ¬bad p)
    (history : ∀ l : L, (F.r ∈ l ∨ F.c ∈ l) → l ≠ F.horizon →
      (univ.filter (fun p : P => p ∈ l ∧ p ∉ F.horizon ∧ bad p)).card ≤ g)
    (room : b+2*(g+1)+2≤order P L) (cap : c+k+2*g≤order P L+1)
    (reserve : b₂+2*r ≤ order P L)
    (budget : let q := order P L; let m := q^2-q
      (((s+1)*T.card+(r+1)*O.card)*(q^2)^q)*c^k <
      ((r+1)*(s+1))*(q^2+b)^q*(c^k-m*q.choose k))
    (potential : ∀ i≤r, (b₂+(w-1))^i * ((order P L)^2-order P L) < b₂^i * w^K)
    (hall : 2*(g+1)+r≤order P L) (capacity : c₂+k₂+2*(g+1)+r≤order P L+1)
    (peak : ((order P L)^2-order P L)*(order P L).choose k₂ < c₂^k₂) :
    ∃ A B : Finset P, A.card=order P L ∧ B.card=order P L ∧ Disjoint A B ∧
      (∀ p∈A∪B, p∉F.horizon ∧ ¬bad p) ∧
      (∀ l : L, (A.filter (fun p => p∈l)).card<k ∧ (B.filter (fun p => p∈l)).card<K+k₂) ∧
      (∀ l : L, (F.r∈l ∨ F.c∈l) → (A.filter (fun p => p∈l)).card≤1 ∧
        (B.filter (fun p => p∈l)).card≤1) ∧
      (∀ t∈T, ∃ p∈A∪B, p∈t.val) ∧
      (O.filter (fun l => ∀ p∈A∪B, p∉l.val)).card≤s := by
  classical
  let q := order P L
  let e : Fin q ≃ Axis F.r F.horizon := (Fintype.equivFinOfCardEq (axis_size _ _ F.hr)).symm
  let a (l : Across F) : Equiv.Perm (Fin q) := (e.trans (linePerm F l)).trans e.symm
  let bad' (x y : Fin q) := bad (pt F (e x) (e y))
  have eqA (l : Across F) (x : Fin q) : e (a l x)=linePerm F l (e x) := by simp [a]
  have linear (t l : Across F) (ne : t≠l) (x y : Fin q)
      (hx : a t x=a l x) (hy : a t y=a l y) : x=y := by
    apply e.injective
    exact crossing F t l ne _ _ (by rw [←eqA,←eqA,hx]) (by rw [←eqA,←eqA,hy])
  have cleanA (l : Across F) (hl : l∈T∪O) (x : Fin q) : ¬bad' x (a l x) :=
    untouched l hl _ (cell_affine F _ _) ((pt_incidence F l _ _).mpr (eqA l x))
  obtain ⟨row,col⟩ := coordinate_history F bad g history
  have rows (x : Fin q) : (univ.filter (bad' x)).card≤g :=
    (filter_pull e e.injective _ (bad' x) (fun _ h => h)).trans (row (e x))
  have cols (y : Fin q) : (univ.filter (fun x => bad' x y)).card≤g :=
    (filter_pull e e.injective _ (fun x => bad' x y) (fun _ h => h)).trans (col (e y))
  have us (l : Across F) (hl : l∈T∪O) : q≤(univ.filter (fun x => ¬bad' x (a l x))).card := by
    simp [cleanA l hl]
  have av (t : Across F) (ht : t∈T) :
      b₂+2*r≤((GridRepair.graph (a t)).filter (fun z => ¬bad' z.1 z.2)).card := by
    have same : (GridRepair.graph (a t)).filter (fun z => ¬bad' z.1 z.2) = GridRepair.graph (a t) := by
      apply filter_eq_self.mpr
      intro z hz
      rw [←(GridRepair.mem_graph _ _).mp hz]
      exact cleanA _ (mem_union_left _ ht) _
    rwa [same,GridRepair.graph_card]
  have num := across_count F
  have size : (univ : Finset (Across F)).card=q^2-q := by rw [card_univ]; dsimp [q]; omega
  obtain ⟨f,j,ok,low,allT,_,miss⟩ := adaptive_handoff T O univ a bad' q g b c k r s w b₂ K c₂ k₂
    hw hb (fun t _ l _ => linear t l) (fun l hl => by convert us l hl using 1)
    (fun t ht => by convert av t ht using 1) (fun x => by convert rows x using 1)
    (fun y => by convert cols y using 1) room cap (by rw [size]; exact budget)
    (by rw [size]; exact potential) hall capacity (by rw [size]; exact peak)
  let lift (h : Equiv.Perm (Fin q)) := (e.symm.trans h).trans e
  have liftEq (h : Equiv.Perm (Fin q)) (x : Fin q) : lift h (e x)=e (h x) := by simp [lift]
  let A := graph F (lift f)
  let B := graph F (lift j)
  have membership (h : Equiv.Perm (Fin q)) (p : P) :
      p∈graph F (lift h) ↔ ∃ x : Fin q, pt F (e x) (e (h x))=p := by
    rw [mem_graph]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨e.symm y,by simp [lift]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨e x,by rw [liftEq]⟩
  have lineCnt (h : Equiv.Perm (Fin q)) (l : Across F) :
      (NibbleAdaptive.hits (lift h) (linePerm F l)).card≤(NibbleAdaptive.hits h (a l)).card := by
    apply filter_pull e.symm e.symm.injective
    intro x hx
    apply e.injective
    rw [eqA,e.apply_symm_apply]
    exact hx
  refine ⟨A,B,graph_size F _,graph_size F _,?_,?_,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro p hA hB
    obtain ⟨x,rfl⟩ := (membership f p).mp hA
    obtain ⟨y,hy⟩ := (membership j _).mp hB
    obtain ⟨h₁,h₂⟩ := pt_coords F hy
    have ex := e.injective h₁
    subst y
    exact (ok x).2.2 (e.injective h₂).symm
  · intro p hp
    rcases mem_union.mp hp with hA | hB
    · obtain ⟨x,rfl⟩ := (membership f _).mp hA
      exact ⟨cell_affine F _ _,(ok x).1⟩
    · obtain ⟨x,rfl⟩ := (membership j _).mp hB
      exact ⟨cell_affine F _ _,(ok x).2.1⟩
  · intro l
    by_cases ax : F.r∈l ∨ F.c∈l
    · exact ⟨(graph_axis F _ l ax).trans_lt hk,(graph_axis F _ l ax).trans_lt hk₂⟩
    · let t : Across F := ⟨l,not_or.mp ax⟩
      exact ⟨(graph_hits F _ t).le.trans_lt ((lineCnt f t).trans_lt (low t (mem_univ _)).1),
        (graph_hits F _ t).le.trans_lt ((lineCnt j t).trans_lt (low t (mem_univ _)).2)⟩
  · exact fun l hl => ⟨graph_axis F _ l hl,graph_axis F _ l hl⟩
  · intro t ht
    obtain ⟨x,hit | hit⟩ := allT t ht
    · exact ⟨_,mem_union_left _ ((membership f _).mpr ⟨x,rfl⟩),
        (pt_incidence F t _ _).mpr ((congrArg e hit).trans (eqA t x))⟩
    · exact ⟨_,mem_union_right _ ((membership j _).mpr ⟨x,rfl⟩),
        (pt_incidence F t _ _).mpr ((congrArg e hit).trans (eqA t x))⟩
  · apply le_trans _ miss
    apply card_le_card
    intro l hl
    obtain ⟨inO,avoid⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨inO,fun x =>
      ⟨fun hit => avoid _ (mem_union_left _ ((membership f _).mpr ⟨x,rfl⟩))
          ((pt_incidence F l _ _).mpr ((congrArg e hit).trans (eqA l x))),
       fun hit => avoid _ (mem_union_right _ ((membership j _).mpr ⟨x,rfl⟩))
          ((pt_incidence F l _ _).mpr ((congrArg e hit).trans (eqA l x)))⟩⟩

#print axioms plane_handoff
end Erdos1159.Handoff
