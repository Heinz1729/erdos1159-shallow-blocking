import ColoredMain
import HistoryGeometry

namespace Erdos1159.Colored
open Finset Configuration GeometryPair GeometryAdaptive HistoryGeometry PencilKernel
open ProjectivePlane (order)
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

/-- The nondegeneracy axiom supplies two distinct points on a common horizon. -/
theorem frame_exists : Nonempty (Frame P L) := by
  obtain ⟨_,r,c,_,h,l,_,_,_,rh,rl,_,ch,cl⟩ := @ProjectivePlane.exists_config P L _ _
  exact ⟨⟨h,r,c,rh,ch,fun eq => cl (eq ▸ rl)⟩⟩

/-- A row numbering for every frame. The theorem accepts any such numbering. -/
noncomputable def axisNumbering (F : Frame P L) : Fin (order P L) ≃ Axis F.r F.horizon :=
  (Fintype.equivFinOfCardEq (axis_size _ _ F.hr)).symm

/-- A two-axial physical repair in an arbitrary finite projective plane.
    All kernel cleanliness, misses and loads are stated in point--line incidence.
    The numbering is arbitrary and a numbering always exists by axis_size. -/
theorem plane_core_pair (F : Frame P L) (e : Fin (order P L) ≃ Axis F.r F.horizon)
    (T : Finset (Across F)) (C : Finset (GridRepair.Cell (order P L))) (bad : P → Prop)
    (g D n w b K c k : ℕ)
    (axis : ∀ i, (C.filter (fun z => z.1=i)).card≤2 ∧ (C.filter (fun z => z.2=i)).card≤2)
    (light : (T.filter (fun l => ∀ z∈C, pt F (e z.1) (e z.2) ∉ l.val)).card≤n)
    (clean : ∀ z∈C, ¬bad (pt F (e z.1) (e z.2)))
    (untouched : ∀ l∈T, ∀ p : P, p∉F.horizon → p∈l.val → ¬bad p)
    (low : ∀ l : Across F, (C.filter (fun z => pt F (e z.1) (e z.2) ∈ l.val)).card≤D)
    (history : ∀ l : L, (F.r ∈ l ∨ F.c ∈ l) → l ≠ F.horizon →
      (univ.filter (fun p : P => p ∈ l ∧ p ∉ F.horizon ∧ bad p)).card ≤ g)
    (hw : 1≤w) (hb : 0<b) (hk : 1<D+k)
    (reserve : b+2*(n+C.card)≤order P L)
    (pot : ∀ i≤n, (b+(w-1))^i*((order P L)^2-order P L) < b^i*w^K)
    (hall : 2*(g+1)+(C.card+n)≤order P L)
    (space : c+k+2*(g+1)+(C.card+n)≤order P L+1)
    (tail : ((order P L)^2-order P L)*(order P L).choose k<c^k) :
    ∃ A B : Finset P, A.card=order P L ∧ B.card=order P L ∧ Disjoint A B ∧
      (∀ p∈A∪B, p∉F.horizon ∧ ¬bad p) ∧
      (∀ z∈C, pt F (e z.1) (e z.2) ∈ A∪B) ∧
      (∀ l : L, (A.filter (fun p => p∈l)).card<D+k ∧
        (B.filter (fun p => p∈l)).card<D+K+k ∧ ((A∪B).filter (fun p => p∈l)).card<2*D+K+2*k) ∧
      (∀ l : L, (F.r∈l ∨ F.c∈l) → (A.filter (fun p => p∈l)).card≤1 ∧
        (B.filter (fun p => p∈l)).card≤1) ∧
      (∀ t∈T, ∃ p∈A∪B, p∈t.val) := by
  classical
  let q := order P L
  let a (l : Across F) : Equiv.Perm (Fin q) := (e.trans (linePerm F l)).trans e.symm
  let bad' (x y : Fin q) := bad (pt F (e x) (e y))
  have eqA (l : Across F) (x : Fin q) : e (a l x)=linePerm F l (e x) := by simp [a]
  have linear (t l : Across F) (ne : t≠l) (x y : Fin q)
      (hx : a t x=a l x) (hy : a t y=a l y) : x=y := by
    apply e.injective
    exact crossing F t l ne _ _ (by rw [←eqA,←eqA,hx]) (by rw [←eqA,←eqA,hy])
  have agrees (l : Across F) (z : GridRepair.Cell q) :
      a l z.1=z.2 ↔ pt F (e z.1) (e z.2)∈l.val := by
    rw [pt_incidence]
    constructor
    · intro h
      exact (congrArg e h).symm.trans (eqA l z.1)
    · intro h
      exact e.injective ((eqA l z.1).trans h.symm)
  have cleanA (l : Across F) (hl : l∈T) (x : Fin q) : ¬bad' x (a l x) :=
    untouched l hl _ (cell_affine F _ _) ((pt_incidence F l _ _).mpr (eqA l x))
  obtain ⟨row,col⟩ := coordinate_history F bad g history
  have rows (x : Fin q) : (univ.filter (bad' x)).card≤g :=
    (filter_pull e e.injective _ (bad' x) (fun _ h => h)).trans (row (e x))
  have cols (y : Fin q) : (univ.filter (fun x => bad' x y)).card≤g :=
    (filter_pull e e.injective _ (fun x => bad' x y) (fun _ h => h)).trans (col (e y))
  have light' : (residual T (BoardLines a) C).card≤n := by
    refine (card_le_card ?_).trans light
    intro l hl
    obtain ⟨lt,dis⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨lt,fun z hz onLine => disjoint_left.mp dis hz
      ((GridRepair.mem_graph _ _).mpr ((agrees l z).mpr onLine))⟩
  have low' (l : Across F) : (C.filter (fun z => a l z.1=z.2)).card≤D := by
    refine (card_le_card ?_).trans (low l)
    intro z hz
    obtain ⟨hz,onLine⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,(agrees l z).mp onLine⟩
  have num := across_count F
  have size : Fintype.card (Across F)=q^2-q := by dsimp [q]; omega
  obtain ⟨f,j,ok,core,lows,allT⟩ := core_pair a T C bad' g D n w b K c k
    axis linear light' clean cleanA low' (fun x => by convert rows x using 1)
    (fun y => by convert cols y using 1) hw hb reserve (by rw [size]; exact pot)
    hall space (by rw [size]; exact tail)
  let lift (h : Equiv.Perm (Fin q)) := (e.symm.trans h).trans e
  have liftEq (h : Equiv.Perm (Fin q)) (x : Fin q) : lift h (e x)=e (h x) := by simp [lift]
  let A := graph F (lift f)
  let B := graph F (lift j)
  have membership (h : Equiv.Perm (Fin q)) (p : P) :
      p∈graph F (lift h) ↔ ∃ x : Fin q, pt F (e x) (e (h x))=p := by
    rw [GeometryPair.mem_graph]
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
  · intro z hz
    rcases core z hz with hit | hit
    · exact mem_union_left _ ((membership f _).mpr ⟨z.1,by rw [hit]⟩)
    · exact mem_union_right _ ((membership j _).mpr ⟨z.1,by rw [hit]⟩)
  · intro l
    have bounds : (A.filter (fun p => p∈l)).card<D+k ∧ (B.filter (fun p => p∈l)).card<D+K+k := by
      by_cases ax : F.r∈l ∨ F.c∈l
      · exact ⟨(graph_axis F _ l ax).trans_lt hk,(graph_axis F _ l ax).trans_lt (by omega)⟩
      · let t : Across F := ⟨l,not_or.mp ax⟩
        exact ⟨(graph_hits F _ t).le.trans_lt ((lineCnt f t).trans_lt (lows t).1),
          (graph_hits F _ t).le.trans_lt ((lineCnt j t).trans_lt (lows t).2)⟩
    refine ⟨bounds.1,bounds.2,?_⟩
    rw [filter_union]
    exact (card_union_le _ _).trans_lt (by omega)
  · exact fun l hl => ⟨graph_axis F _ l hl,graph_axis F _ l hl⟩
  · intro t ht
    obtain ⟨x,hit | hit⟩ := allT t ht
    · exact ⟨_,mem_union_left _ ((membership f _).mpr ⟨x,rfl⟩),
        (pt_incidence F t _ _).mpr ((congrArg e hit).trans (eqA t x))⟩
    · exact ⟨_,mem_union_right _ ((membership j _).mpr ⟨x,rfl⟩),
        (pt_incidence F t _ _).mpr ((congrArg e hit).trans (eqA t x))⟩

#print axioms plane_core_pair
end Erdos1159.Colored

