import SampleLimit
import ColoredPlane

namespace Erdos1159.SampleReuse
open Finset Real Filter Configuration GeometryPair GeometryAdaptive HistoryGeometry NibbleAdaptive NibbleLimit Handoff
open ProjectivePlane (order)
open scoped Topology
attribute [local instance] Classical.propDecidable
universe u v

/-- A physical, historically fresh, shallow q-point set on every projective
    plane. Each registered point owns a disjoint bundle of previously uncovered
    physical lines. The families may be chosen after the first layer is known. -/
theorem physical_registered (g h : ℕ → ℕ) (fracLen : ℝ) (lp : 0<fracLen) (l1 : fracLen<1)
    (sparse : Tendsto (fun q : ℕ => (g q:ℝ)/q) atTop (𝓝 0))
    (rich : Tendsto (fun q : ℕ => (h q:ℝ)/q) atTop atTop) :
    ∃ D : ℕ, Tendsto (fun q : ℕ => ((witnessCap D q+cap q:ℕ):ℝ)/log q) atTop (𝓝 0) ∧
      Tendsto (precision h) atTop (𝓝 0) ∧
      Tendsto (ownershipFactor fracLen h) atTop (𝓝 (exp (-fracLen))) ∧
      Tendsto (residualFactor fracLen h) atTop (𝓝 (exp (-fracLen))) ∧
      ∀ᶠ q : ℕ in atTop, ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
      [Fintype P] [Fintype L], order P L=q → ∀ (F : Frame P L) (H : Finset (Across F)) (bad : P → Prop),
      h q≤H.card →
      (∀ l : L, (F.r∈l ∨ F.c∈l) → l≠F.horizon →
        (univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad p)).card≤g q) →
      ∃ A C : Finset P, ∃ W : P → Finset (Across F),
        A.card=q ∧ C⊆A ∧ C.card=steps fracLen q ∧
        (∀ p∈A, p∉F.horizon ∧ ¬bad p) ∧
        (∀ l : L, (A.filter (fun p => p∈l)).card<witnessCap D q+cap q) ∧
        (∀ l : L, (F.r∈l ∨ F.c∈l) → (A.filter (fun p => p∈l)).card≤1) ∧
        (∀ p∈C, W p⊆H ∧ (∀ l∈W p, p∈l.val) ∧
           ownershipFactor fracLen h q*H.card≤(q:ℝ)*(W p).card) ∧
        (∀ p∈C, ∀ r∈C, p≠r → Disjoint (W p) (W r)) ∧
        ((H.filter (fun l => ∀ p∈C, p∉l.val)).card:ℝ)≤residualFactor fracLen h q*H.card := by
  classical
  obtain ⟨D,caplim,prec,ownlim,misslim,ev⟩ := registered_limit.{v} g h fracLen lp l1 sparse rich
  refine ⟨D,caplim,prec,ownlim,misslim,?_⟩
  filter_upwards [ev] with q boardData
  intro P L _ _ _ _ ord F H bad many history
  subst q
  let q := order P L
  let e := Colored.axisNumbering F
  let a (l : Across F) : Equiv.Perm (Fin q) := (e.trans (linePerm F l)).trans e.symm
  let point (z : GridRepair.Cell q) := pt F (e z.1) (e z.2)
  have inj : Function.Injective point := by
    intro z t eqn
    obtain ⟨i,j⟩ := pt_coords F eqn
    exact Prod.ext (e.injective i) (e.injective j)
  let bad' (x y : Fin q) := bad (pt F (e x) (e y))
  have eqA (l : Across F) (x : Fin q) : e (a l x)=linePerm F l (e x) := by simp [a]
  have loc (z : GridRepair.Cell q) (l : Across F) : point z∈l.val ↔ z∈GridRepair.graph (a l) := by
    rw [GridRepair.mem_graph,show point z∈l.val ↔ e z.2=linePerm F l (e z.1) from pt_incidence F l _ _,←eqA]
    exact e.injective.eq_iff.trans eq_comm
  have linear (t l : Across F) (ne : t≠l) (x y : Fin q) (hx : a t x=a l x) (hy : a t y=a l y) : x=y :=
    e.injective (crossing F t l ne _ _ (by rw [←eqA,←eqA,hx]) (by rw [←eqA,←eqA,hy]))
  obtain ⟨row,col⟩ := coordinate_history F bad (g q) history
  have rows (x : Fin q) : (univ.filter (bad' x)).card≤g q :=
    (filter_pull e e.injective _ (bad' x) (fun _ h0 => h0)).trans (row (e x))
  have cols (y : Fin q) : (univ.filter (fun x => bad' x y)).card≤g q :=
    (filter_pull e e.injective _ (fun x => bad' x y) (fun _ h0 => h0)).trans (col (e y))
  have num := across_count F
  have size : Fintype.card (Across F)≤q^2 := by dsimp [q]; omega
  obtain ⟨S,R,f,W,sz,trace,good,fix,low,owners,apart,rest,_⟩ :=
    boardData (Across F) a H bad' size many linear rows cols
  let j := (e.symm.trans f).trans e
  let A := GeometryPair.graph F j
  have membership (p : P) : p∈A ↔ ∃ x : Fin q, pt F (e x) (e (f x))=p := by
    rw [show A=GeometryPair.graph F j by rfl,GeometryPair.mem_graph]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨e.symm y,by simp [j]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨e x,by simp [j]⟩
  have cnt (l : Across F) : (hits j (linePerm F l)).card≤(hits f (a l)).card := by
    apply filter_pull e.symm e.symm.injective
    intro x hx
    apply e.injective
    rw [eqA,e.apply_symm_apply]
    exact hx
  let C := S.image point
  let owns (p : P) := if hz : ∃ z∈S, point z=p then W hz.choose else ∅
  have agrees (z) (hz : z∈S) : owns (point z)=W z := by
    have yes : ∃ y∈S, point y=point z := ⟨z,hz,rfl⟩
    dsimp only [owns]
    rw [dif_pos yes,inj yes.choose_spec.2]
  have refineC (p) : p∈C ↔ ∃ z∈S, point z=p := mem_image
  have residual : H.filter (fun l => ∀ p∈C, p∉l.val)=R := by
    ext l
    rw [mem_filter,(true_residual a H _ trace).2 l]
    apply and_congr_right
    intro _
    constructor
    · intro no z hz onL
      exact no _ ((refineC _).mpr ⟨z,hz,rfl⟩) ((loc z l).mpr onL)
    · intro no p hp onL
      obtain ⟨z,hz,rfl⟩ := (refineC p).mp hp
      exact no z hz ((loc z l).mp onL)
  refine ⟨A,C,owns,graph_size F j,?_,(card_image_of_injective _ inj).trans sz,?_,?_,
    fun l ax => graph_axis F _ l ax,?_,?_,by simpa only [residual] using rest⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := (refineC _).mp hp
    exact (membership _).mpr ⟨z.1,by simp only [point,fix z hz]⟩
  · intro p hp
    obtain ⟨x,rfl⟩ := (membership p).mp hp
    exact ⟨cell_affine F _ _,good x⟩
  · intro l
    by_cases ax : F.r∈l ∨ F.c∈l
    · exact (graph_axis F j l ax).trans_lt (by dsimp [cap];omega)
    · let t : Across F := ⟨l,not_or.mp ax⟩
      exact (graph_hits F j t).le.trans_lt ((cnt t).trans_lt (low t))
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := (refineC p).mp hp
    obtain ⟨sub,inc,gain⟩ := owners z hz
    rw [agrees z hz]
    exact ⟨sub.trans (sdiff_subset _ _),fun l hl => (loc z l).mpr (inc l hl),gain⟩
  · intro p hp r hr ne
    obtain ⟨z,hz,rfl⟩ := (refineC p).mp hp
    obtain ⟨t,ht,rfl⟩ := (refineC r).mp hr
    simpa only [agrees z hz,agrees t ht] using apart z hz t ht (fun eqn => ne (congrArg point eqn))

#print axioms physical_registered
end Erdos1159.SampleReuse
