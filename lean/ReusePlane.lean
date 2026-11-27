import ReuseLinear
import ColoredPlane

namespace Erdos1159.Reuse
open Finset Configuration GeometryPair GeometryAdaptive HistoryGeometry Colored Filter Real
open ProjectivePlane (order)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Successful sample frequency in the incidence language of an arbitrary
    finite projective plane. Every physical line is monitored, including
    the horizon. The two axis pencils each receive at most one point per line. -/
theorem plane_linear_sample_reuse :
    ∃ B : ℕ → ℕ, Tendsto (fun q : ℕ => (B q:ℝ)/log q) atTop (𝓝 0) ∧
    ∀ᶠ q : ℕ in atTop, ∀ {P L : Type*} [Membership P L] [ProjectivePlane P L]
      [Fintype P] [Fintype L] (F : Frame P L), order P L=q →
      ∀ (H : Finset (Across F)) (bad : P → Prop) (g : ℕ), 12*q≤H.card → 8*g≤q →
      (∀ l∈H, ∀ p : P, p∉F.horizon → p∈l.val → ¬bad p) →
      (∀ l : L, (F.r∈l ∨ F.c∈l) → l≠F.horizon →
        (univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad p)).card≤g) →
      let m := q/2+q/100000
      H.card.choose m≤5000*((H.powersetCard m).filter (fun T =>
        ∃ A : Finset P, A.card=q ∧ (∀ p∈A, p∉F.horizon ∧ ¬bad p) ∧
          (∀ l : L, (A.filter (fun p => p∈l)).card≤B q+1) ∧
          (∀ l : L, (F.r∈l ∨ F.c∈l) → (A.filter (fun p => p∈l)).card≤1) ∧
          (∀ t∈T, ∃ p∈A, p∈t.val))).card := by
  classical
  obtain ⟨B,lb,lim⟩ := linear_sample_reuse
  refine ⟨B,lb,?_⟩
  filter_upwards [lim] with q use
  intro P L _ _ _ _ F eq
  subst q
  intro H bad g enough hist untouched history
  let q := order P L
  let e := axisNumbering F
  let a (l : Across F) : Equiv.Perm (Fin q) := (e.trans (linePerm F l)).trans e.symm
  let bad' (x y : Fin q) := bad (pt F (e x) (e y))
  have eqA (l : Across F) (x : Fin q) : e (a l x)=linePerm F l (e x) := by simp [a]
  have linear (t l : Across F) (ne : t≠l) (x y : Fin q)
      (hx : a t x=a l x) (hy : a t y=a l y) : x=y := by
    apply e.injective
    exact crossing F t l ne _ _ (by rw [←eqA,←eqA,hx]) (by rw [←eqA,←eqA,hy])
  have clean (l) (hl : l∈H) (x : Fin q) : ¬bad' x (a l x) :=
    untouched l hl _ (cell_affine F _ _) ((pt_incidence F l _ _).mpr (eqA l x))
  obtain ⟨row,col⟩ := coordinate_history F bad g history
  have rows (x : Fin q) : (univ.filter (bad' x)).card≤g :=
    (filter_pull e e.injective _ (bad' x) (fun _ h => h)).trans (row (e x))
  have cols (y : Fin q) : (univ.filter (fun x => bad' x y)).card≤g :=
    (filter_pull e e.injective _ (fun x => bad' x y) (fun _ h => h)).trans (col (e y))
  have count := across_count F
  have mon : Fintype.card (Across F)≤q^2 := by dsimp [q]; omega
  have yes := use a H bad' g mon enough hist linear clean (fun x => by convert rows x using 1)
    (fun y => by convert cols y using 1)
  apply yes.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro T ht
  obtain ⟨sample,f,fr,low,cover⟩ := mem_filter.mp ht
  let lift := (e.symm.trans f).trans e
  let A := GeometryPair.graph F lift
  have liftEq (x : Fin q) : lift (e x)=e (f x) := by simp [lift]
  have membership (p : P) : p∈A ↔ ∃ x : Fin q, pt F (e x) (e (f x))=p := by
    rw [show A=GeometryPair.graph F lift from rfl,GeometryPair.mem_graph]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨e.symm y,by simp [lift]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨e x,by rw [liftEq]⟩
  have lineCnt (l : Across F) :
      (NibbleAdaptive.hits lift (linePerm F l)).card≤(NibbleAdaptive.hits f (a l)).card := by
    apply filter_pull e.symm e.symm.injective
    intro x hx
    apply e.injective
    rw [eqA,e.apply_symm_apply]
    exact hx
  refine mem_filter.mpr ⟨sample,A,graph_size F _,?_,?_,fun l hx => graph_axis F _ l hx,?_⟩
  · intro p hp
    obtain ⟨x,rfl⟩ := (membership _).mp hp
    exact ⟨cell_affine F _ _,fr x⟩
  · intro l
    by_cases ax : F.r∈l ∨ F.c∈l
    · exact (graph_axis F _ l ax).trans (by omega)
    · let t : Across F := ⟨l,not_or.mp ax⟩
      exact ((graph_hits F _ t).le.trans ((lineCnt t).trans (low t).le)).trans (by omega)
  · intro t ht
    obtain ⟨x,hx⟩ := cover t ht
    exact ⟨_,(membership _).mpr ⟨x,rfl⟩,(pt_incidence F t _ _).mpr ((congrArg e hx).trans (eqA t x))⟩

#print axioms plane_linear_sample_reuse
end Erdos1159.Reuse
