import PrefixLimit
import ColoredPlane

namespace Erdos1159.Handoff
open Finset Filter Configuration GeometryPair GeometryAdaptive HistoryGeometry NibbleAdaptive NibbleLimit
open ProjectivePlane (order)
open scoped Topology
attribute [local instance] Classical.propDecidable
universe u v

/-- A single actual first point set on any projective plane is fixed before
    the tasks are revealed. The eligibility test counts the lines missed
    by this very point set using physical point--line incidence. -/
theorem physical_universal_prefix (g : ℕ → ℕ) (ρ η : ℝ)
    (nonneg : 0≤ρ) (rho : ρ<1/2) (eps : 0<η)
    (sparse : Tendsto (fun q : ℕ => (g q:ℝ)/q) atTop (𝓝 0)) :
    ∃ J : ℕ, Tendsto (fun q : ℕ => (cap q:ℝ)/Real.log q) atTop (𝓝 0) ∧
      Tendsto (fun q : ℕ => ((witnessCap J q+cap q:ℕ):ℝ)/Real.log q) atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
      [Fintype P] [Fintype L], order P L=q → ∀ (F : Frame P L) (H : Finset (Across F)) (bad : P → Prop),
      (∀ l∈H, ∀ p : P, p∉F.horizon → p∈l.val → ¬bad p) →
      (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) → l≠F.horizon →
        (univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad p)).card≤g q) →
      ∃ A : Finset P, A.card=q ∧ (∀ p∈A, p∉F.horizon ∧ ¬bad p) ∧
        (∀ l : L, (A.filter (fun p => p∈l)).card<cap q) ∧
        (∀ l : L, (F.r∈l ∨ F.c∈l) → (A.filter (fun p => p∈l)).card≤1) ∧
        (((H.filter (fun l => ∀ p∈A, p∉l.val)).card:ℝ)≤H.card*(Real.exp (-1)+η)) ∧
        ∀ T⊆H, ((T.filter (fun l => ∀ p∈A, p∉l.val)).card:ℝ)≤ρ*q →
          ∃ B : Finset P, B.card=q ∧ Disjoint A B ∧ (∀ p∈B, p∉F.horizon ∧ ¬bad p) ∧
            (∀ l : L, (B.filter (fun p => p∈l)).card<witnessCap J q+cap q ∧
              ((A∪B).filter (fun p => p∈l)).card<witnessCap J q+2*cap q) ∧
            (∀ l : L, (F.r∈l ∨ F.c∈l) → (B.filter (fun p => p∈l)).card≤1) ∧
            (∀ l∈T, ∃ p∈A∪B, p∈l.val) := by
  classical
  obtain ⟨J,firstLimit,secondLimit,ev⟩ := universal_prefix_limit.{v} g ρ η nonneg rho eps sparse
  refine ⟨J,firstLimit,secondLimit,?_⟩
  filter_upwards [ev] with q board
  intro P L _ _ _ _ ord F H bad untouched history
  subst q
  let q := order P L
  let e := Colored.axisNumbering F
  let a (l : Across F) : Equiv.Perm (Fin q) := (e.trans (linePerm F l)).trans e.symm
  let bad' (x y : Fin q) := bad (pt F (e x) (e y))
  have eqA (l : Across F) (x : Fin q) : e (a l x)=linePerm F l (e x) := by simp [a]
  have linear (t l : Across F) (ne : t≠l) (x y : Fin q)
      (hx : a t x=a l x) (hy : a t y=a l y) : x=y := by
    apply e.injective
    exact crossing F t l ne _ _ (by rw [←eqA,←eqA,hx]) (by rw [←eqA,←eqA,hy])
  have cleanA (l : Across F) (hl : l∈H) (x : Fin q) : ¬bad' x (a l x) :=
    untouched l hl _ (cell_affine F _ _) ((pt_incidence F l _ _).mpr (eqA l x))
  obtain ⟨row,col⟩ := coordinate_history F bad (g q) history
  have rows (x : Fin q) : (univ.filter (bad' x)).card≤g q :=
    (filter_pull e e.injective _ (bad' x) (fun _ h => h)).trans (row (e x))
  have cols (y : Fin q) : (univ.filter (fun x => bad' x y)).card≤g q :=
    (filter_pull e e.injective _ (fun x => bad' x y) (fun _ h => h)).trans (col (e y))
  have num := across_count F
  have size : (univ : Finset (Across F)).card≤q^2 := by rw [card_univ]; dsimp [q]; omega
  obtain ⟨f,ok,low,miss,after⟩ := board (Across F) H univ a bad' size
    (fun t _ l _ => linear t l) cleanA (fun x => by convert rows x using 1)
    (fun y => by convert cols y using 1)
  let lift (h : Equiv.Perm (Fin q)) := (e.symm.trans h).trans e
  have liftEq (h : Equiv.Perm (Fin q)) (x : Fin q) : lift h (e x)=e (h x) := by simp [lift]
  let A := graph F (lift f)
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
  have misses (T : Finset (Across F)) :
      T.filter (fun l => ∀ p∈A, p∉l.val) = missed T a f := by
    ext l
    simp only [missed,mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro none x hit
      exact none _ ((membership f _).mpr ⟨x,rfl⟩)
        ((pt_incidence F l _ _).mpr ((congrArg e hit).trans (eqA l x)))
    · intro none p hp hl
      obtain ⟨x,rfl⟩ := (membership f _).mp hp
      exact none x (e.injective (((pt_incidence F l _ _).mp hl).trans (eqA l x).symm))
  have geomPeak (h : Equiv.Perm (Fin q)) (D : ℕ) (hd : 1<D)
      (bound : ∀ l∈(univ : Finset (Across F)), (hits h (a l)).card<D) (l : L) :
      ((graph F (lift h)).filter (fun p => p∈l)).card<D := by
    by_cases ax : F.r∈l ∨ F.c∈l
    · exact (graph_axis F _ l ax).trans_lt hd
    · let t : Across F := ⟨l,not_or.mp ax⟩
      exact (graph_hits F _ t).le.trans_lt ((lineCnt h t).trans_lt (bound t (mem_univ _)))
  have capPos : 1<cap q := by dsimp [cap]; omega
  have fpeak := geomPeak f (cap q) capPos low
  refine ⟨A,graph_size F _,?_,fpeak,fun l h => graph_axis F _ l h,?_,?_⟩
  · intro p hp
    obtain ⟨x,rfl⟩ := (membership f _).mp hp
    exact ⟨cell_affine F _ _,ok x⟩
  · rw [misses]; exact miss
  · intro T hT room
    rw [misses] at room
    obtain ⟨j,okj,lowj,allT⟩ := after T hT room
    let B := graph F (lift j)
    refine ⟨B,graph_size F _,?_,?_,?_,fun l h => graph_axis F _ l h,?_⟩
    · apply disjoint_left.mpr
      intro p hA hB
      obtain ⟨x,rfl⟩ := (membership f p).mp hA
      obtain ⟨y,hy⟩ := (membership j _).mp hB
      obtain ⟨h₁,h₂⟩ := pt_coords F hy
      have ex := e.injective h₁
      subst y
      exact (okj x).2 (e.injective h₂).symm
    · intro p hp
      obtain ⟨x,rfl⟩ := (membership j _).mp hp
      exact ⟨cell_affine F _ _,(okj x).1⟩
    · intro l
      have jpeak := geomPeak j (witnessCap J q+cap q) (by omega) lowj l
      refine ⟨jpeak,?_⟩
      rw [filter_union]
      have first : (A.filter (fun p => p∈l)).card<cap q := fpeak l
      have second : (B.filter (fun p => p∈l)).card<witnessCap J q+cap q := jpeak
      exact (card_union_le _ _).trans_lt (by
        change (A.filter (fun p => p∈l)).card + (B.filter (fun p => p∈l)).card < witnessCap J q+2*cap q
        omega)
    · intro t ht
      obtain ⟨x,hit | hit⟩ := allT t ht
      · exact ⟨_,mem_union_left _ ((membership f _).mpr ⟨x,rfl⟩),
          (pt_incidence F t _ _).mpr ((congrArg e hit).trans (eqA t x))⟩
      · exact ⟨_,mem_union_right _ ((membership j _).mpr ⟨x,rfl⟩),
          (pt_incidence F t _ _).mpr ((congrArg e hit).trans (eqA t x))⟩

#print axioms physical_universal_prefix
end Erdos1159.Handoff

