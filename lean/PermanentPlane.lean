import PermanentGeneral
import ColoredPlane

namespace Erdos1159.PermanentTask
open Finset Real Filter Configuration GeometryPair GeometryAdaptive HistoryGeometry NibbleAdaptive NibbleLimit
open ProjectivePlane (order)
open scoped Topology
attribute [local instance] Classical.propDecidable
universe u v

/-- On an arbitrary projective plane, a positive fraction of points in one
    complete fresh transversal each carry many target lines containing no other
    point of that *completed* transversal. Tasks may pass through old points. -/
theorem physical_private_centers :
    0<historyConstant ∧ Tendsto (fun q : ℕ => (cap q:ℝ)/log q) atTop (𝓝 0) ∧
    ∀ᶠ q : ℕ in atTop, ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
      [Fintype P] [Fintype L], order P L=q → ∀ (F : Frame P L) (T : Finset (Across F))
      (bad : P → Prop) (g : ℕ), 8*g≤q → q≤T.card →
      (∀ l : L, (F.r∈l ∨ F.c∈l) → l≠F.horizon →
        (univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad p)).card≤g) →
      ∃ A : Finset P, A.card=q ∧ (∀ p∈A, p∉F.horizon ∧ ¬bad p) ∧
        (∀ l : L, (A.filter (fun p => p∈l)).card<cap q) ∧
        (∀ l : L, (F.r∈l ∨ F.c∈l) → (A.filter (fun p => p∈l)).card≤1) ∧
        ⌊historyConstant^2*q/256⌋₊ ≤ (A.filter (fun p =>
          ⌊historyConstant*T.card/(8*q)⌋₊ ≤
            (T.filter (fun l => p∈l.val ∧ ∀ v∈A, v∈l.val → v=p)).card)).card := by
  classical
  obtain ⟨positive,sublog,ev⟩ := many_private_history_centers.{v}
  refine ⟨positive,sublog,?_⟩
  filter_upwards [ev] with q board
  intro P L _ _ _ _ ord F T bad g thin many history
  subst q
  let q := order P L
  let e := Colored.axisNumbering F
  let a (l : Across F) : Equiv.Perm (Fin q) := (e.trans (linePerm F l)).trans e.symm
  let bad' (x y : Fin q) := bad (pt F (e x) (e y))
  have eqA (l : Across F) (x : Fin q) : e (a l x)=linePerm F l (e x) := by simp [a]
  have linear (t l : Across F) (ne : t≠l) (x y : Fin q)
      (hx : a t x=a l x) (hy : a t y=a l y) : x=y :=
    e.injective (crossing F t l ne _ _ (by rw [←eqA,←eqA,hx]) (by rw [←eqA,←eqA,hy]))
  obtain ⟨row,col⟩ := coordinate_history F bad g history
  have rows (x : Fin q) : (univ.filter (bad' x)).card≤g :=
    (filter_pull e e.injective _ (bad' x) (fun _ h => h)).trans (row (e x))
  have cols (y : Fin q) : (univ.filter (fun x => bad' x y)).card≤g :=
    (filter_pull e e.injective _ (fun x => bad' x y) (fun _ h => h)).trans (col (e y))
  have num := across_count F
  have size : (univ : Finset (Across F)).card≤q^2 := by rw [card_univ];dsimp [q];omega
  obtain ⟨f,good,low,win⟩ := board T univ a bad' g thin many size rows cols linear
  let j := (e.symm.trans f).trans e
  let point (x : Fin q) := pt F (e x) (e (f x))
  let A := GeometryPair.graph F j
  have inj : Function.Injective point := fun _ _ h => e.injective (pt_coords F h).1
  have membership (p : P) : p∈A ↔ ∃ x, point x=p := by
    rw [show A=GeometryPair.graph F j by rfl,GeometryPair.mem_graph]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨e.symm y,by simp [point,j]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨e x,by simp [point,j]⟩
  have loc (l : Across F) (x : Fin q) : point x∈l.val ↔ f x=a l x := by
    rw [show point x∈l.val ↔ e (f x)=linePerm F l (e x) from pt_incidence F l _ _,←eqA]
    exact e.injective.eq_iff
  have cnt (l : Across F) : (hits j (linePerm F l)).card≤(hits f (a l)).card := by
    apply filter_pull e.symm e.symm.injective
    intro x hx
    apply e.injective
    rw [eqA,e.apply_symm_apply]
    exact hx
  let h := ⌊historyConstant*T.card/(8*q)⌋₊
  let winners := centers T a bad' f h
  let priv (p : P) := T.filter (fun l => p∈l.val ∧ ∀ v∈A, v∈l.val → v=p)
  have imageSub : winners.image point ⊆ A.filter (fun p => h≤(priv p).card) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have enough : h≤owned T a bad' f x := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨(membership _).mpr ⟨x,rfl⟩,enough.trans (card_le_card ?_)⟩
    intro l hl
    obtain ⟨ht,w⟩ := mem_filter.mp hl
    obtain ⟨_,incident,sole⟩ := mem_private.mp w
    refine mem_filter.mpr ⟨ht,(loc l x).mpr incident,?_⟩
    intro v hv vl
    obtain ⟨y,rfl⟩ := (membership _).mp hv
    have eqn : y=x := by by_contra ne; exact sole y ne ((loc l y).mp vl)
    exact congrArg point eqn
  refine ⟨A,graph_size F j,?_,?_,fun l ax => graph_axis F j l ax,?_⟩
  · intro p hp
    obtain ⟨x,rfl⟩ := (membership _).mp hp
    exact ⟨cell_affine F _ _,good x⟩
  · intro l
    by_cases ax : F.r∈l ∨ F.c∈l
    · exact (graph_axis F j l ax).trans_lt (by dsimp [cap];omega)
    · let t : Across F := ⟨l,not_or.mp ax⟩
      exact (graph_hits F j t).le.trans_lt ((cnt t).trans_lt (low t (mem_univ t)))
  · have cover := card_le_card imageSub
    rw [card_image_of_injective _ inj] at cover
    exact win.trans cover

#print axioms physical_private_centers
end Erdos1159.PermanentTask
