import SparseGainCore
import GridRepair
import HandoffAnchors

namespace Erdos1159.PencilKernel
open Finset GridRepair NibbleAdaptive NibbleCompletion
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

abbrev BoardLines (a : L → Equiv.Perm (Fin q)) (l : L) := graph (a l)

private theorem graph_linear (a : L → Equiv.Perm (Fin q))
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    {l m : L} (ne : l≠m) {x y : Cell q}
    (xl : x∈graph (a l)) (yl : y∈graph (a l))
    (xm : x∈graph (a m)) (ym : y∈graph (a m)) : x=y := by
  simp only [mem_graph] at xl yl xm ym
  have rows := unique l m ne x.1 y.1 (xl.trans xm.symm) (yl.trans ym.symm)
  exact Prod.ext rows (xl.symm.trans ((congrArg (a l) rows).trans yl))

/-- Exact two-layer coverage of a pencil-compressible task family. The
    presumed small transversal W need not satisfy any matching or peak bound.
    The first layer is determined solely by the observed task degrees. -/
theorem partial_cover (a : L → Equiv.Perm (Fin q)) (T : Finset L)
    (W : Finset (Cell q)) (s w b K : ℕ)
    (small : W.card ≤ s) (covers : ∀ l ∈ T, ∃ z ∈ W, z∈graph (a l))
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (hw : 1≤w) (hb : 0<b) (hK : 0<K)
    (room : b+2*((s-(centers T (BoardLines a) s).card)*s) ≤ q)
    (potential : ∀ i ≤ (s-(centers T (BoardLines a) s).card)*s,
      (b+(w-1))^i*Fintype.card L < b^i*w^K) :
    ∃ S : Finset (Cell q),
      let F := centers T (BoardLines a) s
      F ⊆ W ∧ S.card ≤ (s-F.card)*s ∧ Disjoint F S ∧
      S ⊆ (residual T (BoardLines a) F).biUnion (BoardLines a) ∧
      (∀ l∈T, ∃ z∈F∪S, z∈graph (a l)) ∧
      (∀ i, (S.filter (fun z => z.1=i)).card≤1 ∧ (S.filter (fun z => z.2=i)).card≤1) ∧
      (∀ l, (S.filter (fun z => a l z.1=z.2)).card≤K) := by
  classical
  let F := centers T (BoardLines a) s
  let R := residual T (BoardLines a) F
  obtain ⟨inside,lim⟩ := kernel T (BoardLines a) W s small covers
    (fun _ _ _ _ ne _ xl _ yl xm ym => graph_linear a unique ne xl yl xm ym)
  obtain ⟨S,size,support,hit,axis,peak⟩ :=
    shallow_partial_matching a R w b K unique hw hb hK
      ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 lim) b).trans room) (potential _ lim)
  have sep : Disjoint F S := by
    apply disjoint_left.mpr
    intro z zF zS
    obtain ⟨l,hl,zl⟩ := mem_biUnion.mp (support zS)
    exact disjoint_left.mp (mem_filter.mp hl).2 zF zl
  refine ⟨S,inside,size.trans lim,sep,support,?_,?_,peak⟩
  · intro l hl
    by_cases old : Disjoint F (graph (a l))
    · obtain ⟨i,hi⟩ := hit l (mem_filter.mpr ⟨hl,old⟩)
      exact ⟨_,mem_union_right _ hi,(mem_graph _ _).mpr rfl⟩
    · obtain ⟨z,zF,zl⟩ := not_disjoint_iff.mp old
      exact ⟨z,mem_union_left _ zF,zl⟩
  · intro i
    exact ⟨(axis i).1.trans (min_le_left _ _),(axis i).2.trans (min_le_left _ _)⟩

#print axioms partial_cover
end Erdos1159.PencilKernel
