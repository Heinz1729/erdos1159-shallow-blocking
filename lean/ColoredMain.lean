import ColoredPair
import KernelColor

namespace Erdos1159.Colored
open Finset GridRepair NibbleAdaptive NibbleCompletion PencilKernel
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

/-- An unlabelled anchor set of axis degree two, plus arbitrary outliers.
    Each full permutation is fresh. The second is chosen after the first. -/
theorem core_pair (a : L → Equiv.Perm (Fin q)) (T : Finset L) (F : Finset (Cell q))
    (bad : Fin q → Fin q → Prop) (g D n w b K c k : ℕ)
    (axis : ∀ i, (F.filter (fun z => z.1=i)).card≤2 ∧ (F.filter (fun z => z.2=i)).card≤2)
    (uniq : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (light : (residual T (BoardLines a) F).card≤n)
    (clean : ∀ z ∈ F, ¬bad z.1 z.2) (holes : ∀ l∈T, ∀ x, ¬bad x (a l x))
    (low : ∀ l, (F.filter (fun z => a l z.1=z.2)).card≤D)
    (row : ∀ x, (univ.filter (bad x)).card≤g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (hw : 1≤w) (hb : 0<b) (room : b+2*(n+F.card)≤q)
    (pot : ∀ i≤n, (b+(w-1))^i*Fintype.card L < b^i*w^K)
    (hall : 2*(g+1)+(F.card+n)≤q)
    (space : c+k+2*(g+1)+(F.card+n)≤q+1) (tail : Fintype.card L*q.choose k<c^k) :
    ∃ f j : Equiv.Perm (Fin q), (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
      (∀ z∈F, f z.1=z.2 ∨ j z.1=z.2) ∧
      (∀ l, (hits f (a l)).card<D+k ∧ (hits j (a l)).card<D+K+k) ∧
      (∀ l∈T, ∃ x, f x=a l x ∨ j x=a l x) := by
  classical
  obtain ⟨A,B,ab,dis,ar,ac,br,bc⟩ := KernelColor.split F (fun i => (axis i).1) (fun i => (axis i).2)
  have hA : A.card≤F.card := card_le_card (ab ▸ subset_union_left A B)
  have hB : B.card≤F.card := card_le_card (ab ▸ subset_union_right A B)
  have m : max A.card (B.card+n)≤F.card+n := max_le (by omega) (by omega)
  obtain ⟨f,j,fresh,fa,jb,cap,cov⟩ := from_colors a T A B bad g D n w b K c k
    (fun i => ⟨ar i,ac i⟩) (fun i => ⟨br i,bc i⟩) dis uniq (ab.symm ▸ light)
    (ab.symm ▸ clean) holes (ab.symm ▸ low) row col hw hb (by omega) pot (by omega) (by omega) tail
  refine ⟨f,j,fresh,?_,cap,cov⟩
  intro z hz
  rcases mem_union.mp (ab.symm ▸ hz) with h|h
  exact Or.inl (fa _ h)
  exact Or.inr (jb _ h)

#print axioms core_pair
end Erdos1159.Colored
