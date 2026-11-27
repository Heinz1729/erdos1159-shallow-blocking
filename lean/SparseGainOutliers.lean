import SparseGainExamples
import ColoredPair
import ColoredBudget

namespace Erdos1159.PencilKernel
open Finset GridRepair NibbleAdaptive
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

/-- Choose a large core task family U before the adversary specifies its
    outliers. For every further X of size at most n, the two full fresh
    permutations hit U and X simultaneously. The second layer responds to
    the actual misses of the completed first layer (Colored.from_colors). -/
theorem uniform_outliers (H : Finset L) (a : L → Equiv.Perm (Fin q))
    (bad : Fin q → Fin q → Prop) (s d n g w b K c k : ℕ)
    (hq : 1<q) (hd : 0<d)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (density : (s*s+2*s)*q+q*d<H.card)
    (holes : ∀ l∈H, ∀ x, ¬bad x (a l x))
    (row : ∀ x, (univ.filter (bad x)).card≤g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (hw : 1≤w) (hb : 0<b) (room : b+2*n≤q)
    (pot : ∀ i≤n, (b+(w-1))^i*Fintype.card L < b^i*w^K)
    (hall : 2*(g+1)+max s n≤q)
    (space : c+k+2*(g+1)+max s n≤q+1) (tail : Fintype.card L*q.choose k<c^k) :
    ∃ W : Finset (Cell q), ∃ U⊆H, W.card=s ∧ s*d≤U.card+s.choose 2 ∧
      (∀ l, l∈U ↔ l∈H ∧ ∃ z∈W, z∈graph (a l)) ∧
      ∀ X⊆H, X.card≤n →
      ∃ f j : Equiv.Perm (Fin q),
        (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
        (∀ z∈W, f z.1=z.2) ∧
        (∀ l, (hits f (a l)).card<2+k ∧ (hits j (a l)).card<2+K+k) ∧
        (∀ l∈U∪X, ∃ x, f x=a l x ∨ j x=a l x) := by
  classical
  obtain ⟨W,U,sz,richW,under,count,mem,mat,peak,_⟩ := dense_instance H a s d hq unique density
  refine ⟨W,U,under,sz,count,mem,?_⟩
  intro X xH xn
  have dis : (residual (U∪X) (BoardLines a) (W∪∅)).card≤n := by
    apply (card_le_card (t:=X) ?_).trans xn
    intro l hl
    obtain ⟨lt,miss⟩ := mem_filter.mp hl
    rcases mem_union.mp lt with u|x
    · obtain ⟨z,hz,hzl⟩ := ((mem l).mp u).2
      exact (disjoint_left.mp miss (mem_union_left _ hz) hzl).elim
    · exact x
  have freshW (z) (hz : z∈W) : ¬bad z.1 z.2 := by
    have deg : d≤(through H (BoardLines a) z).card := (mem_filter.mp (richW hz)).2
    obtain ⟨l,hl⟩ := card_pos.mp (hd.trans_le deg)
    obtain ⟨hlH,hit⟩ := mem_filter.mp hl
    exact (mem_graph _ _).mp hit ▸ holes l hlH z.1
  obtain ⟨f,j,new,frozen,_,bound,all⟩ := Colored.from_colors a (U∪X) W ∅ bad g 2 n w b K c k
    mat (by intro i; simp) (by simp) unique dis
    (by simpa using freshW) (fun l hl => holes l ((union_subset under xH) hl))
    (by simpa using peak) row col hw hb (by simpa using room) pot
    (by simpa [sz] using hall) (by simpa [sz] using space) tail
  exact ⟨f,j,new,frozen,bound,all⟩

#print axioms uniform_outliers

open Filter Real NibbleLimit Handoff
open scoped Topology
universe u

/-- All numerical switches are discharged for q/8 arbitrary new tasks.
    The chosen U and its frozen shallow witnesses precede the outlier
    quantifier. The two caps grow sublogarithmically. -/
theorem linear_outliers_limit :
    ∃ K : ℕ → ℕ, Tendsto (fun q : ℕ => (K q:ℝ)/log q) atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, ∀ (L : Type u) [Fintype L] [DecidableEq L] (H : Finset L)
      (a : L → Equiv.Perm (Fin q)) (bad : Fin q → Fin q → Prop) (s d g : ℕ),
      s≤q/8 → g≤q/8 → 0<d → Fintype.card L≤q^2 →
      (∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) →
      (s*s+2*s)*q+q*d<H.card →
      (∀ l∈H, ∀ x, ¬bad x (a l x)) →
      (∀ x, (univ.filter (bad x)).card≤g) →
      (∀ y, (univ.filter (fun x => bad x y)).card≤g) →
      ∃ W : Finset (Cell q), ∃ U⊆H, W.card=s ∧ s*d≤U.card+s.choose 2 ∧
        (∀ l, l∈U ↔ l∈H ∧ ∃ z∈W, z∈graph (a l)) ∧
        ∀ X⊆H, X.card≤q/8 →
        ∃ f j : Equiv.Perm (Fin q),
          (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
          (∀ z∈W, f z.1=z.2) ∧ (∀ l, (hits f (a l)).card<K q ∧ (hits j (a l)).card<K q) ∧
          (∀ l∈U∪X, ∃ x, f x=a l x ∨ j x=a l x) := by
  classical
  let K := fun q => 2+(witnessCap 4 q+cap q)
  have lg : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have two : Tendsto (fun n : ℕ => (2:ℝ)/log n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop lg
  refine ⟨K,?_,?_⟩
  · simpa [K,Nat.cast_add,add_div] using two.add (completed_cap_sublog 4)
  filter_upwards [Colored.uniform_budgets 4 (by decide),eventually_ge_atTop 32] with q uni hq
  intro L _ _ H a bad s d g sBound gBound hd monitors unique density holes row col
  obtain ⟨hb,room,pot,hall,space,tail⟩ := uni (q/8) g (q/8) (Fintype.card L) le_rfl monitors (by omega) (by omega)
  obtain ⟨W,U,sub,sz,count,mem,all⟩ := uniform_outliers H a bad s d (q/8) g (base q)
    (q-2*(q/8)) (witnessCap 4 q) (Colored.donors 4 q) (cap q) (by omega) hd unique density
    holes row col (by dsimp [base]; omega) hb room pot (by simpa [max_eq_right sBound] using hall)
    (by simpa [max_eq_right sBound] using space) tail
  refine ⟨W,U,sub,sz,count,mem,?_⟩
  intro X xh xn
  obtain ⟨f,j,fresh,keep,capPair,cover⟩ := all X xh xn
  refine ⟨f,j,fresh,keep,?_,cover⟩
  intro l
  obtain ⟨one,two⟩ := capPair l
  dsimp only [K]
  exact ⟨by omega,by omega⟩

#print axioms linear_outliers_limit
end Erdos1159.PencilKernel
