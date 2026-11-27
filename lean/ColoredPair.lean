import ColoredReserve

namespace Erdos1159.Colored
open Finset GridRepair NibbleAdaptive NibbleCompletion PencilKernel
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

theorem fill (a : L → Equiv.Perm (Fin q)) (S : Finset (Cell q))
    (bad : Fin q → Fin q → Prop) (g D c k : ℕ) (mat : Matching S)
    (clean : ∀ z ∈ S, ¬bad z.1 z.2)
    (low : ∀ l, (S.filter (fun z => a l z.1=z.2)).card≤D)
    (row : ∀ x, (univ.filter (bad x)).card≤g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (hall : 2*g+S.card≤q) (space : c+k+2*g+S.card≤q+1)
    (tail : Fintype.card L*q.choose k<c^k) :
    ∃ f : Equiv.Perm (Fin q), (∀ x, ¬bad x (f x)) ∧ (∀ z ∈ S, f z.1=z.2) ∧
      (∀ l, (hits f (a l)).card<D+k) := by
  classical
  obtain ⟨p,pfix,pcell⟩ := extend_part S mat
  have s := free_room S
  have lim : (free S).card≤q := by simpa using (card_le_univ (free S))
  obtain ⟨f,fr,avoid,h⟩ := shallow_completion (free S) p bad g c k row col
    (fun x hx => clean _ (pcell x hx)) (by omega) univ (fun l x => a l x)
    (by omega) (by simpa using (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.choose_le_choose k lim)) tail))
  refine ⟨f,avoid,fun z hz => ?_,fun l => hit_bound S p f (a l) D k pcell fr (low l) (h l (mem_univ _))⟩
  have fixed : z.1∉free S := by simpa [free] using mem_image_of_mem Prod.fst hz
  exact (fr _ fixed).trans (pfix _ hz)

private theorem add_mem {X : Type*} [Fintype X] [DecidableEq X] (A B : X → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred (fun x => A x ∨ B x)] (g : ℕ)
    (a : (univ.filter A).card≤g) (b : (univ.filter B).card≤1) :
    (univ.filter (fun x => A x ∨ B x)).card≤g+1 := by
  classical
  have eq : univ.filter (fun x => A x ∨ B x)=univ.filter A ∪ univ.filter B := by ext; simp
  rw [eq]
  exact (card_union_le _ _).trans (Nat.add_le_add a b)

private theorem cell_row (B : Finset (Cell q)) (mat : Matching B) (x : Fin q) :
    (univ.filter (fun y => (x,y)∈B)).card≤1 := by
  apply card_le_one.mpr
  intro u hu v hv
  exact congrArg Prod.snd (card_le_one_iff.mp (mat x).1
    (mem_filter.mpr ⟨(mem_filter.mp hu).2,rfl⟩) (mem_filter.mpr ⟨(mem_filter.mp hv).2,rfl⟩))

private theorem cell_col (B : Finset (Cell q)) (mat : Matching B) (y : Fin q) :
    (univ.filter (fun x => (x,y)∈B)).card≤1 := by
  apply card_le_one.mpr
  intro u hu v hv
  exact congrArg Prod.fst (card_le_one_iff.mp (mat y).2
    (mem_filter.mpr ⟨(mem_filter.mp hu).2,rfl⟩) (mem_filter.mpr ⟨(mem_filter.mp hv).2,rfl⟩))

set_option maxHeartbeats 1600000 in
/-- Freeze both colors of a small core. First choose a complete fresh layer.
    The second color repairs only the observed misses not hit by its anchors. -/
theorem from_colors (a : L → Equiv.Perm (Fin q)) (T : Finset L) (A B : Finset (Cell q))
    (bad : Fin q → Fin q → Prop) (g D n w b K c k : ℕ) (ma : Matching A) (mb : Matching B)
    (dis : Disjoint A B) (uniq : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (light : (residual T (BoardLines a) (A∪B)).card≤n)
    (clean : ∀ z ∈ A∪B, ¬bad z.1 z.2) (holes : ∀ l∈T, ∀ x, ¬bad x (a l x))
    (low : ∀ l, ((A∪B).filter (fun z => a l z.1=z.2)).card≤D)
    (row : ∀ x, (univ.filter (bad x)).card≤g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (hw : 1≤w) (hb : 0<b) (room : b+2*(n+B.card)≤q)
    (pot : ∀ i≤n, (b+(w-1))^i*Fintype.card L < b^i*w^K)
    (hall : 2*(g+1)+max A.card (B.card+n)≤q)
    (space : c+k+2*(g+1)+max A.card (B.card+n)≤q+1) (tail : Fintype.card L*q.choose k<c^k) :
    ∃ f j : Equiv.Perm (Fin q), (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
      (∀ z∈A, f z.1=z.2) ∧ (∀ z∈B, j z.1=z.2) ∧
      (∀ l, (hits f (a l)).card<D+k ∧ (hits j (a l)).card<D+K+k) ∧
      (∀ l∈T, ∃ x, f x=a l x ∨ j x=a l x) := by
  classical
  let bad₁ := fun x y => bad x y ∨ (x,y)∈B
  have pA := le_max_left A.card (B.card+n)
  have pB := le_max_right A.card (B.card+n)
  have sublow (C : Finset (Cell q)) (sub : C⊆A∪B) (l) :
      (C.filter (fun z => a l z.1=z.2)).card≤D :=
    (card_le_card (filter_subset_filter _ sub)).trans (low l)
  have r₁ (x) : (univ.filter (bad₁ x)).card≤g+1 := by
    convert add_mem _ _ _ (row x) (cell_row B mb x) using 1
  have c₁ (y) : (univ.filter (fun x => bad₁ x y)).card≤g+1 := by
    convert add_mem _ _ _ (col y) (cell_col B mb y) using 1
  obtain ⟨f,fresh,fx,fcap⟩ := fill a A bad₁ (g+1) D c k ma
    (fun z hz => not_or.mpr ⟨clean z (mem_union_left _ hz),disjoint_left.mp dis hz⟩)
    (sublow A (subset_union_left _ _)) (fun x => by convert r₁ x using 1; congr 1; ext; simp)
    (fun y => by convert c₁ y using 1; congr 1; ext; simp) (by omega) (by omega) tail
  let R := T.filter (fun l => (∀ x, f x≠a l x) ∧ Disjoint B (graph (a l)))
  have sub : R ⊆ residual T (BoardLines a) (A∪B) := by
    intro l hl
    obtain ⟨h,miss,avoid⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨h,disjoint_left.mpr (fun z hz onLine => ?_)⟩
    rcases mem_union.mp hz with hz|hz
    · exact miss z.1 ((fx z hz).trans ((mem_graph _ _).mp onLine).symm)
    · exact disjoint_left.mp avoid hz onLine
  have rn := (card_le_card sub).trans light
  obtain ⟨S,sn,mat,supp,covered,capped⟩ := reserve a R B w b K mb uniq hw hb (by omega) (pot _ rn)
  let bad₂ := fun x y => bad x y ∨ f x=y
  have fresh₂ (z) (hz : z∈B∪S) : ¬bad₂ z.1 z.2 := by
    rcases mem_union.mp hz with hz|hz
    · exact not_or.mpr ⟨clean z (mem_union_right _ hz),fun e => (not_or.mp (fresh z.1)).2 (e.symm ▸ hz)⟩
    · obtain ⟨t,ht,onLine⟩ := mem_biUnion.mp (supp hz)
      obtain ⟨htT,miss,_⟩ := mem_filter.mp ht
      have e := (mem_graph _ _).mp onLine
      exact not_or.mpr ⟨e ▸ holes t htT z.1,fun y => miss z.1 (y.trans e.symm)⟩
  have bound := (card_union_le B S).trans (Nat.add_le_add_left (sn.trans rn) B.card)
  have secondLow (l) : ((B∪S).filter (fun z => a l z.1=z.2)).card≤D+K := by
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add (sublow B (subset_union_right _ _) l) (capped l))
  have r₂ (x) : (univ.filter (bad₂ x)).card≤g+1 := by
    have single : (univ.filter (fun y => f x=y)).card≤1 :=
      card_le_one.mpr (fun u hu v hv => (mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
    convert add_mem _ _ _ (row x) single using 1
  have c₂ (y) : (univ.filter (fun x => bad₂ x y)).card≤g+1 := by
    have single : (univ.filter (fun x => f x=y)).card≤1 :=
      card_le_one.mpr (fun u hu v hv => f.injective ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))
    convert add_mem _ _ _ (col y) single using 1
  obtain ⟨j,jfresh,jx,jcap⟩ := fill a (B∪S) bad₂ (g+1) (D+K) c k mat fresh₂ secondLow
    (fun x => by convert r₂ x using 1; congr 1; ext; simp) (fun y => by convert c₂ y using 1; congr 1; ext; simp)
    (by omega) (by omega) tail
  refine ⟨f,j,fun x => ⟨(not_or.mp (fresh x)).1,(not_or.mp (jfresh x)).1,(not_or.mp (jfresh x)).2⟩,
    fx,fun z hz => jx z (mem_union_left _ hz),fun l => ⟨fcap l,jcap l⟩,?_⟩
  intro l hl
  by_cases first : ∃ x, f x=a l x
  · obtain ⟨x,h⟩ := first
    exact ⟨x,Or.inl h⟩
  · by_cases no : Disjoint B (graph (a l))
    · obtain ⟨z,hz,onLine⟩ := covered l (mem_filter.mpr ⟨hl,not_exists.mp first,no⟩)
      exact ⟨z.1,Or.inr ((jx z (mem_union_right _ hz)).trans ((mem_graph _ _).mp onLine).symm)⟩
    · obtain ⟨z,hz,onLine⟩ := not_disjoint_iff.mp no
      exact ⟨z.1,Or.inr ((jx z (mem_union_left _ hz)).trans ((mem_graph _ _).mp onLine).symm)⟩

#print axioms from_colors
end Erdos1159.Colored
