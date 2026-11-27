import SparseGainFull

namespace Erdos1159.Colored
open Finset GridRepair NibbleAdaptive NibbleCompletion PencilKernel
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

abbrev Matching (B : Finset (Cell q)) := ∀ i : Fin q,
  (B.filter (fun z => z.1=i)).card≤1 ∧ (B.filter (fun z => z.2=i)).card≤1

theorem reserve (a : L → Equiv.Perm (Fin q)) (R : Finset L) (B : Finset (Cell q))
    (w b K : ℕ) (old : Matching B)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (hw : 1≤w) (hb : 0<b) (room : b+2*(R.card+B.card)≤q)
    (potential : (b+(w-1))^R.card*Fintype.card L < b^R.card*w^K) :
    ∃ S : Finset (Cell q), S.card≤R.card ∧ Matching (B∪S) ∧
      S⊆R.biUnion (BoardLines a) ∧ (∀ l∈R, ∃ z∈S, z∈graph (a l)) ∧
      (∀ l, (S.filter (fun z => a l z.1=z.2)).card≤K) := by
  classical
  let banned (t : L) := B.biUnion (fun u => (graph (a t)).filter (sharesAxis u))
  let pts (t : L) := graph (a t) \ banned t
  have orig (t) : pts t ⊆ graph (a t) := sdiff_subset _ _
  have legal (t) (z : Cell q) (hz : z∈pts t) (u) (hu : u∈B) : ¬sharesAxis u z := by
    intro h
    exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨orig t hz,h⟩⟩)
  have count (t) : (banned t).card≤B.card*2 :=
    card_biUnion_le_card_mul B _ 2 (fun u _ => two_clashes _ u)
  have avail (t) (_ : t∈R) : b+2*R.card≤(pts t).card := by
    have split := card_sdiff_add_card_inter (graph (a t)) (banned t)
    have cut := (card_le_card (inter_subset_right (graph (a t)) (banned t))).trans (count t)
    rw [graph_card] at split
    change b+2*R.card≤(graph (a t) \ banned t).card
    omega
  have axes (t) (_ : t∈R) (x) : ((pts t).filter (sharesAxis x)).card≤2 :=
    (card_le_card (filter_subset_filter _ (orig t))).trans (two_clashes _ _)
  have linear (t) (_ : t∈R) (l) (_ : l∈(univ:Finset L)) (ne : l≠t) :
      ((pts t).filter (· ∈ pts l)).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨ut,ul⟩ := mem_filter.mp hu
    obtain ⟨vt,vl⟩ := mem_filter.mp hv
    have x := (mem_graph _ _).mp (orig t ut)
    have y := (mem_graph _ _).mp (orig t vt)
    have row := unique t l ne.symm u.1 v.1 (x.trans ((mem_graph _ _).mp (orig l ul)).symm)
      (y.trans ((mem_graph _ _).mp (orig l vl)).symm)
    exact Prod.ext row (x.symm.trans ((congrArg (a t) row).trans y))
  obtain ⟨S,n,supp,hits,ind,cap⟩ := SparseRepair.capped R univ pts sharesAxis w b K hw hb
    (fun _ _ h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm))
    avail axes linear (by simpa using potential)
  have safe (z) (hz : z∈S) (u) (hu : u∈B) : ¬sharesAxis u z := by
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp (supp hz)
    exact legal t z ht u hu
  have pair (u) (hu : u∈B∪S) (v) (hv : v∈B∪S) (cl : sharesAxis u v) : u=v := by
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · rcases cl with r|c
      · exact card_le_one_iff.mp (old v.1).1 (mem_filter.mpr ⟨hu,r⟩) (mem_filter.mpr ⟨hv,rfl⟩)
      · exact card_le_one_iff.mp (old v.2).2 (mem_filter.mpr ⟨hu,c⟩) (mem_filter.mpr ⟨hv,rfl⟩)
    · exact (safe v hv u hu cl).elim
    · exact (safe u hu v hv (cl.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm))).elim
    · by_contra ne
      exact ind u hu v hv ne cl
  refine ⟨S,n,?_,?_,fun l hl => ?_,fun l => ?_⟩
  · intro i
    constructor <;> apply card_le_one.mpr <;> intro u hu v hv
    · exact pair u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 (Or.inl ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))
    · exact pair u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 (Or.inr ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))
  · intro z hz
    obtain ⟨t,ht,p⟩ := mem_biUnion.mp (supp hz)
    exact mem_biUnion.mpr ⟨t,ht,orig t p⟩
  · obtain ⟨z,hz,h⟩ := hits l hl
    exact ⟨z,hz,orig l h⟩
  · apply le_trans _ (cap l (mem_univ _))
    apply card_le_card
    intro z hz
    obtain ⟨oldZ,onLine⟩ := mem_filter.mp hz
    apply mem_filter.mpr
    refine ⟨oldZ,mem_sdiff.mpr ⟨(mem_graph _ _).mpr onLine,?_⟩⟩
    intro bannedZ
    obtain ⟨u,hu,cl⟩ := mem_biUnion.mp bannedZ
    exact safe z oldZ u hu (mem_filter.mp cl).2

end Erdos1159.Colored
