import GridRepair
import HistoryWindows

namespace Erdos1159.Handoff
open Finset Function GridRepair NibbleAdaptive NibbleCompletion
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Every finite partial matching on a square board extends to a permutation. -/
theorem extend_cells {P : Type*} [DecidableEq P] (S : Finset (P × P))
    (ind : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬(u.1=v.1 ∨ u.2=v.2)) :
    ∃ p : Equiv.Perm P, ∀ u ∈ S, p u.1 = u.2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert u S hu ih =>
    obtain ⟨p,hp⟩ := ih (fun v hv w hw h => ind v (mem_insert_of_mem hv) w (mem_insert_of_mem hw) h)
    refine ⟨p.trans (Equiv.swap (p u.1) u.2),?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl | old
    · exact Equiv.swap_apply_left _ _
    · have neq : v≠u := fun h => hu (h ▸ old)
      have free := ind v (mem_insert_of_mem old) u (mem_insert_self _ _) neq
      change Equiv.swap (p u.1) u.2 (p v.1) = v.2
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => free (Or.inl (p.injective h)))
        (fun h => free (Or.inr ((hp _ old).symm.trans h))),hp _ old]

variable {q : ℕ} {L : Type*} [DecidableEq L]

/-- One fresh full permutation takes over every compulsory task. The other
    lines (including lines not requiring handoff) all have a certified cap.
    Forbidden squares can lie on the compulsory tasks. -/
theorem batch_full (T M : Finset L) (a : L → Equiv.Perm (Fin q))
    (bad : Fin q → Fin q → Prop) (g w b K c k : ℕ) (hw : 1≤w) (hb : 0<b)
    (linear : ∀ t ∈ T, ∀ l ∈ M, t≠l → ∀ x y, a t x=a l x → a t y=a l y → x=y)
    (room : ∀ t∈T, b+2*T.card ≤ ((graph (a t)).filter (fun z => ¬bad z.1 z.2)).card)
    (potential : (b+(w-1))^T.card * M.card < b^T.card * w^K)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (hall : 2*g+T.card ≤ q)
    (capacity : c+k+2*g+T.card ≤ q+1)
    (peak : M.card*q.choose k < c^k) :
    ∃ p : Equiv.Perm (Fin q), (∀ x, ¬bad x (p x)) ∧
      (∀ t∈T, ∃ x, p x=a t x) ∧
      (∀ l∈M, (hits p (a l)).card < K+k) := by
  classical
  let pts (t : L) := (graph (a t)).filter (fun z => ¬bad z.1 z.2)
  have axes (t : L) (_ : t∈T) (z : Cell q) :
      ((pts t).filter (sharesAxis z)).card≤2 :=
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (two_clashes (a t) z)
  have one (t : L) (ht : t∈T) (l : L) (hl : l∈M) (ne : l≠t) :
      ((pts t).filter (· ∈ pts l)).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨ut,ul⟩ := mem_filter.mp hu
    obtain ⟨vt,vl⟩ := mem_filter.mp hv
    have ut' := (mem_graph _ _).mp (mem_filter.mp ut).1
    have ul' := (mem_graph _ _).mp (mem_filter.mp ul).1
    have vt' := (mem_graph _ _).mp (mem_filter.mp vt).1
    have vl' := (mem_graph _ _).mp (mem_filter.mp vl).1
    have e := linear t ht l hl (Ne.symm ne) _ _ (ut'.trans ul'.symm) (vt'.trans vl'.symm)
    exact Prod.ext e (ut'.symm.trans ((congrArg (a t) e).trans vt'))
  obtain ⟨S,size,supp,witness,ind,capped⟩ := SparseRepair.capped T M pts sharesAxis w b K hw hb
    (fun _ _ h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)) room axes one potential
  obtain ⟨p,fixed⟩ := extend_cells S ind
  let B := (S.image Prod.fst)ᶜ
  have sumSize : B.card+(S.image Prod.fst).card=q := by simp [B]
  have frozenSize : (S.image Prod.fst).card≤T.card := card_image_le.trans size
  have cell (x : Fin q) (hx : x∉B) : (x,p x)∈S := by
    have hx' : x ∈ S.image Prod.fst := by simpa [B] using hx
    obtain ⟨⟨i,j⟩,h,ix⟩ := mem_image.mp hx'
    subst x
    simpa only [fixed (i,j) h] using h
  have clean (z : Cell q) (hz : z∈S) : ¬bad z.1 z.2 := by
    obtain ⟨_,_,h⟩ := mem_biUnion.mp (supp hz)
    exact (mem_filter.mp h).2
  have boundB : B.card≤q := by omega
  obtain ⟨f,freeze,fresh,tail⟩ := shallow_completion B p bad g c k row col
    (fun x hx => clean _ (cell x hx)) (by omega) M (fun l x => a l x) (by omega)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.choose_le_choose k boundB)) peak)
  refine ⟨f,fresh,?_,?_⟩
  · intro t ht
    obtain ⟨z,hz,pt⟩ := witness t ht
    have hB : z.1 ∉ B := by simpa [B] using mem_image_of_mem Prod.fst hz
    exact ⟨z.1,(freeze _ hB).trans ((fixed z hz).trans ((mem_graph _ _).mp (mem_filter.mp pt).1).symm)⟩
  · intro l hl
    let U := (hits f (a l)).filter (fun x => x∉B)
    have u : U.card ≤ K := by
      apply le_trans _ (capped l hl)
      apply card_le_card_of_inj_on (fun x : Fin q => (x,p x))
      · intro x hx
        obtain ⟨hit,hB⟩ := mem_filter.mp hx
        have eq : p x=a l x := (freeze x hB).symm.trans (mem_filter.mp hit).2
        exact mem_filter.mpr ⟨cell x hB,mem_filter.mpr ⟨(mem_graph _ _).mpr eq.symm,clean _ (cell x hB)⟩⟩
      · exact fun _ _ _ _ h => congrArg Prod.fst h
    have inc : hits f (a l) ⊆ U ∪ B.filter (fun x => f x=a l x) := by
      intro x hx
      by_cases h : x∈B
      · exact mem_union_right _ (mem_filter.mpr ⟨h,(mem_filter.mp hx).2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    exact lt_of_le_of_lt ((card_le_card inc).trans (card_union_le _ _))
      (Nat.add_lt_add_of_le_of_lt u (tail l hl))

#print axioms batch_full
end Erdos1159.Handoff
