import SparseGainCover

namespace Erdos1159.PencilKernel
open Finset GridRepair NibbleAdaptive NibbleCompletion
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

def free (S : Finset (Cell q)) := (S.image Prod.fst)ᶜ

theorem free_room (S : Finset (Cell q)) : q ≤ (free S).card + S.card := by
  have h : (free S).card + (S.image Prod.fst).card = q := by simp [free]
  have h' : (S.image Prod.fst).card ≤ S.card := card_image_le
  omega

theorem extend_part (S : Finset (Cell q))
    (axis : ∀ i, (S.filter (fun z => z.1=i)).card≤1 ∧ (S.filter (fun z => z.2=i)).card≤1) :
    ∃ p : Equiv.Perm (Fin q), (∀ z ∈ S, p z.1=z.2) ∧
      (∀ x ∉ free S, (x,p x)∈S) := by
  classical
  have imp (u) (hu : u∈S) (v) (hv : v∈S) (ne : u≠v) : ¬sharesAxis u v := by
    rintro (r|c)
    · exact ne (card_le_one_iff.mp (axis v.1).1 (mem_filter.mpr ⟨hu,r⟩) (mem_filter.mpr ⟨hv,rfl⟩))
    · exact ne (card_le_one_iff.mp (axis v.2).2 (mem_filter.mpr ⟨hu,c⟩) (mem_filter.mpr ⟨hv,rfl⟩))
  obtain ⟨p,fixed⟩ := Handoff.extend_cells S imp
  refine ⟨p,fixed,?_⟩
  intro x hx
  have mem : x ∈ S.image Prod.fst := by simpa [free] using hx
  obtain ⟨⟨i,j⟩,h,e⟩ := mem_image.mp mem
  subst x
  simpa only [fixed (i,j) h] using h

theorem hit_bound (S : Finset (Cell q)) (p f l : Equiv.Perm (Fin q)) (D k : ℕ)
    (cell : ∀ x ∉ free S, (x,p x)∈S) (fixed : ∀ x ∉ free S, f x=p x)
    (head : (S.filter (fun z => l z.1=z.2)).card≤D)
    (tail : ((free S).filter (fun x => f x=l x)).card<k) :
    (hits f l).card < D+k := by
  classical
  let U := (hits f l).filter (fun x => x∉free S)
  have lim : U.card ≤ D := by
    apply le_trans _ head
    apply card_le_card_of_inj_on (fun x : Fin q => (x,p x))
    · intro x hx
      obtain ⟨hit,hx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨cell x hx,((mem_filter.mp hit).2).symm.trans (fixed x hx)⟩
    · exact fun _ _ _ _ h => congrArg Prod.fst h
  have sub : hits f l ⊆ U ∪ (free S).filter (fun x => f x=l x) := by
    intro x hx
    by_cases h : x∈free S
    · exact mem_union_right _ (mem_filter.mpr ⟨h,(mem_filter.mp hx).2⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
  exact lt_of_le_of_lt ((card_le_card sub).trans (card_union_le _ _))
    (Nat.add_lt_add_of_le_of_lt lim tail)

/-- Two historically fresh, disjoint full permutations, exact task coverage
    and global peak control. No affine or field coordinates beyond the two
    axes and the intersection axiom are used. -/
theorem clustered_full_cover (a : L → Equiv.Perm (Fin q)) (T : Finset L)
    (W : Finset (Cell q)) (bad : Fin q → Fin q → Prop) (s g w b K D c k : ℕ)
    (small : W.card ≤ s) (covers : ∀ l∈T, ∃ z∈W, z∈graph (a l))
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (coherent : ∀ i,
      ((centers T (BoardLines a) s).filter (fun z => z.1=i)).card≤1 ∧
      ((centers T (BoardLines a) s).filter (fun z => z.2=i)).card≤1)
    (shallow : ∀ l, ((centers T (BoardLines a) s).filter (fun z => a l z.1=z.2)).card≤D)
    (trueHoles : ∀ l∈T, ∀ x, ¬bad x (a l x))
    (row : ∀ x, (univ.filter (bad x)).card≤g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (hw : 1≤w) (hb : 0<b) (hK : 0<K)
    (room : b+2*((s-(centers T (BoardLines a) s).card)*s)≤q)
    (potential : ∀ i ≤ (s-(centers T (BoardLines a) s).card)*s,
      (b+(w-1))^i*Fintype.card L < b^i*w^K)
    (hall : 2*(g+1)+max s ((s-(centers T (BoardLines a) s).card)*s)≤q)
    (capacity : c+k+2*(g+1)+max s ((s-(centers T (BoardLines a) s).card)*s)≤q+1)
    (peak : Fintype.card L*q.choose k<c^k) :
    ∃ f j : Equiv.Perm (Fin q), (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
      (∀ l, (hits f (a l)).card<D+k ∧ (hits j (a l)).card<K+k) ∧
      (∀ t∈T, ∃ x, f x=a t x ∨ j x=a t x) ∧
      (∀ z∈centers T (BoardLines a) s, f z.1=z.2) := by
  classical
  let F := centers T (BoardLines a) s
  obtain ⟨S,head,rSize,apart,supp,cover,axis,cap⟩ :=
    partial_cover a T W s w b K small covers unique hw hb hK room potential
  obtain ⟨p,pfix,pcell⟩ := extend_part F coherent
  obtain ⟨h,hfix,hcell⟩ := extend_part S axis
  have clean (l) (hl : l∈T) (z : Cell q) (zl : z∈graph (a l)) : ¬bad z.1 z.2 :=
    (mem_graph _ _).mp zl ▸ trueHoles l hl z.1
  have freshF (z) (hz : z∈F) : ¬bad z.1 z.2 := by
    obtain ⟨l,hl,hit⟩ := center_supported T (BoardLines a) s hz
    exact clean l hl z hit
  have freshS (z) (hz : z∈S) : ¬bad z.1 z.2 := by
    obtain ⟨l,hl,zl⟩ := mem_biUnion.mp (supp hz)
    exact clean l (mem_filter.mp hl).1 z zl
  let n := max s ((s-F.card)*s)
  have hF : F.card≤n := ((card_le_card head).trans small).trans (le_max_left _ _)
  have hS : S.card≤n := rSize.trans (le_max_right _ _)
  have fq := free_room F
  have sq := free_room S
  have hall' : 2*(g+1)+n≤q := hall
  have capacity' : c+k+2*(g+1)+n≤q+1 := capacity
  have moment (U : Finset (Cell q)) :
      (univ : Finset L).card*(free U).card.choose k<c^k := by
    have bounded : (free U).card≤q := by simpa using (card_le_univ (free U))
    simpa using lt_of_le_of_lt (Nat.mul_le_mul_left (Fintype.card L) (Nat.choose_le_choose k bounded)) peak
  obtain ⟨f,j,fFix,jFix,hist,peaks⟩ := shallow_two_completions (free F) (free S) p h bad g c c k
    row col (fun x hx => freshF _ (pcell x hx)) (fun x hx => freshS _ (hcell x hx))
    (fun x hx hy eq => disjoint_left.mp apart (pcell x hx) (eq.symm ▸ hcell x hy))
    (by omega) (by omega) (univ : Finset L) (fun l x => a l x) (by omega) (by omega) (moment F) (moment S)
  have ff (z) (hz : z∈F) : f z.1=z.2 := by
    have frozen : z.1∉free F := by simpa [free] using mem_image_of_mem Prod.fst hz
    exact (fFix _ frozen).trans (pfix _ hz)
  have jj (z) (hz : z∈S) : j z.1=z.2 := by
    have frozen : z.1∉free S := by simpa [free] using mem_image_of_mem Prod.fst hz
    exact (jFix _ frozen).trans (hfix _ hz)
  refine ⟨f,j,hist,?_,?_,ff⟩
  · intro l
    exact ⟨hit_bound F p f (a l) D k pcell fFix (shallow l) (peaks l (mem_univ l)).1,
      hit_bound S h j (a l) K k hcell jFix (cap l) (peaks l (mem_univ l)).2⟩
  · intro l hl
    obtain ⟨z,hz,zl⟩ := cover l hl
    rcases mem_union.mp hz with left | right
    · exact ⟨z.1,Or.inl ((ff z left).trans ((mem_graph _ _).mp zl).symm)⟩
    · exact ⟨z.1,Or.inr ((jj z right).trans ((mem_graph _ _).mp zl).symm)⟩

#print axioms clustered_full_cover
end Erdos1159.PencilKernel
