import HandoffAnchors

namespace Erdos1159.Handoff
open Finset Function GridRepair NibbleAdaptive NibbleCompletion NibbleGain HistoryWindows
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [DecidableEq L]

/-- One shallow permutation has simultaneous residual budgets on two classes.
    Compulsory tasks and optional tasks may overlap. -/
theorem weighted_first (T O M : Finset L) (a : L → Equiv.Perm (Fin q))
    (bad : Fin q → Fin q → Prop) (d g b c k r s : ℕ)
    (usable : ∀ l∈T∪O, d≤(univ.filter (fun x => ¬bad x (a l x))).card)
    (row : ∀ x, (univ.filter (bad x)).card≤g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (room : b+2*(g+1)+2≤q) (cap : c+k+2*g≤q+1)
    (budget : (((s+1)*T.card+(r+1)*O.card)*(q^2)^d)*c^k <
      ((r+1)*(s+1))*(q^2+b)^d*(c^k-M.card*q.choose k)) :
    ∃ f : Equiv.Perm (Fin q), (∀ x, ¬bad x (f x)) ∧
      (∀ l∈M, (hits f (a l)).card < k) ∧
      (missed T a f).card≤r ∧ (missed O a f).card≤s := by
  classical
  let A := legal bad
  let X := (q^2+b)^d
  let Y := (q^2)^d
  let C := fun (f : Equiv.Perm (Fin q)) =>
    (s+1)*(missed T a f).card+(r+1)*(missed O a f).card
  have avg (U : Finset L) (sub : U⊆T∪O) :
      X*(∑ f∈A, (missed U a f).card) ≤ (U.card*Y)*A.card := by
    simpa [X,Y,A] using window_mean U a bad d (fun l hl => usable l (sub hl)) g b row col
      (by simpa using room)
  have avgC : X*(∑ f∈A, C f)≤(((s+1)*T.card+(r+1)*O.card)*Y)*A.card := by
    dsimp only [C]
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    nlinarith only [Nat.mul_le_mul_left (s+1) (avg T (subset_union_left _ _)),
      Nat.mul_le_mul_left (r+1) (avg O (subset_union_right _ _))]
  have hn : A.Nonempty := by
    let good := fun x : Fin q => univ.filter fun y => ¬bad x y
    have rows (x : Fin q) : Fintype.card (Fin q) ≤ (good x).card+g := by
      have eq := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset (Fin q))) (bad x)
      rw [card_univ] at eq
      dsimp [good]
      have h := row x
      omega
    have cols (y : Fin q) : (univ.filter (fun x => y ∉ good x)).card ≤ g := by simpa [good] using col y
    obtain ⟨p,hp⟩ := PatchCover.dense_completion good g (by simp; omega) rows cols
    exact ⟨p,mem_legal.mpr (fun x => (mem_filter.mp (hp x)).2)⟩
  have pos : 0 < (r+1)*(s+1) := Nat.mul_pos (by omega) (by omega)
  have cancel : (r+1)*(s+1)-1+1=(r+1)*(s+1) := by omega
  obtain ⟨f,hf,no,cost⟩ := extract A (fun f => ∃ i∈M, k≤(hits f (a i)).card) C
    (c^k) (M.card*q.choose k) X (((s+1)*T.card+(r+1)*O.card)*Y) ((r+1)*(s+1)-1) hn
    (by
      have v := peaks_total M (fun l x => a l x) bad g c k row col (by simpa using cap)
      simp only [Fintype.card_fin] at v
      convert v using 1; congr)
    avgC (by simpa only [cancel,X,Y] using budget)
  have small : (s+1)*(missed T a f).card+(r+1)*(missed O a f).card < (r+1)*(s+1) := by
    change _ ≤ _ at cost
    exact lt_of_le_of_lt cost (by omega)
  refine ⟨f,mem_legal.mp hf,fun i hi => Nat.lt_of_not_ge (fun h => no ⟨i,hi,h⟩),?_,?_⟩
  · by_contra! h
    have h' : r+1 ≤ (missed T a f).card := h
    have le := Nat.mul_le_mul_left (s+1) h'
    rw [Nat.mul_comm (s+1) (r+1)] at le
    exact (not_le_of_gt small) (le.trans (Nat.le_add_right _ _))
  · by_contra! h
    have h' : s+1 ≤ (missed O a f).card := h
    exact (not_le_of_gt small) ((Nat.mul_le_mul_left (r+1) h').trans (Nat.le_add_left _ _))

/-- The second full matching is chosen after the actual compulsory misses.
    They are all inherited as exact obligations. The optional class retains
    its first-round gain. Both full permutations avoid history and each other. -/
theorem adaptive_handoff (T O M : Finset L) (a : L → Equiv.Perm (Fin q))
    (bad : Fin q → Fin q → Prop) (d g b c k r s w b₂ K c₂ k₂ : ℕ)
    (hw : 1≤w) (hb : 0<b₂)
    (linear : ∀ t∈T, ∀ l∈M, t≠l → ∀ x y, a t x=a l x → a t y=a l y → x=y)
    (usable : ∀ l∈T∪O, d≤(univ.filter (fun x => ¬bad x (a l x))).card)
    (reserve : ∀ t∈T, b₂+2*r ≤ ((graph (a t)).filter (fun z => ¬bad z.1 z.2)).card)
    (row : ∀ x, (univ.filter (bad x)).card≤g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (room : b+2*(g+1)+2≤q) (cap : c+k+2*g≤q+1)
    (budget : (((s+1)*T.card+(r+1)*O.card)*(q^2)^d)*c^k <
      ((r+1)*(s+1))*(q^2+b)^d*(c^k-M.card*q.choose k))
    (potential : ∀ i≤r, (b₂+(w-1))^i * M.card < b₂^i * w^K)
    (hall : 2*(g+1)+r≤q) (capacity : c₂+k₂+2*(g+1)+r≤q+1)
    (peak : M.card*q.choose k₂ < c₂^k₂) :
    ∃ f j : Equiv.Perm (Fin q), (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
      (∀ l∈M, (hits f (a l)).card < k ∧ (hits j (a l)).card < K+k₂) ∧
      (∀ t∈T, ∃ x, f x=a t x ∨ j x=a t x) ∧
      (missed T a f).card≤r ∧
      (O.filter (fun l => ∀ x, f x≠a l x ∧ j x≠a l x)).card≤s := by
  classical
  obtain ⟨f,fresh,low,rem,optional⟩ := weighted_first T O M a bad d g b c k r s usable row col room cap budget
  let R := missed T a f
  let next := fun x y => bad x y ∨ y=f x
  have available (t) (ht : t∈R) : b₂+2*R.card≤((graph (a t)).filter (fun z => ¬next z.1 z.2)).card := by
    obtain ⟨old,skip⟩ := mem_filter.mp ht
    have diff : b₂+2*R.card≤b₂+2*r := Nat.add_le_add_left (Nat.mul_le_mul_left 2 rem) _
    apply (diff.trans (reserve t old)).trans
    apply card_le_card
    intro z hz
    obtain ⟨zline,hz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨zline,fun v => v.elim hz (fun e => skip z.1 (e.symm.trans ((mem_graph _ _).mp zline).symm))⟩
  have rows (x : Fin q) : (univ.filter (next x)).card≤g+1 := by
    have sub : univ.filter (next x) ⊆ univ.filter (bad x) ∪ {f x} := by
      intro y hy
      exact (mem_filter.mp hy).2.elim (fun v => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,v⟩))
        (fun v => mem_union_right _ (mem_singleton.mpr v))
    simpa using ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right (row x) _)
  have cols (y : Fin q) : (univ.filter (fun x => next x y)).card≤g+1 := by
    have sub : univ.filter (fun x => next x y) ⊆ univ.filter (fun x => bad x y) ∪ {f.symm y} := by
      intro x hx
      exact (mem_filter.mp hx).2.elim (fun v => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,v⟩))
        (fun v => mem_union_right _ (mem_singleton.mpr (f.injective (v.symm.trans (f.apply_symm_apply y).symm))))
    simpa using ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right (col y) _)
  have rem' : R.card≤r := rem
  obtain ⟨j,clean,hitsR,capJ⟩ := batch_full R M a next (g+1) w b₂ K c₂ k₂ hw hb
    (fun t ht => linear t (mem_filter.mp ht).1) (fun t ht => by convert available t ht using 1; congr)
    (potential _ rem') (fun x => by convert rows x using 1; congr)
    (fun y => by convert cols y using 1; congr) (by omega) (by omega) peak
  refine ⟨f,j,fun x => ⟨fresh x,fun v => clean x (Or.inl v),fun e => clean x (Or.inr e.symm)⟩,
    fun l hl => ⟨low l hl,capJ l hl⟩,?_,rem,?_⟩
  · intro t ht
    by_cases h : ∃ x, f x=a t x
    · obtain ⟨x,h⟩ := h
      exact ⟨x,Or.inl h⟩
    · obtain ⟨x,h⟩ := hitsR t (mem_filter.mpr ⟨ht,fun x e => h ⟨x,e⟩⟩)
      exact ⟨x,Or.inr h⟩
  · apply le_trans _ optional
    apply card_le_card
    intro l hl
    obtain ⟨inO,z⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨inO,fun x => (z x).1⟩

#print axioms weighted_first
#print axioms adaptive_handoff
end Erdos1159.Handoff
