import NibbleAdaptive

namespace Erdos1159.HistoryWindows
open Finset Function NibbleAdaptive NibbleGain NibbleCompletion
open scoped BigOperators
variable {P I L : Type*} [Fintype P] [DecidableEq P]
attribute [local instance] Classical.propDecidable

/-- Only d usable rows are required on each designated task. They can be
    different from task to task; forbidden historical points may lie on the
    remaining rows. -/
theorem window_mean (T : Finset L) (a : L → Equiv.Perm P) (bad : P → P → Prop)
    (d : ℕ) (usable : ∀ l ∈ T, d ≤ (univ.filter (fun x => ¬bad x (a l x))).card)
    (g b : ℕ) (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room : b+2*(g+1)+2 ≤ Fintype.card P) :
    ((Fintype.card P)^2+b)^d * (∑ f ∈ legal bad,(missed T a f).card) ≤
      (T.card*((Fintype.card P)^2)^d)*(legal bad).card := by
  classical
  let A := legal bad
  let U (l : L) := A.filter (fun f => ∀ x, f x≠a l x)
  have one (l : L) (hl : l∈T) :
      ((Fintype.card P)^2+b)^d*(U l).card ≤ ((Fintype.card P)^2)^d*A.card := by
    obtain ⟨S,sub,size⟩ := le_card_iff_exists_subset_card.mp (usable l hl)
    have sw := miss_line bad (a l) S (fun x hx => (mem_filter.mp (sub hx)).2) g b row col room
    rw [size] at sw
    apply (Nat.mul_le_mul_left _ (card_le_card (s:=U l) (t:=legal (masked bad (a l) S)) ?_)).trans sw
    intro f hf
    obtain ⟨ok,skip⟩ := mem_filter.mp hf
    exact mem_legal.mpr (fun x hc => hc.elim (mem_legal.mp ok x) (fun v => skip x v.2))
  have double : (∑ f ∈ A,(missed T a f).card) = ∑ l ∈ T,(U l).card := by
    simp only [missed,U,Finset.card_filter]
    exact sum_comm
  change _*(∑ f ∈ A,(missed T a f).card) ≤ _
  rw [double,mul_sum]
  exact (sum_le_sum one).trans_eq (by simp [A,Nat.mul_assoc])

theorem window_gain (T : Finset L) (a : L → Equiv.Perm P) (bad : P → P → Prop)
    (d : ℕ) (usable : ∀ l ∈ T, d ≤ (univ.filter (fun x => ¬bad x (a l x))).card) (M : Finset I) (m : I → P → P)
    (g b c k r : ℕ) (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room₁ : b+2*(g+1)+2 ≤ Fintype.card P)
    (room₂ : c+k+2*g ≤ Fintype.card P+1)
    (budget : let n := Fintype.card P
      (T.card*(n^2)^d)*c^k < (r+1)*(n^2+b)^d*(c^k-M.card*n.choose k)) :
    ∃ f : Equiv.Perm P, (∀ x, ¬bad x (f x)) ∧ (∀ i ∈ M,(hits f (m i)).card<k) ∧
      (missed T a f).card ≤ r := by
  classical
  have hnon : (legal bad).Nonempty := by
    let good := fun x : P => univ.filter fun y => ¬bad x y
    have rows (x : P) : Fintype.card P ≤ (good x).card+g := by
      have eq := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset P)) (bad x)
      rw [card_univ] at eq
      dsimp [good]
      have hr := row x
      omega
    have cols (y : P) : (univ.filter (fun x => y ∉ good x)).card ≤ g := by
      simpa [good] using col y
    obtain ⟨f,hf⟩ := PatchCover.dense_completion good g (by omega) rows cols
    exact ⟨f,mem_legal.mpr (fun x => (mem_filter.mp (hf x)).2)⟩
  obtain ⟨f,hf,no,cost⟩ := extract (legal bad) (fun f => ∃ i ∈ M,k ≤ (hits f (m i)).card)
    (fun f => (missed T a f).card) _ _ _ _ r hnon
    (by convert peaks_total M m bad g c k row col room₂ using 1 <;> congr)
    (window_mean T a bad d usable g b row col room₁) budget
  exact ⟨f,mem_legal.mp hf,fun i hi => Nat.lt_of_not_ge (fun v => no ⟨i,hi,v⟩),cost⟩

theorem window_pair (T : Finset L) (a : L → Equiv.Perm P) (bad : P → P → Prop)
    (d : ℕ) (usable : ∀ l ∈ T, d ≤ (univ.filter (fun x => ¬bad x (a l x))).card) (M : Finset I) (m : I → P → P)
    (g b c k r s : ℕ) (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room₁ : b+2*(g+2)+2 ≤ Fintype.card P)
    (room₂ : c+k+2*(g+1) ≤ Fintype.card P+1)
    (first : let n := Fintype.card P
      (T.card*(n^2)^d)*c^k < (r+1)*(n^2+b)^d*(c^k-M.card*n.choose k))
    (second : let n := Fintype.card P
      (r*(n^2)^d)*c^k < (s+1)*(n^2+b)^d*(c^k-M.card*n.choose k)) :
    ∃ f j : Equiv.Perm P, (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
      (∀ i ∈ M,(hits f (m i)).card < k ∧ (hits j (m i)).card < k) ∧
      (missed T a f).card ≤ r ∧
      (T.filter (fun l => ∀ x, f x≠a l x ∧ j x≠a l x)).card ≤ s := by
  classical
  obtain ⟨f,fresh,low,rem⟩ := window_gain T a bad d usable M m g b c k r row col
    (by omega) (by omega) first
  let U := missed T a f
  let next := masked bad f univ
  have ok (l) (hl : l∈U) : d ≤ (univ.filter (fun x => ¬next x (a l x))).card := by
    apply (usable l (mem_filter.mp hl).1).trans
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun v => v.elim (mem_filter.mp hx).2
      (fun z => (mem_filter.mp hl).2 x z.2.symm)⟩
  have rows (x : P) : (univ.filter (next x)).card ≤ g+1 := by
    have inc : univ.filter (next x) ⊆ univ.filter (bad x) ∪ {f x} := by
      intro y hy
      exact (mem_filter.mp hy).2.elim
        (fun h => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
        (fun v => mem_union_right _ (mem_singleton.mpr v.2))
    simpa using ((card_le_card inc).trans (card_union_le _ _)).trans (Nat.add_le_add_right (row x) _)
  have cols (y : P) : (univ.filter (fun x => next x y)).card ≤ g+1 := by
    have inc : univ.filter (fun x => next x y) ⊆ univ.filter (fun x => bad x y) ∪ {f.symm y} := by
      intro x hx
      exact (mem_filter.mp hx).2.elim
        (fun h => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
        (fun v => mem_union_right _ (mem_singleton.mpr (f.injective (v.2.symm.trans (f.apply_symm_apply y).symm))))
    simpa using ((card_le_card inc).trans (card_union_le _ _)).trans (Nat.add_le_add_right (col y) _)
  have budget : let n := Fintype.card P
      (U.card*(n^2)^d)*c^k < (s+1)*(n^2+b)^d*(c^k-M.card*n.choose k) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rem)) second
  obtain ⟨j,clean,lowJ,left⟩ := window_gain U a next d ok M m (g+1) b c k s rows cols
    (by omega) room₂ budget
  refine ⟨f,j,fun x => ⟨fresh x,fun v => clean x (Or.inl v),
      fun e => clean x (Or.inr ⟨mem_univ _,e.symm⟩)⟩,fun i hi => ⟨low i hi,lowJ i hi⟩,rem,?_⟩
  apply le_trans _ left
  apply card_le_card
  intro l hl
  obtain ⟨lt,fj⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨lt,fun x => (fj x).1⟩,fun x => (fj x).2⟩

#print axioms window_pair
end Erdos1159.HistoryWindows
