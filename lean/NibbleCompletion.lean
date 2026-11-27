import PatchCover
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring

namespace Erdos1159.NibbleCompletion
open Finset Function
open scoped BigOperators
variable {P I : Type*} [Fintype P] [DecidableEq P]
attribute [local instance] Classical.propDecidable

/-- Feasible completions of the rows outside the free board, possibly with extra
    prescribed values on the free rows. -/
noncomputable def family (B : Finset P) (p : Equiv.Perm P) (bad : P → P → Prop)
    (a : P → P) (S : Finset P) : Finset (Equiv.Perm P) := by
  classical exact univ.filter fun f => (∀ x ∉ B, f x = p x) ∧
    (∀ x, ¬bad x (f x)) ∧ (∀ x ∈ S, f x = a x)

@[simp] private theorem mem_family {B : Finset P} {p : Equiv.Perm P} {bad : P → P → Prop}
    {a : P → P} {S : Finset P} {f : Equiv.Perm P} :
    f ∈ family B p bad a S ↔ (∀ x ∉ B, f x = p x) ∧
    (∀ x, ¬bad x (f x)) ∧ (∀ x ∈ S, f x = a x) := by classical simp [family]

/-- Exact one-prescription switching count. Both an occupied donor row and
    forbidden destinations have been charged, with no independence hypothesis. -/
theorem switch_count (B : Finset P) (p : Equiv.Perm P) (bad : P → P → Prop)
    (g b : ℕ) (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (a : P → P) (S : Finset P) (x : P) (xb : x ∈ B) (xs : x ∉ S)
    (budget : b + S.card + 2*g ≤ B.card) :
    b * (family B p bad a (insert x S)).card ≤ (family B p bad a S).card := by
  classical
  let N := family B p bad a (insert x S)
  let A (f : Equiv.Perm P) := B.filter (fun z => bad x (f z))
  let C (f : Equiv.Perm P) := B.filter (fun z => bad z (f x))
  let donor (f : Equiv.Perm P) := B \ (S ∪ A f ∪ C f)
  have room (f : Equiv.Perm P) : b ≤ (donor f).card := by
    have la : (A f).card ≤ g := (card_le_card_of_inj_on f
      (fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)
      (fun _ _ _ _ eq => f.injective eq)).trans (row x)
    have lc : (C f).card ≤ g := (card_le_card (show C f ⊆ univ.filter (fun z => bad z (f x)) from
      fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)).trans (col (f x))
    have lim := (card_union_le (S ∪ A f) (C f)).trans
      (Nat.add_le_add_right (card_union_le S (A f)) _)
    have num := card_sdiff_add_card_inter B (S ∪ A f ∪ C f)
    have small := card_le_card (inter_subset_right B (S ∪ A f ∪ C f))
    dsimp [donor]
    omega
  let swap (w : (f : Equiv.Perm P) × P) := (Equiv.swap x w.2).trans w.1
  have maps (w) (hw : w ∈ N.sigma donor) : swap w ∈ family B p bad a S := by
    rcases w with ⟨f,z⟩
    obtain ⟨hf,hz⟩ := mem_sigma.mp hw
    obtain ⟨anchor,clean,presc⟩ := mem_family.mp hf
    obtain ⟨zb,exclude⟩ := mem_sdiff.mp hz
    obtain ⟨⟨zs,za⟩,zc⟩ := not_or.mp (fun h => exclude (mem_union.mpr h)) |>.imp_left
      (fun h => not_or.mp (fun h' => h (mem_union.mpr h')))
    apply mem_family.mpr
    refine ⟨?_,?_,?_⟩
    · intro y hy
      change f ((Equiv.swap x z) y) = p y
      have yx : y ≠ x := fun eq => hy (eq.symm ▸ xb)
      have yz : y ≠ z := fun eq => hy (eq.symm ▸ zb)
      rw [Equiv.swap_apply_of_ne_of_ne yx yz]
      exact anchor y hy
    · intro y
      change ¬bad y (f ((Equiv.swap x z) y))
      by_cases yx : y=x
      · subst y
        rw [Equiv.swap_apply_left]
        exact fun h => za (mem_filter.mpr ⟨zb,h⟩)
      by_cases yz : y=z
      · subst y
        rw [Equiv.swap_apply_right]
        exact fun h => zc (mem_filter.mpr ⟨zb,h⟩)
      rw [Equiv.swap_apply_of_ne_of_ne yx yz]
      exact clean y
    · intro y hy
      change f ((Equiv.swap x z) y) = a y
      have yx : y ≠ x := fun eq => xs (eq ▸ hy)
      have yz : y ≠ z := fun eq => zs (eq ▸ hy)
      rw [Equiv.swap_apply_of_ne_of_ne yx yz]
      exact presc y (mem_insert_of_mem hy)
  have inj : Set.InjOn swap (N.sigma donor : Finset _) := by
    rintro ⟨f,z⟩ hf ⟨h,v⟩ hh eq
    have fx := (mem_family.mp (mem_sigma.mp hf).1).2.2 x (mem_insert_self x S)
    have hx := (mem_family.mp (mem_sigma.mp hh).1).2.2 x (mem_insert_self x S)
    have atZ : swap ⟨f,z⟩ z = a x := by simpa [swap] using fx
    have atV : swap ⟨h,v⟩ v = a x := by simpa [swap] using hx
    have same : z=v := (swap ⟨h,v⟩).injective ((eq ▸ atZ).trans atV.symm)
    subst v
    have equal : f = h := by
      ext u
      have point := congrArg (fun e : Equiv.Perm P => e ((Equiv.swap x z) u)) eq
      simpa [swap] using point
    subst h
    rfl
  have lim := card_le_card_of_inj_on swap maps inj
  rw [card_sigma] at lim
  calc
    _ = ∑ _f ∈ N, b := by simp [N,Nat.mul_comm]
    _ ≤ ∑ f ∈ N, (donor f).card := sum_le_sum fun f _ => room f
    _ ≤ _ := lim

/-- Joint probability bound, in integers, for any k specified cells retained by
    a uniformly chosen feasible completion. -/
theorem joint_count (B : Finset P) (p : Equiv.Perm P) (bad : P → P → Prop)
    (g b : ℕ) (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (a : P → P) (S : Finset P) (sub : S ⊆ B)
    (budget : b + S.card + 2*g ≤ B.card + 1) :
    b^S.card * (family B p bad a S).card ≤ (family B p bad a ∅).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have sz := card_insert_of_not_mem hx
    have room : b+S.card+2*g ≤ B.card := by omega
    have prev := ih ((subset_insert x S).trans sub) (by omega)
    have next := switch_count B p bad g b row col a S x (sub (mem_insert_self x S)) hx room
    rw [sz,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ next).trans prev

/-- A shallow permutation completing a fixed partial matching and avoiding
    bounded history. Monitors can be arbitrary functions on the rows. -/
theorem shallow_completion (B : Finset P) (p : Equiv.Perm P) (bad : P → P → Prop)
    (g b k : ℕ) (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (anchor : ∀ x ∉ B, ¬bad x (p x)) (hall : 2*g ≤ B.card)
    (M : Finset I) (a : I → P → P)
    (room : b+k+2*g ≤ B.card+1) (peak : M.card * B.card.choose k < b^k) :
    ∃ f : Equiv.Perm P, (∀ x ∉ B, f x=p x) ∧ (∀ x, ¬bad x (f x)) ∧
      ∀ i ∈ M, (B.filter (fun x => f x=a i x)).card < k := by
  classical
  let Ω := family B p bad id ∅
  have same (a' : P → P) : family B p bad a' ∅ = Ω := by
    ext f
    simp [Ω]
  have deg : PatchCover.LocalDegree p B bad g := by
    constructor
    · intro x
      apply le_trans _ (row x)
      apply card_le_card_of_inj_on (fun y : B => p y)
      · intro y hy
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
      · intro y _ z _ eq
        exact Subtype.ext (p.injective eq)
    · intro y
      apply le_trans _ (col (p y))
      apply card_le_card_of_inj_on (fun x : B => (x : P))
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      · exact fun _ _ _ _ h => Subtype.ext h
  obtain ⟨f₀,h₀⟩ := PatchCover.patch_permutation p B bad g anchor hall deg
  have positive : 0 < Ω.card := card_pos.mpr ⟨f₀,mem_family.mpr ⟨h₀.outside,h₀.clean,by simp⟩⟩
  by_contra! fail
  let tests := B.powersetCard k
  let fam (i : I) (S : Finset P) := family B p bad (a i) S
  have include : Ω ⊆ M.biUnion (fun i => tests.biUnion (fam i)) := by
    intro f hf
    obtain ⟨safe,clean,_⟩ := mem_family.mp hf
    obtain ⟨i,hi,hits⟩ := fail f safe clean
    obtain ⟨S,sub,n⟩ := le_card_iff_exists_subset_card.mp hits
    refine mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨sub.trans (filter_subset _ _),n⟩,?_⟩⟩
    exact mem_family.mpr ⟨safe,clean,fun x hx => (mem_filter.mp (sub hx)).2⟩
  have cnt : Ω.card ≤ ∑ i ∈ M, ∑ S ∈ tests, (fam i S).card :=
    (card_le_card include).trans (card_biUnion_le.trans (sum_le_sum (fun i _ => card_biUnion_le)))
  have joint (i : I) (S : Finset P) (hs : S ∈ tests) : b^k * (fam i S).card ≤ Ω.card := by
    obtain ⟨sub,n⟩ := mem_powersetCard.mp hs
    simpa [fam,n,same] using joint_count B p bad g b row col (a i) S sub (by simpa [n] using room)
  have bound : b^k * Ω.card ≤ M.card * B.card.choose k * Ω.card := by
    apply (Nat.mul_le_mul_left _ cnt).trans
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ M, ∑ _S ∈ tests, Ω.card := by
        apply sum_le_sum
        intro i _
        rw [mul_sum]
        exact sum_le_sum (joint i)
      _ = _ := by simp [tests,card_powersetCard,Nat.mul_assoc]
  exact (not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right peak positive)

#print axioms switch_count
#print axioms joint_count
#print axioms shallow_completion

private theorem extra_degree (bad next : P → P → Prop) (h : Equiv.Perm P)
    (sub : ∀ x y, next x y → bad x y ∨ y=h x) (g : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g) :
    (∀ x, (univ.filter (next x)).card ≤ g+1) ∧
    (∀ y, (univ.filter (fun x => next x y)).card ≤ g+1) := by
  classical
  constructor
  · intro x
    have inc : univ.filter (next x) ⊆ univ.filter (bad x) ∪ {h x} := by
      intro y hy
      exact (sub x y (mem_filter.mp hy).2).elim
        (fun e => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩))
        (fun e => mem_union_right _ (mem_singleton.mpr e))
    simpa only [card_singleton] using ((card_le_card inc).trans (card_union_le _ _)).trans
      (Nat.add_le_add_right (row x) _)
  · intro y
    have inc : univ.filter (fun x => next x y) ⊆ univ.filter (fun x => bad x y) ∪ {h.symm y} := by
      intro x hx
      exact (sub x y (mem_filter.mp hx).2).elim
        (fun e => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩))
        (fun e => mem_union_right _ (mem_singleton.mpr (h.injective (e.symm.trans (h.apply_symm_apply _).symm))))
    simpa only [card_singleton] using ((card_le_card inc).trans (card_union_le _ _)).trans
      (Nat.add_le_add_right (col y) _)

/-- Simultaneous completion of two partial permutations. Their frozen witnesses
    are retained even if the two sets of free rows have arbitrary overlap. -/
theorem shallow_two_completions (B E : Finset P) (p h : Equiv.Perm P) (bad : P → P → Prop)
    (g b c k : ℕ) (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (safeP : ∀ x ∉ B, ¬bad x (p x)) (safeH : ∀ x ∉ E, ¬bad x (h x))
    (apart : ∀ x ∉ B, x ∉ E → p x ≠ h x)
    (hallB : 2*(g+1) ≤ B.card) (hallE : 2*(g+1) ≤ E.card)
    (M : Finset I) (a : I → P → P)
    (roomB : b+k+2*(g+1) ≤ B.card+1) (roomE : c+k+2*(g+1) ≤ E.card+1)
    (peakB : M.card * B.card.choose k < b^k) (peakE : M.card * E.card.choose k < c^k) :
    ∃ f j : Equiv.Perm P, (∀ x ∉ B, f x=p x) ∧ (∀ x ∉ E, j x=h x) ∧
      (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
      ∀ i ∈ M, (B.filter (fun x => f x=a i x)).card < k ∧
        (E.filter (fun x => j x=a i x)).card < k := by
  classical
  let first := fun (x y : P) => bad x y ∨ x ∉ E ∧ y=h x
  obtain ⟨r₁,c₁⟩ := extra_degree bad first h (fun _ _ v => v.imp_right And.right) g row col
  obtain ⟨f,fixF,cleanF,lowF⟩ := shallow_completion B p first (g+1) b k r₁ c₁
    (fun x hx v => v.elim (safeP x hx) (fun t => apart x hx t.1 t.2)) hallB M a roomB peakB
  let second := fun (x y : P) => bad x y ∨ y=f x
  obtain ⟨r₂,c₂⟩ := extra_degree bad second f (fun _ _ v => v) g row col
  obtain ⟨j,fixJ,cleanJ,lowJ⟩ := shallow_completion E h second (g+1) c k r₂ c₂
    (fun x hx v => v.elim (safeH x hx) (fun e => cleanF x (Or.inr ⟨hx,e.symm⟩))) hallE M a roomE peakE
  exact ⟨f,j,fixF,fixJ,fun x => ⟨fun v => cleanF x (Or.inl v),fun v => cleanJ x (Or.inl v),
    fun e => cleanJ x (Or.inr e.symm)⟩,fun i hi => ⟨lowF i hi,lowJ i hi⟩⟩

#print axioms shallow_two_completions
end Erdos1159.NibbleCompletion
