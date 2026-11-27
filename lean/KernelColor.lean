import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Erdos1159.KernelColor
open Finset Function
open scoped BigOperators

private theorem perm_of_weights {X : Type*} [Fintype X] [DecidableEq X]
    (w : X → X → ℕ) (row : ∀ x, (∑ y,w x y)=2) (col : ∀ y, (∑ x,w x y)=2) :
    ∃ f : X → X, Bijective f ∧ ∀ x, 0<w x (f x) := by
  classical
  let N := fun x => univ.filter (fun y => 0<w x y)
  have hall (S : Finset X) : S.card ≤ (S.biUnion N).card := by
    have restrict_sum (x : X) (hx : x∈S) :
        (∑ y∈S.biUnion N,w x y) = ∑ y,w x y := by
      apply sum_subset (subset_univ _)
      intro y _ hy
      by_contra! nonzero
      exact hy (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero nonzero⟩⟩)
    have bound : S.card*2≤(S.biUnion N).card*2 := calc
      _ = ∑ _x∈S,2 := by simp
      _ = ∑ x∈S, ∑ y∈S.biUnion N,w x y := sum_congr rfl (fun x hx => ((restrict_sum x hx).trans (row x)).symm)
      _ = ∑ y∈S.biUnion N,∑ x∈S,w x y := sum_comm
      _ ≤ ∑ y∈S.biUnion N,∑ x,w x y := sum_le_sum (fun _ _ => sum_le_sum_of_subset (subset_univ _))
      _ = _ := by simp [col]
    omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨f,⟨inj,Finite.surjective_of_injective inj⟩,fun x => (mem_filter.mp (hf x)).2⟩

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

private theorem row_size (F : Finset (α × β)) (i : α) :
    (univ.filter (fun j => (i,j)∈F)).card = (F.filter (fun p => p.1=i)).card := by
  classical
  let e : β ↪ α × β := ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩
  have eq : (univ.filter (fun j => (i,j)∈F)).map e=F.filter (fun p => p.1=i) := by
    ext ⟨k,j⟩
    simp [e,eq_comm]
    aesop
  rw [←eq,card_map]

private theorem col_size (F : Finset (α × β)) (j : β) :
    (univ.filter (fun i => (i,j)∈F)).card = (F.filter (fun p => p.2=j)).card := by
  classical
  let e : α ↪ α × β := ⟨fun i => (i,j),fun _ _ h => congrArg Prod.fst h⟩
  have eq : (univ.filter (fun i => (i,j)∈F)).map e=F.filter (fun p => p.2=j) := by
    ext ⟨k,l⟩
    simp [e,eq_comm]
    aesop
  rw [←eq,card_map]

private theorem remaining {P : Type*} [DecidableEq P]
    (F A : Finset P) (p : P → Prop) [DecidablePred p] (inc : A ⊆ F)
    (cap : (F.filter p).card ≤ 2)
    (witness : (F.filter p).card = 2 → ∃ x∈A, p x) :
    ((F \ A).filter p).card ≤ 1 := by
  classical
  have eq : (F \ A).filter p = F.filter p \ A.filter p := by
    ext x
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [eq,card_sdiff (filter_subset_filter _ inc)]
  by_cases hi : (F.filter p).card=2
  · obtain ⟨x,hx,px⟩ := witness hi
    have := card_pos.mpr (show (A.filter p).Nonempty from ⟨x,mem_filter.mpr ⟨hx,px⟩⟩)
    omega
  · omega

/-- Every finite grid support with at most two cells on each axis is the
    disjoint union of two partial permutation graphs. -/
theorem split (F : Finset (α × β))
    (row : ∀ i, (F.filter (fun x => x.1=i)).card≤2)
    (col : ∀ j, (F.filter (fun x => x.2=j)).card≤2) :
    ∃ A B : Finset (α × β), A∪B=F ∧ Disjoint A B ∧
      (∀ i, (A.filter (fun x => x.1=i)).card≤1) ∧
      (∀ j, (A.filter (fun x => x.2=j)).card≤1) ∧
      (∀ i, (B.filter (fun x => x.1=i)).card≤1) ∧
      (∀ j, (B.filter (fun x => x.2=j)).card≤1) := by
  classical
  let dr := fun i : α => (F.filter (fun x => x.1=i)).card
  let dc := fun j : β => (F.filter (fun x => x.2=j)).card
  let w : α ⊕ β → α ⊕ β → ℕ := fun x y => match x,y with
    | .inl i,.inl k => if i=k then 2-dr i else 0
    | .inr j,.inr l => if j=l then 2-dc j else 0
    | .inl i,.inr j => if (i,j)∈F then 1 else 0
    | .inr j,.inl i => if (i,j)∈F then 1 else 0
  have ws : ∀ x y, w x y = w y x := by
    intro x y
    cases x <;> cases y
    · rename_i i k
      by_cases h:i=k
      · subst k; rfl
      · simp [w,h,Ne.symm h]
    · rfl
    · rfl
    · rename_i j l
      by_cases h:j=l
      · subst l; rfl
      · simp [w,h,Ne.symm h]
  have wr (x : α ⊕ β) : (∑ y,w x y)=2 := by
    rw [Fintype.sum_sum_type]
    cases x with
    | inl i =>
      have eq := row_size F i
      rw [card_filter] at eq
      simp [w,eq,dr,Nat.sub_add_cancel (row i)]
    | inr j =>
      have eq := col_size F j
      rw [card_filter] at eq
      simp [w,eq,dc,Nat.add_sub_of_le (col j)]
  have wc (y : α ⊕ β) : (∑ x,w x y)=2 :=
    (sum_congr rfl (fun x _ => ws x y)).trans (wr y)
  obtain ⟨f,bij,positive⟩ := perm_of_weights w wr wc
  let A := F.filter (fun x => f (.inl x.1) = .inr x.2)
  have inc : A ⊆ F := filter_subset _ _
  refine ⟨A,F \ A,union_sdiff_of_subset inc,disjoint_sdiff,?_,?_,?_,?_⟩
  · intro i
    apply card_le_one.mpr
    rintro ⟨x,y⟩ h₁ ⟨a,b⟩ h₂
    obtain ⟨hx,rfl⟩ := mem_filter.mp h₁
    obtain ⟨ha,ax⟩ := mem_filter.mp h₂
    have u := (mem_filter.mp hx).2
    have v := (mem_filter.mp ha).2
    change a=x at ax
    subst a
    exact Prod.ext rfl (Sum.inr.inj (u.symm.trans v))
  · intro j
    apply card_le_one.mpr
    rintro ⟨x,y⟩ h₁ ⟨a,b⟩ h₂
    obtain ⟨hx,rfl⟩ := mem_filter.mp h₁
    obtain ⟨ha,by'⟩ := mem_filter.mp h₂
    have u := (mem_filter.mp hx).2
    have v := (mem_filter.mp ha).2
    change b=y at by'
    subst b
    exact Prod.ext (Sum.inl.inj (bij.1 (u.trans v.symm))) rfl
  · intro i
    apply remaining F A _ inc (row i)
    intro hi
    have pos := positive (.inl i)
    cases ei : f (.inl i) with
    | inl k => simp [ei,w,dr,hi] at pos
    | inr j =>
      have mem : (i,j)∈F := by by_contra h; simp [ei,w,h] at pos
      exact ⟨(i,j),mem_filter.mpr ⟨mem,ei⟩,rfl⟩
  · intro j
    apply remaining F A _ inc (col j)
    intro hj
    obtain ⟨x,ex⟩ := bij.2 (.inr j)
    have pos := positive x
    rw [ex] at pos
    cases x with
    | inl i =>
      have mem : (i,j)∈F := by by_contra h; simp [w,h] at pos
      exact ⟨(i,j),mem_filter.mpr ⟨mem,ex⟩,rfl⟩
    | inr k =>
      by_cases e:k=j
      · subst k; simp [w,dc,hj] at pos
      · simp [w,e] at pos

#print axioms split
end Erdos1159.KernelColor
