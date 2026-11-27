import Potential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Erdos1159.SparseRepair
open Finset
open scoped BigOperators

/-- Deterministic construction of a partial matching covering all tasks.
The exponential-potential budget counts incidental hits. A task's own step
can contribute one additional hit to its line. The relation `clash` can
mean sharing a row or a column in an affine plane. -/
theorem repair {P L : Type*} [DecidableEq P] [DecidableEq L]
    (tasks monitors : Finset L) (pts : L → Finset P)
    (clash : P → P → Prop) [DecidableRel clash] (a b : ℕ) (hb : 0 < b)
    (symm : ∀ x y, clash x y → clash y x)
    (room : ∀ t ∈ tasks, b + 2*tasks.card ≤ (pts t).card)
    (axis : ∀ t ∈ tasks, ∀ x, ((pts t).filter (clash x)).card ≤ 2)
    (inter : ∀ t ∈ tasks, ∀ l ∈ monitors, l ≠ t →
      ((pts t).filter (· ∈ pts l)).card ≤ 1) :
    ∃ S : Finset P, ∃ load : L → ℕ,
      S.card ≤ tasks.card ∧ S ⊆ tasks.biUnion pts ∧
      (∀ t ∈ tasks, ∃ x ∈ S, x ∈ pts t) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬clash x y) ∧
      (∀ l ∈ monitors, (S.filter (· ∈ pts l)).card ≤
        load l + (if l ∈ tasks then 1 else 0)) ∧
      b^tasks.card * (∑ l ∈ monitors, a^(load l)) ≤
        (b+(a-1))^tasks.card * monitors.card := by
  classical
  let good := fun (W : Finset L) (S : Finset P) (load : L → ℕ) =>
    S.card ≤ W.card ∧ S ⊆ W.biUnion pts ∧
    (∀ t ∈ W, ∃ x ∈ S, x ∈ pts t) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬clash x y) ∧
    (∀ l ∈ monitors, (S.filter (· ∈ pts l)).card ≤
      load l + (if l ∈ W then 1 else 0)) ∧
    b^W.card * (∑ l ∈ monitors, a^(load l)) ≤ (b+(a-1))^W.card * monitors.card
  suffices go : ∀ W ⊆ tasks, ∃ S load, good W S load from go tasks Subset.rfl
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅, fun _ => 0, by simp [good]⟩
  | @insert t W ht ih =>
    intro sub
    have htT := sub (mem_insert_self t W)
    have hWT := (subset_insert t W).trans sub
    obtain ⟨S, n, cnt, support, hit, comp, bound, pot⟩ := ih hWT
    let bad := S.biUnion fun x => (pts t).filter (clash x)
    let A := pts t \ bad
    have hsub : bad ⊆ pts t := by
      intro z hz
      obtain ⟨x,_,hz'⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp hz').1
    have cBad : bad.card ≤ S.card*2 :=
      card_biUnion_le_card_mul S _ 2 (fun x _ => axis t htT x)
    have size : b ≤ A.card := by
      have h := room t htT
      have h' := card_le_card hWT
      change b ≤ (pts t \ bad).card
      rw [card_sdiff hsub]
      omega
    have ne : A.Nonempty := card_pos.mp (lt_of_lt_of_le hb size)
    have unique (l : L) (hl : l ∈ monitors) (hlt : l ≠ t) :
        (A.filter (· ∈ pts l)).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ (sdiff_subset _ _))).trans (inter t htT l hl hlt)
    obtain ⟨x,hx,_,step⟩ := SparsePotential.choose_step A monitors t
      (fun l x => x ∈ pts l) (fun l => a^(n l)) a ne unique
    have xin := (mem_sdiff.mp hx).1
    have allowed : ∀ y ∈ S, ¬clash y x := by
      intro y hy cyx
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨xin,cyx⟩⟩)
    let n' := fun l => n l + if l ≠ t ∧ x ∈ pts l then 1 else 0
    have eqn (l : L) : a^(n' l) =
        if l ≠ t ∧ x ∈ pts l then a*a^(n l) else a^(n l) := by
      dsimp [n']
      split <;> simp_all [pow_succ,Nat.mul_comm]
    let u := ∑ l ∈ monitors, a^(n l)
    let v := ∑ l ∈ monitors, a^(n' l)
    have bigStep : A.card*v ≤ (A.card+(a-1))*u := by
      dsimp [u,v]
      simpa only [eqn] using step
    have smallStep : b*v ≤ (b+(a-1))*u := by
      apply Nat.le_of_mul_le_mul_left (c := A.card) _ (lt_of_lt_of_le hb size)
      calc
        A.card*(b*v) = b*(A.card*v) := by ring
        _ ≤ b*((A.card+(a-1))*u) := Nat.mul_le_mul_left b bigStep
        _ ≤ A.card*((b+(a-1))*u) := by
          have h := Nat.mul_le_mul_right ((a-1)*u) size
          nlinarith only [h]
    refine ⟨insert x S,n',?_,?_,?_,?_,?_,?_⟩
    · rw [card_insert_of_not_mem ht]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right cnt 1)
    · rw [biUnion_insert]
      exact insert_subset_iff.mpr ⟨mem_union_left _ xin,support.trans (subset_union_right _ _)⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl | old
      · exact ⟨x,mem_insert_self _ _,xin⟩
      · obtain ⟨y,hy,hyl⟩ := hit l old
        exact ⟨y,mem_insert_of_mem hy,hyl⟩
    · intro y hy z hz hyz
      by_cases yx : y = x
      · subst y
        have zo : z ∈ S := (mem_insert.mp hz).resolve_left (Ne.symm hyz)
        exact fun c => allowed z zo (symm _ _ c)
      · have yo : y ∈ S := (mem_insert.mp hy).resolve_left yx
        by_cases zx : z = x
        · subst z
          exact allowed y yo
        · exact comp y yo z ((mem_insert.mp hz).resolve_left zx) hyz
    · intro l hl
      have h := bound l hl
      have hg := card_insert_le x (S.filter (· ∈ pts l))
      by_cases hlt : l = t
      · subst l
        simp [filter_insert,xin,n',ht] at h ⊢
        omega
      · by_cases hxl : x ∈ pts l <;> by_cases hlW : l ∈ W <;>
          simp [filter_insert,hxl,n',hlt,hlW] at h ⊢ <;> omega
    · rw [card_insert_of_not_mem ht,pow_succ,pow_succ]
      change b^W.card*b*v ≤ (b+(a-1))^W.card*(b+(a-1))*monitors.card
      calc
        _ = b^W.card*(b*v) := by ring
        _ ≤ b^W.card*((b+(a-1))*u) := Nat.mul_le_mul_left _ smallStep
        _ = (b+(a-1))*(b^W.card*u) := by ring
        _ ≤ (b+(a-1))*((b+(a-1))^W.card*monitors.card) := Nat.mul_le_mul_left _ pot
        _ = _ := by ring

/-- A directly usable finite line-cap theorem. Supply the numerical inequality
once for the board. No exponential weights or auxiliary loads occur in the
conclusion. Each forbidden axis through a chosen point costs at most two
cells on a task. -/
theorem capped {P L : Type*} [DecidableEq P] [DecidableEq L]
    (tasks monitors : Finset L) (pts : L → Finset P)
    (clash : P → P → Prop) [DecidableRel clash] (a b K : ℕ)
    (ha : 1 ≤ a) (hb : 0 < b)
    (symm : ∀ x y, clash x y → clash y x)
    (room : ∀ t ∈ tasks, b + 2*tasks.card ≤ (pts t).card)
    (axis : ∀ t ∈ tasks, ∀ x, ((pts t).filter (clash x)).card ≤ 2)
    (inter : ∀ t ∈ tasks, ∀ l ∈ monitors, l ≠ t →
      ((pts t).filter (· ∈ pts l)).card ≤ 1)
    (budget : (b+(a-1))^tasks.card * monitors.card < b^tasks.card * a^K) :
    ∃ S : Finset P, S.card ≤ tasks.card ∧ S ⊆ tasks.biUnion pts ∧
      (∀ t ∈ tasks, ∃ x ∈ S, x ∈ pts t) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬clash x y) ∧
      (∀ l ∈ monitors, (S.filter (· ∈ pts l)).card ≤ K) := by
  classical
  obtain ⟨S,n,cnt,support,hit,comp,bound,pot⟩ :=
    repair tasks monitors pts clash a b hb symm room axis inter
  refine ⟨S,cnt,support,hit,comp,fun l hl => ?_⟩
  have smaller : n l < K := by
    by_contra h
    have expLe : a^K ≤ a^(n l) := Nat.pow_le_pow_right (by omega) (by omega)
    have term : a^(n l) ≤ ∑ j ∈ monitors, a^(n j) :=
      single_le_sum (fun j _ => Nat.zero_le (a^(n j))) hl
    have impossible := (Nat.mul_le_mul_left (b^tasks.card) (expLe.trans term)).trans pot
    omega
  have count := bound l hl
  split at count <;> omega

#print axioms repair
#print axioms capped
end Erdos1159.SparseRepair
