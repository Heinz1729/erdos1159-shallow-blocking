import HistoryWindows
import HistoryHeavy

namespace Erdos1159.HistoryRepair
open Finset Function NibbleAdaptive
variable {P I L : Type*} [Fintype P] [DecidableEq P]
attribute [local instance] Classical.propDecidable

def allowance (n g v : ℕ) := (n*g)*(n*g-1)/(v*(v-1))

theorem residual_extend {T H : Finset L} (U : Finset L) (good : U=T \ H)
    (test : L → Prop) [DecidablePred test] (r e : ℕ) (small : (U.filter test).card≤r) (few : H.card≤e) :
    (T.filter test).card≤r+e := by
  classical
  have inc : T.filter test ⊆ U.filter test ∪ H := by
    intro l hl
    by_cases h : l∈H
    · exact mem_union_right _ h
    · obtain ⟨lt,ok⟩ := mem_filter.mp hl
      exact mem_union_left _ (mem_filter.mpr ⟨good.symm ▸ mem_sdiff.mpr ⟨lt,h⟩,ok⟩)
  exact ((card_le_card inc).trans (card_union_le _ _)).trans (Nat.add_le_add small few)

theorem from_heavy (T : Finset L) (a : L → Equiv.Perm P) (bad : P → P → Prop)
    (M : Finset I) (m : I → P → P) (g v d b c k r s e : ℕ)
    (exceptions : (T.filter (fun l => v≤(univ.filter (fun x => bad x (a l x))).card)).card≤e)
    (depth : d+v ≤ Fintype.card P+1)
    (row : ∀ x, (univ.filter (bad x)).card≤g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (room₁ : b+2*(g+2)+2 ≤ Fintype.card P)
    (room₂ : c+k+2*(g+1) ≤ Fintype.card P+1)
    (first : let n := Fintype.card P
      (T.card*(n^2)^d)*c^k < (r+1)*(n^2+b)^d*(c^k-M.card*n.choose k))
    (second : let n := Fintype.card P
      (r*(n^2)^d)*c^k < (s+1)*(n^2+b)^d*(c^k-M.card*n.choose k)) :
    ∃ f j : Equiv.Perm P, (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
      (∀ i∈M, (hits f (m i)).card<k ∧ (hits j (m i)).card<k) ∧
      (missed T a f).card≤r+e ∧
      (T.filter (fun l => ∀ x, f x≠a l x ∧ j x≠a l x)).card≤s+e := by
  classical
  let H := T.filter fun l => v≤(univ.filter (fun x => bad x (a l x))).card
  let U := T \ H
  have few : H.card≤e := exceptions
  have usable (l : L) (hl : l∈U) : d≤(univ.filter (fun x => ¬bad x (a l x))).card := by
    obtain ⟨lt,notH⟩ := mem_sdiff.mp hl
    have light : ¬v≤(univ.filter (fun x => bad x (a l x))).card :=
      fun h => notH (mem_filter.mpr ⟨lt,h⟩)
    have total : (univ.filter (fun x => bad x (a l x))).card+
        (univ.filter (fun x => ¬bad x (a l x))).card=(univ : Finset P).card := by
      convert filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset P)) (fun x => bad x (a l x)) using 1
    rw [card_univ] at total
    omega
  have size : U.card≤T.card := card_le_card (sdiff_subset T H)
  obtain ⟨f,j,clean,peaks,one,two⟩ := HistoryWindows.window_pair U a bad d usable M m g b c k r s
    row col room₁ room₂ (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)) first) second
  refine ⟨f,j,clean,peaks,?_,?_⟩
  · unfold missed at one ⊢
    apply residual_extend (T:=T) (H:=H) U rfl (fun l => ∀ x, f x≠a l x) r _ _ few
    exact one
  · exact residual_extend (T:=T) (H:=H) U rfl (fun l => ∀ x, f x≠a l x ∧ j x≠a l x) s _ two few

/-- Arbitrary designated lines may contain forbidden points. The number
    treated as exceptions is controlled by ordered pairs of historical points,
    not by the number of tasks or the number of monitoring lines. -/
theorem arbitrary_tasks (T : Finset L) (a : L → Equiv.Perm P) (bad : P → P → Prop)
    (linear : ∀ l∈T, ∀ m∈T, l≠m → ∀ x y, a l x=a m x → a l y=a m y → x=y)
    (M : Finset I) (m : I → P → P) (g v d b c k r s : ℕ) (hv : 2≤v)
    (depth : d+v ≤ Fintype.card P+1)
    (row : ∀ x, (univ.filter (bad x)).card≤g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (room₁ : b+2*(g+2)+2 ≤ Fintype.card P)
    (room₂ : c+k+2*(g+1) ≤ Fintype.card P+1)
    (first : let n := Fintype.card P
      (T.card*(n^2)^d)*c^k < (r+1)*(n^2+b)^d*(c^k-M.card*n.choose k))
    (second : let n := Fintype.card P
      (r*(n^2)^d)*c^k < (s+1)*(n^2+b)^d*(c^k-M.card*n.choose k)) :
    ∃ f j : Equiv.Perm P, (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
      (∀ i∈M, (hits f (m i)).card<k ∧ (hits j (m i)).card<k) ∧
      (missed T a f).card≤r+allowance (Fintype.card P) g v ∧
      (T.filter (fun l => ∀ x, f x≠a l x ∧ j x≠a l x)).card≤s+allowance (Fintype.card P) g v := by
  classical
  apply from_heavy T a bad M m g v d b c k r s _ _ depth row col room₁ room₂ first second
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega : 0<v) (by omega : 0<v-1))).mpr
  exact HistoryHeavy.heavy_bound T a bad g v row linear

#print axioms arbitrary_tasks
end Erdos1159.HistoryRepair
