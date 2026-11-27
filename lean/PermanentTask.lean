import NibbleGain
import Mathlib.Tactic.Linarith

namespace Erdos1159.PermanentTask
open NibbleGain NibbleCompletion Finset
open scoped BigOperators
variable {P : Type*} [Fintype P] [DecidableEq P]
attribute [local instance] Classical.propDecidable

private theorem mask_degrees (bad : P → P → Prop) (a : Equiv.Perm P) (S : Finset P) (g : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g) :
    (∀ x, (univ.filter (masked bad a S x)).card≤g+1) ∧
    (∀ y, (univ.filter (fun x => masked bad a S x y)).card≤g+1) := by
  classical
  constructor
  · intro x
    have sub : univ.filter (masked bad a S x) ⊆ univ.filter (bad x) ∪ {a x} := by
      intro y hy
      rcases (mem_filter.mp hy).2 with h|⟨_,h⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_singleton.mpr h)
    simpa using (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (row x) _))
  · intro y
    have sub : univ.filter (fun x => masked bad a S x y) ⊆ univ.filter (fun x => bad x y) ∪ {a.symm y} := by
      intro x hx
      rcases (mem_filter.mp hx).2 with h|⟨_,h⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_singleton.mpr (a.injective (h.symm.trans (a.apply_symm_apply _).symm)))
    simpa using (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (col y) _))

private theorem mask_insert (bad : P → P → Prop) (a : Equiv.Perm P) (S : Finset P) (x : P) :
    legal (masked bad a (insert x S)) = (legal (masked bad a S)).filter (fun f => f x ≠ a x) := by
  classical
  ext f
  simp only [mem_legal,mem_filter,masked,mem_insert]
  constructor
  · intro h
    refine ⟨fun z v => h z (v.imp_right fun w => ⟨Or.inr w.1,w.2⟩),?_⟩
    exact fun v => h x (Or.inr ⟨Or.inl rfl,v⟩)
  · rintro ⟨h,e⟩ z (w|⟨rfl|w,v⟩)
    · exact h z (Or.inl w)
    · exact e v
    · exact h z (Or.inr ⟨w,v⟩)

/-- Lower-tail companion of the earlier upper bound for missing a task. -/
theorem avoid_lower (bad : P → P → Prop) (a : Equiv.Perm P) (S : Finset P) (g b : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (pos : 1≤b) (room : b+2*(g+1)≤Fintype.card P) :
    (b-1)^S.card*(legal bad).card ≤ b^S.card*(legal (masked bad a S)).card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have e : legal (masked bad a ∅) = legal bad := by ext f; simp [masked]
    simp [e]
  | @insert x S hx ih =>
    let old := masked bad a S
    let hit := (legal old).filter fun f => f x=a x
    let miss := (legal old).filter fun f => f x≠a x
    obtain ⟨r,c⟩ := mask_degrees bad a S g row col
    have su := switch_count univ (Equiv.refl P) old (g+1) b r c a ∅ x (mem_univ _) (not_mem_empty x)
      (by simpa using room)
    have e₀ : family univ (Equiv.refl P) old a ∅ = legal old := by
      ext f; simp [family,legal]
    have e₁ : family univ (Equiv.refl P) old a (insert x ∅) = hit := by
      ext f; simp [family,hit,legal]
    rw [e₀,e₁] at su
    have part : hit.card+miss.card=(legal old).card := filter_card_add_filter_neg_card_eq_card _
    have step : (b-1)*(legal old).card ≤ b*miss.card := by
      have t := Nat.sub_add_cancel pos
      nlinarith only [part,su,congrArg (fun v : ℕ => v*(legal old).card) t,
        congrArg (fun v : ℕ => b*v) part]
    rw [card_insert_of_not_mem hx,pow_succ,pow_succ,mask_insert]
    change _ ≤ _*miss.card
    calc
      _ = (b-1)*((b-1)^S.card*(legal bad).card) := by ring
      _ ≤ (b-1)*(b^S.card*(legal old).card) := Nat.mul_le_mul_left _ ih
      _ = b^S.card*((b-1)*(legal old).card) := by ring
      _ ≤ b^S.card*(b*miss.card) := Nat.mul_le_mul_left _ step
      _ = _ := by ring

noncomputable def privateAt (bad : P → P → Prop) (a : Equiv.Perm P) (x : P) : Finset (Equiv.Perm P) :=
  (legal (masked bad a (univ.erase x))).filter (fun f => f x=a x)

/-- The sum counts the legal permutations having exactly one hit, each at
    its unique row. The estimate depends only on board density and size. -/
theorem private_mass (bad : P → P → Prop) (a : Equiv.Perm P) (g b : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (clean : ∀ x, ¬bad x (a x)) (pos : 1≤b) (room : b+2*(g+1)+2≤Fintype.card P) :
    b*Fintype.card P*(b-1)^(Fintype.card P)*(legal bad).card ≤
      b^(Fintype.card P)*(Fintype.card P)^2*(∑ x, (privateAt bad a x).card) := by
  classical
  let Ω₀ := legal (masked bad a univ)
  have each (x : P) : b*Ω₀.card ≤ (Fintype.card P)^2*(privateAt bad a x).card := by
    let S := (univ : Finset P).erase x
    obtain ⟨r,c⟩ := mask_degrees bad a S g row col
    have fr : ¬masked bad a S x (a x) := fun v => v.elim (clean x)
      (fun h => (not_mem_erase _ _) h.1)
    have z := three_switch (masked bad a S) x (a x) fr (g+1) b r c room
    have eq : (legal (masked bad a S)).filter (fun f => f x≠a x) = Ω₀ := by
      rw [← mask_insert]
      simp [S,Ω₀,insert_erase (mem_univ x)]
    rw [eq] at z
    exact z
  have sumBound := sum_le_sum (s:=univ) (fun (x : P) _ => each x)
  rw [sum_const, nsmul_eq_mul,card_univ,←mul_sum] at sumBound
  have avoid := avoid_lower bad a univ g b row col pos (by omega)
  rw [card_univ] at avoid
  calc
    _ = b*Fintype.card P*((b-1)^(Fintype.card P)*(legal bad).card) := by ring
    _ ≤ b*Fintype.card P*(b^(Fintype.card P)*Ω₀.card) := Nat.mul_le_mul_left _ avoid
    _ = b^(Fintype.card P)*(Fintype.card P*(b*Ω₀.card)) := by ring
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (b^(Fintype.card P)) sumBound

#print axioms avoid_lower
#print axioms private_mass
end Erdos1159.PermanentTask
