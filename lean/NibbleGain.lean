import NibbleCompletion
import Mathlib.Data.Finset.Prod

namespace Erdos1159.NibbleGain
open Finset Function
open scoped BigOperators
variable {P I : Type*} [Fintype P] [DecidableEq P]
attribute [local instance] Classical.propDecidable

noncomputable def legal (bad : P → P → Prop) : Finset (Equiv.Perm P) := by
  classical exact univ.filter fun f => ∀ x, ¬bad x (f x)

@[simp] theorem mem_legal {bad : P → P → Prop} {f : Equiv.Perm P} :
    f ∈ legal bad ↔ ∀ x, ¬bad x (f x) := by classical simp [legal]

/-- Three-row switches yield a lower bound on the chance of any allowed cell.
    The estimate is uniform over the forbidden board. -/
theorem three_switch (bad : P → P → Prop) (x y : P) (free : ¬bad x y)
    (g b : ℕ) (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room : b+2*g+2 ≤ Fintype.card P) :
    b*((legal bad).filter (fun f => f x ≠ y)).card ≤
      (Fintype.card P)^2 * ((legal bad).filter (fun f => f x=y)).card := by
  classical
  let miss := (legal bad).filter (fun f => f x≠y)
  let hit := (legal bad).filter (fun f => f x=y)
  let r (f : Equiv.Perm P) := f.symm y
  let blocked₁ (f : Equiv.Perm P) := univ.filter (fun z => bad (r f) (f z))
  let blocked₂ (f : Equiv.Perm P) := univ.filter (fun z => bad z (f x))
  let donor (f : Equiv.Perm P) := (univ : Finset P) \ ({x,r f} ∪ blocked₁ f ∪ blocked₂ f)
  have ample (f : Equiv.Perm P) : b ≤ (donor f).card := by
    have g₁ : (blocked₁ f).card ≤ g :=
      (card_le_card_of_inj_on f
        (fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => f.injective h)).trans (row (r f))
    have g₂ : (blocked₂ f).card ≤ g := col (f x)
    have small := (card_union_le ({x,r f} ∪ blocked₁ f) (blocked₂ f)).trans
      (Nat.add_le_add_right (card_union_le {x,r f} (blocked₁ f)) _)
    have pair := card_insert_le x ({r f} : Finset P)
    rw [card_singleton] at pair
    have sz := card_sdiff_add_card_inter (univ : Finset P) ({x,r f} ∪ blocked₁ f ∪ blocked₂ f)
    simp only [univ_inter,card_univ] at sz
    dsimp [donor]
    omega
  let turn (u z : P) := (Equiv.swap x u).trans (Equiv.swap x z)
  let encode (w : (_ : Equiv.Perm P) × P) := (r w.1,w.2,(turn (r w.1) w.2).trans w.1)
  let out := (univ : Finset P) ×ˢ ((univ : Finset P) ×ˢ hit)
  have maps (w) (hw : w ∈ miss.sigma donor) : encode w ∈ out := by
    obtain ⟨f,z⟩ := w
    obtain ⟨hf,hz⟩ := mem_sigma.mp hw
    obtain ⟨ok,fx⟩ := mem_filter.mp hf
    have ok' := mem_legal.mp ok
    have rx : r f ≠ x := by
      intro eq
      exact fx (by rw [← eq]; exact f.apply_symm_apply _)
    have exc := (mem_sdiff.mp hz).2
    have zx : z ≠ x := fun e => exc (by simp [e])
    have zr : z ≠ r f := fun e => exc (by simp [e])
    have c₁ : ¬bad (r f) (f z) := fun h =>
      exc (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
    have c₂ : ¬bad z (f x) := fun h => exc (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have atX : turn (r f) z x = r f := by
      simp [turn,Equiv.swap_apply_of_ne_of_ne rx zr.symm]
    have atR : turn (r f) z (r f) = z := by simp [turn]
    have atZ : turn (r f) z z = x := by
      simp [turn,Equiv.swap_apply_of_ne_of_ne zx zr]
    have installed : f (turn (r f) z x) = y := by rw [atX]; exact f.apply_symm_apply _
    refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_legal.mpr ?_,installed⟩⟩⟩
    intro u
    change ¬bad u (f (turn (r f) z u))
    by_cases ux : u=x
    · subst u; rwa [installed]
    by_cases ur : u=r f
    · subst u; rwa [atR]
    by_cases uz : u=z
    · subst u; rwa [atZ]
    simpa [turn,Equiv.swap_apply_of_ne_of_ne ux ur,Equiv.swap_apply_of_ne_of_ne ux uz] using ok' u
  have inj : Set.InjOn encode (miss.sigma donor : Finset _) := by
    rintro ⟨f,z⟩ _ ⟨h,v⟩ _ e
    have er : r f = r h := congrArg Prod.fst e
    have ez : z = v := congrArg (fun w => w.2.1) e
    subst v
    have ep : (turn (r f) z).trans f = (turn (r h) z).trans h := congrArg (fun w => w.2.2) e
    rw [er] at ep
    have same : f=h := by
      ext u
      obtain ⟨t,rt⟩ := (turn (r h) z).surjective u
      simpa [Equiv.trans_apply,rt] using congrArg (fun a : Equiv.Perm P => a t) ep
    subst h
    rfl
  have lim := card_le_card_of_inj_on encode maps inj
  rw [card_sigma] at lim
  calc
    _ = ∑ _f ∈ miss,b := by simp [miss,Nat.mul_comm]
    _ ≤ ∑ f ∈ miss, (donor f).card := sum_le_sum fun f _ => ample f
    _ ≤ _ := by simpa [out,hit,pow_two,Nat.mul_assoc] using lim

/-- After successively forbidding individual target cells of a permutation,
    every row and column acquires at most one extra forbidden cell. -/
def masked (bad : P → P → Prop) (a : Equiv.Perm P) (S : Finset P) (x y : P) : Prop :=
  bad x y ∨ x ∈ S ∧ y=a x

theorem miss_line (bad : P → P → Prop) (a : Equiv.Perm P) (S : Finset P)
    (usable : ∀ x ∈ S, ¬bad x (a x)) (g b : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room : b+2*(g+1)+2 ≤ Fintype.card P) :
    ((Fintype.card P)^2+b)^S.card * (legal (masked bad a S)).card ≤
      ((Fintype.card P)^2)^S.card * (legal bad).card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have e : legal (masked bad a ∅) = legal bad := by ext f; simp [masked]
    simp [e]
  | @insert x S fresh ih =>
    have before := ih (fun u hu => usable u (mem_insert_of_mem hu))
    let old := masked bad a S
    let n := (Fintype.card P)^2
    have rows (u : P) : (univ.filter (old u)).card ≤ g+1 := by
      have sub : univ.filter (old u) ⊆ univ.filter (bad u) ∪ {a u} := by
        intro v hv
        rcases (mem_filter.mp hv).2 with p | ⟨_,p⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,p⟩)
        · exact mem_union_right _ (mem_singleton.mpr p)
      simpa using ((card_le_card sub).trans (card_union_le _ _)).trans
        (Nat.add_le_add_right (row u) _)
    have cols (v : P) : (univ.filter (fun u => old u v)).card ≤ g+1 := by
      have sub : univ.filter (fun u => old u v) ⊆ univ.filter (fun u => bad u v) ∪ {a.symm v} := by
        intro u hu
        rcases (mem_filter.mp hu).2 with p | ⟨_,p⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,p⟩)
        · exact mem_union_right _ (mem_singleton.mpr (a.injective (p.symm.trans (a.apply_symm_apply v).symm)))
      simpa using ((card_le_card sub).trans (card_union_le _ _)).trans
        (Nat.add_le_add_right (col v) _)
    have free : ¬old x (a x) := fun p => p.elim (usable x (mem_insert_self _ _)) (fun h => fresh h.1)
    have sw := three_switch old x (a x) free (g+1) b rows cols room
    let miss := (legal old).filter (fun f => f x≠a x)
    let hit := (legal old).filter (fun f => f x=a x)
    have partition : hit.card+miss.card = (legal old).card := filter_card_add_filter_neg_card_eq_card _
    have eq : legal (masked bad a (insert x S)) = miss := by
      ext f
      refine ⟨?_,?_⟩
      · intro hf
        have h := mem_legal.mp hf
        refine mem_filter.mpr ⟨mem_legal.mpr (fun v p => h v ?_),fun hx => h x (Or.inr ⟨mem_insert_self _ _,hx⟩)⟩
        rcases p with p|⟨q,w⟩
        · exact Or.inl p
        · exact Or.inr ⟨mem_insert_of_mem q,w⟩
      · intro hf
        obtain ⟨h,nx⟩ := mem_filter.mp hf
        apply mem_legal.mpr
        intro v hv
        rcases hv with hv|⟨q,w⟩
        · exact mem_legal.mp h v (Or.inl hv)
        rcases mem_insert.mp q with rfl|hs
        · exact nx w
        · exact mem_legal.mp h v (Or.inr ⟨hs,w⟩)
    have step : (n+b)*miss.card ≤ n*(legal old).card := by
      change b*miss.card ≤ n*hit.card at sw
      rw [← partition,Nat.mul_add,Nat.add_mul]
      omega
    rw [card_insert_of_not_mem fresh,pow_succ,pow_succ,eq]
    change (n+b)^S.card*(n+b)*miss.card ≤ n^S.card*n*(legal bad).card
    calc
      _ = (n+b)^S.card*((n+b)*miss.card) := by ring
      _ ≤ (n+b)^S.card*(n*(legal old).card) := Nat.mul_le_mul_left _ step
      _ = n*((n+b)^S.card*(legal old).card) := by ring
      _ ≤ n*(n^S.card*(legal bad).card) := Nat.mul_le_mul_left _ before
      _ = _ := by ring

#print axioms three_switch
#print axioms miss_line
end Erdos1159.NibbleGain
