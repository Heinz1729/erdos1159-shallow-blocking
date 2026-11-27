import NibbleGain

namespace Erdos1159.Permanent
open Finset NibbleCompletion NibbleGain
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem full_tail {q : ℕ} {L : Type*} (bad : Fin q → Fin q → Prop)
    (M : Finset L) (a : L → Equiv.Perm (Fin q)) (g c k : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card≤g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (room : c+k+2*g≤q+1) :
    c^k*((legal bad).filter (fun f => ∃ l∈M, k≤(univ.filter (fun x => f x=a l x)).card)).card ≤
      M.card*q.choose k*(legal bad).card := by
  classical
  let U : Finset (Fin q) := univ
  let p := Equiv.refl (Fin q)
  let tests := U.powersetCard k
  let fam (i : L) (S : Finset (Fin q)) := family U p bad (a i) S
  let T := (legal bad).filter (fun f => ∃ l∈M, k≤(univ.filter (fun x => f x=a l x)).card)
  have same (i : L) : family U p bad (a i) ∅=legal bad := by
    ext f
    simp [U,family,legal]
  have include : T ⊆ M.biUnion (fun i => tests.biUnion (fam i)) := by
    intro f hf
    obtain ⟨ok,i,hi,hits⟩ := mem_filter.mp hf
    obtain ⟨S,sub,n⟩ := le_card_iff_exists_subset_card.mp hits
    refine mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,n⟩,?_⟩⟩
    simpa [fam,family,U] using (show (∀ x, ¬bad x (f x)) ∧ ∀ x∈S, f x=a i x from
      ⟨mem_legal.mp ok,fun x hx => (mem_filter.mp (sub hx)).2⟩)
  have cnt : T.card ≤ ∑ i∈M, ∑ S∈tests, (fam i S).card :=
    (card_le_card include).trans (card_biUnion_le.trans (sum_le_sum (fun i _ => card_biUnion_le)))
  have joint (i : L) (S : Finset _) (hs : S∈tests) : c^k*(fam i S).card≤(legal bad).card := by
    obtain ⟨sub,n⟩ := mem_powersetCard.mp hs
    simpa only [fam,n,same] using joint_count U p bad g c row col (a i) S sub (by simpa [U,n] using room)
  change c^k*T.card≤_
  apply (Nat.mul_le_mul_left _ cnt).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ i∈M, ∑ _S∈tests, (legal bad).card := by
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      exact sum_le_sum (joint i)
    _ = _ := by simp [tests,U,card_powersetCard,Nat.mul_assoc]

#print axioms full_tail
end Erdos1159.Permanent
