import ReuseFinish

namespace Erdos1159.Reuse
open Finset GridRepair PencilKernel
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

/-- The cell-degree second moment only uses the uniqueness of the common
    cell of different task lines. -/
theorem degree_moments (a : L → Equiv.Perm (Fin q)) (H : Finset L)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) :
    ∑ z, (through H (BoardLines a) z).card = H.card*q ∧
      ∑ z, (through H (BoardLines a) z).card^2 ≤ H.card*q+H.card^2 := by
  classical
  let mark := through H (BoardLines a)
  have mass : ∑ z, (mark z).card = H.card*q := by
    calc
      _ = ∑ z : Cell q, ∑ l∈H, if z∈graph (a l) then 1 else 0 := by simp [mark,through,BoardLines,Finset.sum_boole]
      _ = ∑ l∈H, ∑ z : Cell q, if z∈graph (a l) then 1 else 0 := sum_comm
      _ = _ := by simp only [Finset.sum_boole,filter_mem_eq_inter,univ_inter,graph_card,Nat.cast_id,sum_const,nsmul_eq_mul]
  let pairs := fun z => (mark z).offDiag
  have dis : ∀ z ∈ (univ : Finset (Cell q)), ∀ y ∈ (univ : Finset (Cell q)), z≠y →
      Disjoint (pairs z) (pairs y) := by
    intro z _ y _ ne
    apply disjoint_left.mpr
    rintro ⟨l,m⟩ h k
    obtain ⟨lz,mz,nlm⟩ := mem_offDiag.mp h
    obtain ⟨ly,my,_⟩ := mem_offDiag.mp k
    have p := (mem_graph _ _).mp (mem_filter.mp lz).2
    have v := (mem_graph _ _).mp (mem_filter.mp ly).2
    have e := unique l m nlm z.1 y.1 (p.trans ((mem_graph _ _).mp (mem_filter.mp mz).2).symm)
      (v.trans ((mem_graph _ _).mp (mem_filter.mp my).2).symm)
    exact ne (Prod.ext e (p.symm.trans ((congrArg (a l) e).trans v)))
  have incl : univ.biUnion pairs ⊆ H.offDiag := by
    intro z hz
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hz
    exact offDiag_mono (filter_subset _ _) h
  have bound : ∑ z, (pairs z).card≤H.card^2 := by
    rw [←card_biUnion dis]
    exact (card_le_card incl).trans (by rw [offDiag_card,sq]; exact Nat.sub_le _ _)
  have split (z) : (mark z).card^2 = (mark z).card+(pairs z).card := by
    have le : (mark z).card ≤ (mark z).card*(mark z).card := Nat.le_mul_self _
    rw [sq]; dsimp [pairs]; rw [offDiag_card]; omega
  refine ⟨mass,?_⟩
  change ∑ z, (mark z).card^2 ≤ _
  simp_rw [split]
  rw [sum_add_distrib,mass]
  omega

/-- At least one eighth of all grid cells have degree d when H has at
    least q tasks and d is no more than half the average degree. -/
theorem many_centers (a : L → Equiv.Perm (Fin q)) (H : Finset L) (d : ℕ)
    (hq : 0<q) (hH : q≤H.card) (low : 2*q*d≤H.card)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) :
    q^2≤8*(rich H a d).card := by
  classical
  let G := rich H a d
  let deg := fun z => (through H (BoardLines a) z).card
  obtain ⟨total,second⟩ := degree_moments a H unique
  have cut : ∑ z∈(univ \ G), deg z ≤ q^2*d := by
    calc
      _ ≤ ∑ _z∈(univ \ G), d := sum_le_sum (fun z hz => by
        by_contra! more
        exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,more.le⟩))
      _ ≤ q^2*d := by
        rw [sum_const,nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (by simpa [Fintype.card_prod,sq] using card_le_univ (univ \ G))
  have mass := sum_sdiff (subset_univ G) (f:=deg)
  change ∑ z, deg z=H.card*q at total
  rw [total] at mass
  have lower : H.card*q≤2*∑ z∈G, deg z := by nlinarith only [cut,mass,Nat.mul_le_mul_right q low]
  have cs : (∑ z∈G, deg z)^2≤G.card*∑ z∈G, (deg z)^2 := by
    simpa using (sum_mul_sq_le_sq_mul_sq (R:=ℕ) G (fun _ => 1) deg)
  have subset : (∑ z∈G,(deg z)^2) ≤ H.card*q+H.card^2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ G) (fun _ _ _ => Nat.zero_le _)).trans second
  have cmp : H.card*q+H.card^2≤2*H.card^2 := by nlinarith only [Nat.mul_le_mul_left H.card hH]
  have a1 := (Nat.pow_le_pow_left lower 2).trans_eq (show (2*∑ z∈G,deg z)^2=4*(∑ z∈G,deg z)^2 by ring)
  have a2 := Nat.mul_le_mul_left 4 (cs.trans (Nat.mul_le_mul_left G.card (subset.trans cmp)))
  have hp : 0<H.card := by omega
  have pos : 0<H.card^2 := pow_pos hp _
  exact Nat.le_of_mul_le_mul_left (show H.card^2*q^2≤H.card^2*(8*G.card) by nlinarith only [a1,a2]) pos

#print axioms many_centers
end Erdos1159.Reuse
