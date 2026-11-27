import ReuseSamples
import HardFamily

namespace Erdos1159.Reuse
open Finset GridRepair PencilKernel
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private theorem half_avoid (n p j : ℕ) (pn : p≤n) (jn : j≤n) (small : 2*p*j≤n) :
    n.choose j≤2*(n-p).choose j := by
  classical
  rcases j with _|j
  · simp
  rcases n with _|n
  · omega
  let H := range (n+1)
  let G := range (n+1-p)
  have inc : G⊆H := range_subset.mpr (Nat.sub_le _ _)
  have count := HardFamily.reverse_count H G (j+1) 0
  have bad : (H.powersetCard (j+1)).filter (fun S => 0<(S \ G).card) =
      H.powersetCard (j+1) \ G.powersetCard (j+1) := by
    ext S
    simp only [mem_filter,mem_sdiff,mem_powersetCard,card_pos,Finset.sdiff_nonempty]
    tauto
  have legal : G.powersetCard (j+1) ⊆ H.powersetCard (j+1) := by
    intro S hS
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hS
    exact mem_powersetCard.mpr ⟨sub.trans inc,sz⟩
  rw [bad,card_sdiff legal,card_sdiff inc] at count
  simp only [H,G,card_powersetCard,card_range,Nat.add_sub_cancel,Nat.zero_add,mul_one] at count
  have red : n+1-(n+1-p)=p := by omega
  rw [red] at count
  have mono := Nat.choose_le_choose (j+1) (Nat.sub_le (n+1) p)
  have idn := Nat.succ_mul_choose_eq n j
  have left := Nat.mul_le_mul_left (2*(n+1)) count
  have right := Nat.mul_le_mul_right ((n+1).choose (j+1)) small
  have nn := Nat.sub_add_cancel mono
  have endb : (n+1)*((n+1).choose (j+1))≤(n+1)*(2*((n+1-p).choose (j+1))) := by
    nlinarith only [left,right,congrArg (fun t => 2*p*t) idn,congrArg (fun t => (n+1)*2*t) nn]
  exact Nat.le_of_mul_le_mul_left endb (by omega)

private theorem twice_choose (n : ℕ) : 2*n.choose 2 = n*(n-1) := by
  rcases n with _|n
  · decide
  simpa [mul_comm] using (Nat.succ_mul_choose_eq n 1).symm

private theorem two_density (h d m : ℕ) (dh : d≤h) (dm : 2≤d) (mh : m≤h) (mm : 2≤m)
    (enough : h≤9*(d-1)*(m-1)) (avoid : 2*(d-2)*(m-2)≤h-2) :
    h.choose m≤324*d.choose 2*(h-d).choose (m-2) := by
  have ha := half_avoid (h-2) (d-2) (m-2) (by omega) (by omega) avoid
  rw [show h-2-(d-2)=h-d by omega] at ha
  have a : h-1≤9*d*m := (Nat.sub_le _ _).trans
    (enough.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.sub_le _ _)) (Nat.sub_le _ _)))
  have b := Nat.mul_le_mul enough a
  have v : h.choose 2 ≤ 162*d.choose 2*m.choose 2 := by
    nlinarith only [b,twice_choose h,
      congrArg (fun t => 81*t*(2*m.choose 2)) (twice_choose d),
      congrArg (fun t => 81*(d*(d-1))*t) (twice_choose m)]
  have factor := Nat.choose_mul mh mm
  have bound := Nat.mul_le_mul v ha
  have fin : (m.choose 2)*(h.choose m)≤(m.choose 2)*(324*d.choose 2*(h-d).choose (m-2)) := by
    nlinarith only [bound,factor]
  exact Nat.le_of_mul_le_mul_left fin (Nat.choose_pos mm)

/-- A fixed positive fraction of samples of nearly half the order have
    many cells with two selected tasks. All rounding is explicit. -/
theorem double_frequency {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (a : L → Equiv.Perm (Fin q)) (H : Finset L) (m : ℕ)
    (hq : 64≤q) (large : 12*q≤H.card) (near : q≤2*m) (top : 2*m≤q+q/8)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) :
    H.card.choose m ≤ 5000*((H.powersetCard m).filter
      (fun T => q^2/10000≤(rich T a 2).card)).card := by
  let d := H.card/(2*q)
  have floor := Nat.div_mul_le_self H.card (2*q)
  have next := Nat.lt_mul_div_succ H.card (by omega : 0<2*q)
  change d*(2*q)≤H.card at floor
  change H.card<2*q*(d+1) at next
  have d4 : 5≤d := by by_contra! hh; nlinarith only [next,large,Nat.mul_le_mul_left (2*q) (show d+1≤5 by omega)]
  have dsize : H.card≤3*q*(d-1) := by
    have idd : d-1+1=d := by omega
    nlinarith only [next, Nat.mul_le_mul_right q d4,congrArg (q*·) idd]
  have msize : q≤3*(m-1) := by omega
  have denom : H.card≤9*(d-1)*(m-1) := dsize.trans (by
    nlinarith only [Nat.mul_le_mul_right (3*(d-1)) msize])
  have mild : m≤q := by omega
  have avoid : 2*(d-2)*(m-2)≤H.card-2 := by
    have dl : d-2+2=d := by omega
    have both := Nat.mul_le_mul_left (2*(d-2)) ((Nat.sub_le m 2).trans mild)
    have hh : H.card-2+2=H.card := by omega
    nlinarith only [both,congrArg (fun t => 2*q*t) dl,floor,hq,hh]
  have den := two_density H.card d m (by nlinarith only [floor, Nat.le_mul_of_pos_right d (by omega : 0<2*q)])
    (by omega) (by omega) (by omega) denom avoid
  have centers := many_centers a H d (by omega) (by omega) (by nlinarith only [floor]) unique
  have census := sample_census a H d m (q^2/10000) (by omega)
  have bound := Nat.mul_le_mul centers den
  have lim := Nat.div_mul_le_self (q^2) 10000
  have lim2 := Nat.mul_le_mul_right (H.card.choose m) lim
  have qpos : 0<q^2 := pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_left _ qpos
  nlinarith only [bound,Nat.mul_le_mul_left 2592 census,lim2]

#print axioms double_frequency
end Erdos1159.Reuse
