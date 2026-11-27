import PermanentExtract
import PermanentTail

namespace Erdos1159.PermanentTask
open NibbleGain Finset Real
open scoped BigOperators
variable {q : ℕ} {L : Type*} [DecidableEq L]
attribute [local instance] Classical.propDecidable

/-- For a board with a positive linear supply of legal switches, the
    single-task private probability is bounded below uniformly in its order. -/
theorem privateFloor_lower (q b : ℕ) (J : ℝ) (qp : 0<q) (bp : 1<b)
    (jp : 0<J) (room : (q:ℝ)≤J*((b:ℝ)-1)) :
    1/(J*exp J) ≤ privateFloor q b := by
  have qr : (0:ℝ)<q := by exact_mod_cast qp
  have br : (1:ℝ)<b := by exact_mod_cast bp
  have rpos : 0<(b:ℝ)-1 := by linarith
  have first := mul_le_mul_of_nonneg_right (add_one_le_exp (1/((b:ℝ)-1))) rpos.le
  have unit : (1/((b:ℝ)-1))*((b:ℝ)-1)=1 := by field_simp [rpos.ne']
  rw [add_mul,unit,one_mul] at first
  have base : (b:ℝ)≤((b:ℝ)-1)*exp (1/((b:ℝ)-1)) := by linarith only [first]
  have powers := pow_le_pow_left (Nat.cast_nonneg b : (0:ℝ)≤_) base q
  rw [mul_pow,←exp_nat_mul] at powers
  have ratio : (q:ℝ)*(1/((b:ℝ)-1))≤J := by
    rw [mul_one_div,div_le_iff rpos]
    exact room
  have cap := powers.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ratio) (pow_nonneg rpos.le q))
  unfold privateFloor
  rw [div_le_div_iff (mul_pos jp (exp_pos J)) (mul_pos qr (pow_pos (by linarith) q)),one_mul]
  have qb : (q:ℝ)≤J*b := by linarith only [room,jp]
  have bulk := mul_le_mul_of_nonneg_right qb (mul_nonneg (pow_nonneg rpos.le q) (exp_pos J).le)
  nlinarith only [mul_le_mul_of_nonneg_left cap qr.le,bulk]

/-- A quantitatively shallow *full* matching with many private centers.
    All hypotheses after incidence and history are explicit numeric budgets. -/
theorem shallow_private (T M : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop)
    (g b c k h s : ℕ) (K β : ℝ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (clean : ∀ l∈T, ∀ x, ¬bad x (a l x)) (tasks : T.Nonempty)
    (pos : 1≤b) (room : b+2*(g+1)+2≤q) (cp : 0<c) (space : c+k+2*g≤q+1)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (kp : 0≤K) (tail : (M.card:ℝ)*(q.choose k)≤(c:ℝ)^k*β)
    (budget : K*h*q+K^2*s + (T.card:ℝ)*(T.card+q)/b + K*T.card*β
      < K*privateFloor q b*T.card) :
    ∃ f : Perm q, (∀ x, ¬bad x (f x)) ∧
      (∀ l∈M, (univ.filter (fun x => f x=a l x)).card<k) ∧
      s≤(centers T a bad f h).card := by
  classical
  let W := (legal bad).filter (fun f => ∃ l∈M, k≤(univ.filter (fun x => f x=a l x)).card)
  have pc : (0:ℝ)<c := by exact_mod_cast cp
  have count := Permanent.full_tail bad M a g c k row col space
  have co : (c:ℝ)^k*(W.card:ℝ)≤(M.card:ℝ)*(q.choose k)*(legal bad).card := by
    exact_mod_cast count
  have prob : (W.card:ℝ) ≤ β*(legal bad).card := by
    apply (mul_le_mul_left (pow_pos pc k)).mp
    exact co.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right tail (Nat.cast_nonneg (legal bad).card : (0:ℝ)≤_))
  obtain ⟨l,hl⟩ := tasks
  have nonempty : (legal bad).Nonempty := ⟨a l,mem_legal.mpr (clean l hl)⟩
  obtain ⟨f,hf,good,win⟩ := extract T a bad W g b h s K β row col clean pos room unique nonempty kp
    (filter_subset _ _) prob budget
  exact ⟨f,mem_legal.mp hf,fun l hl => lt_of_not_ge (fun large => good (mem_filter.mpr ⟨hf,l,hl,large⟩)),win⟩

#print axioms privateFloor_lower
#print axioms shallow_private
end Erdos1159.PermanentTask
