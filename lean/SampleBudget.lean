import SampleFull
import ColoredBudget

namespace Erdos1159.SampleReuse
open Finset Real Filter NibbleLimit Handoff Colored
open scoped Topology

private theorem width_bound (q J s : ℕ) (Jp : 0<J) (large : 8*J^2≤q) (margin : q≤J*(q-s)) :
    let b := q/(8*J^2)+1
    b*q+b*q+b*q≤(q-s)^2 ∧ q≤b*(8*J^2) := by
  let D := 8*J^2
  have Dp : 0<D := by dsimp [D]; positivity
  let b := q/D+1
  have major : q≤b*D :=
    ((Nat.div_lt_iff_lt_mul Dp).mp (Nat.lt_succ_self (q/D))).le
  have minor : b*D≤2*q := by
    change (q/D+1)*D≤2*q
    rw [Nat.add_mul,one_mul]
    exact (Nat.add_le_add (Nat.div_mul_le_self _ _) large).trans_eq (by ring)
  have pp := Nat.pow_le_pow_left margin 2
  have m := Nat.mul_le_mul_right q minor
  refine ⟨?_,major⟩
  change b*q+b*q+b*q≤(q-s)^2
  apply Nat.le_of_mul_le_mul_right (c:=J^2) _ (Nat.pow_pos Jp)
  dsimp only [D] at m
  nlinarith only [m,pp,Nat.zero_le (b*q*J^2)]

theorem bernoulli_floor (q s : ℕ) (η δ : ℝ) (qp : 1<q)
    (ep : 0<η) (e1 : η<1) (margin : (s:ℝ)*(1+η)≤(1-δ)*q) :
    δ≤(1-(1+η)/(q:ℝ))^s := by
  have q2 : (2:ℝ)≤q := by exact_mod_cast qp
  have pos : (0:ℝ)<q := by linarith
  have small : (1+η)/(q:ℝ) ≤ 1 := (div_le_one pos).mpr (by linarith)
  have bern := one_add_mul_le_pow (show -2 ≤ -((1+η)/(q:ℝ)) by linarith) s
  rw [show (1:ℝ)+ -((1+η)/(q:ℝ))=1-(1+η)/q by ring] at bern
  apply le_trans _ bern
  field_simp [pos.ne']
  apply (le_div_iff pos).mpr
  nlinarith only [margin]

/-- The finite numerical premises of the registration and completion theorem
    hold uniformly with a linear unused strip; only a constant task density
    (depending on precision and strip width) is needed. -/
theorem parameters (J : ℕ) (Jp : 0<J) :
    ∀ᶠ q : ℕ in atTop, ∀ (s g m h : ℕ) (η δ : ℝ),
      m≤q^2 → g≤q/(8*J^2)+1 → 0<η → η<1 → 0<δ →
      q≤J*(q-s) → q≤J*(q-(2*g+s)) →
      (s:ℝ)*(1+η)≤(1-δ)*q → ((8*J^2:ℕ):ℝ)*q ≤ η^2*δ*h →
      let D := 8*J^2
      let b := q/D+1
      let c := donors J q
      1<q ∧ 0<b ∧ 1<base q ∧
      b*q+b*q+q*g≤(q-s)^2 ∧
      (q:ℝ)^3≤((b*q:ℕ):ℝ)*η^2*((1-(1+η)/q)^s*h) ∧
      (b+(base q-1))^s*m < b^s*(base q)^(witnessCap D q) ∧
      2*g+s≤q ∧ c+cap q+2*g+s≤q+1 ∧ m*q.choose (cap q)<c^(cap q) := by
  let den := 2*J
  have dp : 0<den := by dsimp [den]; omega
  have domb (q : ℕ) : q≤donors J q*den := ((Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self (q/den))).le
  have rare := rare_limit (fun q => q^2) (donors J) den dp (eventually_of_forall (fun _ => le_rfl)) (eventually_of_forall domb)
  have logn : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have capn : Tendsto (fun n : ℕ => (cap n:ℝ)/n) atTop (𝓝 0) := by
    have h := cap_sublog.mul logn
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have ln := log_pos (by exact_mod_cast (show 1<n by omega) : 1<(n:ℝ))
    field_simp [ln.ne']
  have lim := (capn.const_mul (den:ℝ)).eventually (gt_mem_nhds (by simp : (den:ℝ)*0<1))
  filter_upwards [rare.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),lim,
    eventually_ge_atTop (8*J^2),eventually_ge_atTop 2] with q rt ct large q2
  intro s g m h η δ mon smallG ep e1 _δp margin slack bern count
  let D := 8*J^2
  let b := q/D+1
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have bpos : 0<b := by dsimp [b];exact Nat.succ_pos _
  obtain ⟨space,dom⟩ := width_bound q J s Jp large margin
  have low := bernoulli_floor q s η δ q2 ep e1 bern
  have sb : 2*g+s≤q := by
    by_contra! v
    rw [Nat.sub_eq_zero_of_le v.le,mul_zero] at slack
    omega
  have csmall : cap q≤q/den := by
    have h' : (den:ℝ)*(cap q:ℝ)/q<1 := by simpa [mul_div_assoc] using ct
    have z := (div_lt_iff qp).mp h'
    exact (Nat.le_div_iff_mul_le dp).mpr (by exact_mod_cast (by linarith only [z] : (cap q:ℝ)*den≤q))
  have gap : 2*(q/den)≤q-(2*g+s) := by
    apply Nat.le_of_mul_le_mul_right (c:=J) _ Jp
    calc
      _ = (q/den)*den := by dsimp [den];ring
      _ ≤ q := Nat.div_mul_le_self _ _
      _ ≤ _ := by simpa only [mul_comm J] using slack
  have cp : 0<(donors J q:ℝ) := by dsimp [donors]; positivity
  unfold penalty at rt
  have tail : q^2*q.choose (cap q)<(donors J q)^(cap q) := by
    exact_mod_cast (by simpa using (div_lt_iff (pow_pos cp _)).mp rt : (q^2:ℕ)*(q.choose (cap q):ℝ)<(donors J q:ℝ)^(cap q))
  change 1<q ∧ 0<b ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨q2,bpos,by dsimp [base];omega,(Nat.add_le_add_left (by simpa only [Nat.mul_comm q] using Nat.mul_le_mul_right q smallG) _).trans space,?_,witness_budget q s b D m q2 bpos ?_ mon,sb,?_,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ mon) tail⟩
  · have domR : (q:ℝ)≤(b:ℝ)*D := by exact_mod_cast dom
    have mass0 := mul_le_mul_of_nonneg_left count (show 0≤(b:ℝ)*q by positivity)
    have scale := mul_le_mul_of_nonneg_right domR (sq_nonneg (q:ℝ))
    have finish := mul_le_mul_of_nonneg_left low (show 0≤(b:ℝ)*q*η^2*h by positivity)
    push_cast
    dsimp only [D] at scale
    push_cast at scale count mass0 finish
    dsimp only [b,D] at *
    push_cast at finish
    nlinarith only [mass0,scale,finish]
  · exact (show s≤q by omega).trans (by simpa only [Nat.mul_comm D] using dom)
  · change q/den+1+cap q+2*g+s≤q+1
    omega

#print axioms parameters
end Erdos1159.SampleReuse
