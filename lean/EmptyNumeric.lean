import Atom
import Parameters

/-! Sum the conditional witness bound over the load of the base line. -/
namespace Erdos1159.Parameters
open Finset Real
open scoped BigOperators

noncomputable def witnessM (q k : ℕ) : ℝ :=
  (A0 q / t q)^k * exp ((k:ℝ) + p q*(k:ℝ)^2*exp (k:ℝ))

theorem A0_nonneg (q : ℕ) : 0 ≤ A0 q :=
  div_nonneg (exp_pos _).le (sqrt_nonneg _)

theorem witnessM_nonneg (q k : ℕ) : 0 ≤ witnessM q k :=
  mul_nonneg (pow_nonneg (div_nonneg (A0_nonneg _) (Nat.cast_nonneg _)) _) (exp_pos _).le

theorem line_mean (q : ℕ) : ((q:ℝ)+1)*p q = L q := by
  unfold p
  field_simp

theorem selected_line_envelope {q : ℕ} (hq : 64 ≤ q) {j : ℕ} (hj : j ≤ q+1) :
    binomialMass (q+1) j (p q) ≤ A0 q * exp ((t q:ℝ)-j) := by
  have hm : ((q+1:ℕ):ℝ)*p q = L q := by simpa using line_mean q
  have hL := four_le_L hq
  apply line_atom_majorant _ _ _ hj _ _ (probability_bounds hq).1 (probability_bounds hq).2
    (by linarith) (by linarith [hm]) hm.le

theorem clipped_mean {q : ℕ} (hq : 64 ≤ q) :
    ∑ s ∈ range (q+2), binomialMass (q+1) s (p q) *
      ((4:ℝ)^(min s (t q)) / 4^(t q)) ≤ 4*A0 q := by
  simpa only [mul_comm] using cap_of_envelope (q+1) (t q) (fun s => binomialMass (q+1) s (p q))
    (A0 q) (A0_nonneg _) (fun _ hj => selected_line_envelope hq hj)

private theorem count_witness_bound {q k : ℕ} (hq : 64 ≤ q) (hk : k ≤ K q) :
    (q:ℝ)^k * witnessM q k ≤ exp (1/4) * (rho q)^k := by
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have ht : (0:ℝ) < t q := by exact_mod_cast (show 0 < t q by have := (le_t (q:=q) (by omega)).1; omega)
  have hfactor : (q:ℝ) * (A0 q / t q) * exp 1 ≤ rho q := by
    unfold rho
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_right ht]
    have h := (le_div_iff hqr).mp (A0_bound (q:=q) (by omega))
    have he : exp (-64) * exp 1 = exp (-63) := by rw [← exp_add]; norm_num
    rw [←he]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    simpa [mul_comm] using h
  unfold witnessM
  rw [exp_add]
  calc
    _ = ((q:ℝ)*(A0 q / t q)*exp 1)^k * exp (p q*(k:ℝ)^2*exp (k:ℝ)) := by
      rw [mul_pow,mul_pow]
      simp only [show exp (k:ℝ) = exp 1 ^ k by simpa using exp_nat_mul (1:ℝ) k]
      ring
    _ ≤ (rho q)^k * exp (1/4) := mul_le_mul
      (pow_le_pow_left (mul_nonneg (mul_nonneg hqr.le (div_nonneg (A0_nonneg _) ht.le))
        (exp_pos _).le) hfactor _) (exp_le_exp.mpr (collision_bound hq hk))
      (exp_pos _).le (pow_nonneg (rho_bounds hq).1 _)
    _ = _ := mul_comm _ _

theorem binomial_pgf (n : ℕ) (p r : ℝ) :
    (∑ s ∈ range (n+1), binomialMass n s p * r^s) = (1-p+p*r)^n := by
  rw [add_comm (1-p), add_pow]
  apply sum_congr rfl
  intro s _
  unfold binomialMass
  rw [mul_pow]
  ring

private theorem pgf_bound {q : ℕ} (hq : 64 ≤ q) :
    (1-p q+p q*rho q)^(q+1) ≤ (16/15 : ℝ)/q := by
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hp := probability_bounds hq
  have hr := rho_bounds hq
  have hn : 0 ≤ 1-p q+p q*rho q := by linarith [mul_nonneg hp.1 hr.1]
  have he16 : exp (1/16) ≤ (16/15:ℝ) := by
    convert exp_bound_div_one_sub_of_interval (by norm_num : 0 ≤ (1/16:ℝ)) (by norm_num) using 1
    norm_num
  calc
    _ ≤ (exp (-p q+p q*rho q))^(q+1) := pow_le_pow_left hn
      (by linarith only [add_one_le_exp (-p q+p q*rho q)]) _
    _ = exp (L q*rho q - L q) := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      calc
        _ = (((q:ℝ)+1)*p q)*rho q - (((q:ℝ)+1)*p q) := by ring
        _ = _ := by rw [line_mean]
    _ = exp (L q*rho q)/q := by rw [exp_sub,show exp (L q) = q from exp_log hqr]
    _ ≤ _ := div_le_div_of_nonneg_right ((exp_le_exp.mpr hr.2.1).trans he16) hqr.le

private theorem gross_hole_bound {q : ℕ} (hq : 64 ≤ q) :
    A0 q + exp (1/4)*((1-p q+p q*rho q)^(q+1) + (rho q)^(K q)) ≤ 3/(2*(q:ℝ)) := by
  have h64 : (64:ℝ) ≤ q := by exact_mod_cast hq
  have hqr : (0:ℝ) < q := by linarith
  have hth : exp (1/4) ≤ (4/3:ℝ) := by
    convert exp_bound_div_one_sub_of_interval (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num) using 1
    norm_num
  have hminus : exp (-64) ≤ (1/64:ℝ) := by
    rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [add_one_le_exp (64:ℝ)]
  have hq6 : (64:ℝ) ≤ (q:ℝ)^6 :=
    h64.trans (by simpa using pow_le_pow_right (show (1:ℝ) ≤ q by linarith) (by decide : 1 ≤ 6))
  have hr7 : 1/(q:ℝ)^7 ≤ (1/64:ℝ)/q := by
    rw [div_div, pow_succ]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right hq6 hqr.le
  have hpg := add_le_add (pgf_bound hq) ((rho_bounds hq).2.2.trans hr7)
  have ha := (A0_bound (q:=q) (by omega)).trans (div_le_div_of_nonneg_right hminus hqr.le)
  have hbound := add_le_add ha (mul_le_mul hth hpg (by
    have hp := probability_bounds hq
    have hr := (rho_bounds hq).1
    have hnn : 0 ≤ 1-p q + p q*rho q := by linarith [mul_nonneg hp.1 hr]
    exact add_nonneg (pow_nonneg hnn _) (pow_nonneg hr _)) (by norm_num))
  apply hbound.trans
  calc
    _ = (1/64 + (4/3)*(16/15+1/64))/(q:ℝ) := by ring
    _ ≤ (3/2)/(q:ℝ) := div_le_div_of_nonneg_right (by norm_num) hqr.le
    _ = _ := by ring

/-- Sum over all base-line occupancies after bounding each possible witness tuple. -/
theorem empty_numeric {q : ℕ} (hq : 64 ≤ q) :
    ∑ s ∈ range (q+2), binomialMass (q+1) s (p q) *
      (if s ≤ t q then (q:ℝ)^(min (K q) s)*witnessM q (min (K q) s) else 1) ≤ 3/(2*(q:ℝ)) := by
  let b := fun s => binomialMass (q+1) s (p q)
  have hp := probability_bounds hq
  have hb (s : ℕ) : 0 ≤ b s := binomialMass_nonneg _ _ hp.1 (by linarith [hp.2])
  have hr := (rho_bounds hq).1
  let e := exp (1/4)
  have he : 0 ≤ e := (exp_pos _).le
  have term (s : ℕ) :
      b s*(if s ≤ t q then (q:ℝ)^(min (K q) s)*witnessM q (min (K q) s) else 1) ≤
        (if t q < s then b s else 0) + e*(b s*(rho q)^s + b s*(rho q)^(K q)) := by
    have hn := mul_nonneg he (add_nonneg (mul_nonneg (hb s) (pow_nonneg hr s))
      (mul_nonneg (hb s) (pow_nonneg hr (K q))))
    by_cases hs : s ≤ t q
    · simp only [if_pos hs,if_neg (not_lt.mpr hs),zero_add]
      have hwin := mul_le_mul_of_nonneg_left (count_witness_bound hq (min_le_left (K q) s)) (hb s)
      apply hwin.trans
      have hh : (rho q)^(min (K q) s) ≤ (rho q)^s + (rho q)^(K q) := by
        by_cases hk : K q ≤ s
        · rw [min_eq_left hk]; exact le_add_of_nonneg_left (pow_nonneg hr _)
        · rw [min_eq_right (le_of_lt (lt_of_not_ge hk))]; exact le_add_of_nonneg_right (pow_nonneg hr _)
      have := mul_le_mul_of_nonneg_left hh (mul_nonneg he (hb s))
      change b s * (e*(rho q)^(min (K q) s)) ≤ _
      convert this using 1 <;> ring
    · rw [if_neg hs,if_pos (lt_of_not_ge hs),mul_one]
      exact le_add_of_nonneg_right hn
  have ht := tail_of_envelope (q+1) (t q) b (A0 q) (A0_nonneg _)
    (fun j hj => selected_line_envelope hq hj)
  have htail : (∑ s ∈ range (q+2), if t q < s then b s else 0) ≤ A0 q := by
    rw [← sum_filter]
    linarith only [ht,A0_nonneg q]
  have hsum : (∑ s ∈ range (q+2), b s) = 1 := sum_binomialMass _ _
  have hpg : (∑ s ∈ range (q+2), b s * (rho q)^s) = (1-p q+p q*rho q)^(q+1) :=
    binomial_pgf _ _ _
  calc
    _ ≤ _ := sum_le_sum (fun s (_ : s ∈ range (q+2)) => term s)
    _ = (∑ s ∈ range (q+2), if t q < s then b s else 0) +
      e*((1-p q+p q*rho q)^(q+1)+(rho q)^(K q)) := by
        rw [sum_add_distrib,←mul_sum,sum_add_distrib,hpg,←sum_mul,hsum,one_mul]
    _ ≤ _ := (add_le_add_right htail _).trans (gross_hole_bound hq)

#print axioms empty_numeric

/-- Total expectations fit the simultaneous averaging thresholds of the repair. -/
theorem line_count_budgets {q N : ℕ} (hq : 64 ≤ q) (hN : N ≤ q^2+q+1) :
    (N:ℝ)*(3/(2*(q:ℝ))) ≤ 8*(q:ℝ)/2 ∧
    (N:ℝ)*(4*A0 q) ≤ 20*(q:ℝ)*exp (-64)/2 := by
  have h64 : (64:ℝ) ≤ q := by exact_mod_cast hq
  have hqr : (0:ℝ) < q := by linarith
  have hn : (N:ℝ) ≤ (q:ℝ)^2+q+1 := by exact_mod_cast hN
  have hN2 : (N:ℝ) ≤ 2*(q:ℝ)^2 := by
    nlinarith only [hn, h64, sq_nonneg ((q:ℝ)-1)]
  constructor
  · rw [←mul_div_assoc, div_le_iff (by positivity : 0 < 2*(q:ℝ))]
    nlinarith only [hN2, sq_nonneg (q:ℝ)]
  · have h := mul_le_mul hN2 (mul_le_mul_of_nonneg_left (A0_bound (q:=q) (by omega))
      (by norm_num : (0:ℝ) ≤ 4)) (mul_nonneg (by norm_num) (A0_nonneg q)) (by positivity)
    apply h.trans
    calc
      _ = 8*(q:ℝ)*exp (-64) := by field_simp; ring
      _ ≤ _ := by linarith only [mul_nonneg hqr.le (exp_pos (-64)).le]

end Erdos1159.Parameters
