import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit numerical choices in the bounded-intersection blocking-set construction. -/
namespace Erdos1159.Parameters

open Real

noncomputable def L (q : ℕ) : ℝ := log (q : ℝ)
noncomputable def p (q : ℕ) : ℝ := L q / ((q:ℝ)+1)
noncomputable def t (q : ℕ) : ℕ := ⌈exp 1 * L q - log (L q)/2 + 64⌉₊
noncomputable def K (q : ℕ) : ℕ := ⌊L q/4⌋₊
noncomputable def A0 (q : ℕ) : ℝ := exp ((exp 1 - 1)*L q - t q) / sqrt (L q)
noncomputable def rho (q : ℕ) : ℝ := exp (-63) / t q

private theorem e4 : 32 ≤ exp 4 ∧ exp 4 ≤ 64 := by
  have hl : (5/2 : ℝ) ≤ exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
  have hu : exp 1 ≤ (11/4 : ℝ) := exp_one_lt_d9.le.trans (by norm_num)
  have he : exp 4 = (exp 1)^4 := by convert exp_nat_mul (1:ℝ) 4 using 1; norm_num
  rw [he]
  constructor
  · exact le_trans (by norm_num : (32:ℝ) ≤ (5/2:ℝ)^4) (pow_le_pow_left (by norm_num) hl _)
  · exact le_trans (pow_le_pow_left (exp_pos _).le hu _) (by norm_num)

theorem four_le_L {q : ℕ} (hq : 64 ≤ q) : 4 ≤ L q := by
  exact (le_log_iff_exp_le (by exact_mod_cast (show 0 < q by omega))).mpr
    (e4.2.trans (by exact_mod_cast hq))

theorem L_pos {q : ℕ} (hq : 2 ≤ q) : 0 < L q :=
  log_pos (by exact_mod_cast (show 1 < q by omega))

theorem le_t {q : ℕ} (hq : 2 ≤ q) : 64 ≤ t q ∧ L q ≤ t q := by
  have hl := L_pos hq
  have hlog := log_le_sub_one_of_pos hl
  have he : 2 ≤ exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
  have hm := mul_le_mul_of_nonneg_right he hl.le
  have hu : exp 1 * L q - log (L q)/2 + 64 ≤ t q := Nat.le_ceil _
  constructor
  · exact_mod_cast (show (64:ℝ) ≤ t q by linarith only [hlog,hm,hu,hl])
  · linarith only [hlog,hm,hu,hl]

theorem small_order_cap {q : ℕ} (hq : 2 ≤ q) (hsmall : q < 64) : q+1 ≤ t q :=
  (show q+1 ≤ 64 by omega).trans (le_t hq).1

theorem probability_bounds {q : ℕ} (hq : 64 ≤ q) : 0 ≤ p q ∧ p q ≤ 1/8 := by
  have hl := four_le_L hq
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlin : L q / 4 ≤ exp (L q-4) := by linarith only [add_one_le_exp (L q-4),hl]
  have hmul := mul_le_mul hlin e4.1 (by norm_num : (0:ℝ) ≤ 32) (exp_pos _).le
  have he : exp (L q-4) * exp 4 = q := by
    rw [← exp_add, sub_add_cancel]
    exact exp_log hqr
  rw [he] at hmul
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · apply (div_le_iff (by positivity : 0 < (q:ℝ)+1)).mpr
    linarith

theorem K_bounds {q : ℕ} (hq : 64 ≤ q) :
    L q/8 ≤ K q ∧ (K q : ℝ) ≤ L q/4 ∧ K q ≤ (q+1)/2 := by
  have hl := four_le_L hq
  have hpos : 0 ≤ L q / 4 := by linarith
  have hu : (K q : ℝ) ≤ L q/4 := Nat.floor_le hpos
  have hnear : L q/4 < (K q : ℝ)+1 := Nat.lt_floor_add_one _
  have hone : 1 ≤ K q := Nat.le_floor (by push_cast; linarith)
  have hone' : (1:ℝ) ≤ K q := by exact_mod_cast hone
  refine ⟨by linarith, hu, ?_⟩
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlg : L q ≤ q-1 := log_le_sub_one_of_pos hqr
  have hn : 2*K q ≤ q+1 := by
    exact_mod_cast (show (2:ℝ)*(K q:ℝ) ≤ (q:ℝ)+1 by linarith)
  omega

theorem A0_bound {q : ℕ} (hq : 2 ≤ q) : A0 q ≤ exp (-64) / q := by
  have hl := L_pos hq
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hcap : exp 1 * L q - log (L q)/2 + 64 ≤ t q := Nat.le_ceil _
  have hsr : 0 < sqrt (L q) := sqrt_pos.mpr hl
  have hlog : exp (log (L q)/2) = sqrt (L q) := by rw [←log_sqrt hl.le,exp_log hsr]
  apply (div_le_iff hsr).mpr
  calc
    exp ((exp 1 - 1)*L q - t q) ≤ exp ((-64 - L q) + log (L q)/2) :=
      exp_le_exp.mpr (by linarith only [hcap])
    _ = _ := by rw [exp_add, exp_sub, hlog, show exp (L q) = q from exp_log hqr]

theorem collision_bound {q k : ℕ} (hq : 64 ≤ q) (hk : k ≤ K q) :
    p q * (k:ℝ)^2 * exp (k:ℝ) ≤ 1/4 := by
  have hl := four_le_L hq
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let y := L q / 4
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hky : (k:ℝ) ≤ y := (show (k:ℝ) ≤ K q by exact_mod_cast hk).trans (K_bounds hq).2.1
  have hyexp : y ≤ exp (y-1) := by linarith only [add_one_le_exp (y-1)]
  have hy3 : y^3 ≤ exp (3*(y-1)) := by
    rw [show exp (3*(y-1)) = exp (y-1)^3 by exact exp_nat_mul (y-1) 3]
    exact pow_le_pow_left hy hyexp _
  have e3 : (16:ℝ) ≤ exp 3 := by
    have he : (27/10:ℝ) ≤ exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
    calc
      _ ≤ (27/10:ℝ)^3 := by norm_num
      _ ≤ (exp 1)^3 := pow_le_pow_left (by norm_num) he _
      _ = _ := by convert (exp_nat_mul (1:ℝ) 3).symm using 1; norm_num
  have hfull : exp (3*(y-1)) * exp y * exp 3 = q := by
    rw [← exp_add, ← exp_add, show 3*(y-1)+y+3 = L q by dsimp [y]; ring]
    exact exp_log hqr
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hy3 (exp_pos y).le) e3
    (by norm_num : (0:ℝ) ≤ 16) (by positivity)
  rw [hfull] at hprod
  have hkprod := mul_le_mul (pow_le_pow_left (Nat.cast_nonneg k) hky 2) (exp_le_exp.mpr hky)
    (exp_pos _).le (sq_nonneg y)
  have hkyprod := mul_le_mul_of_nonneg_left hkprod hy
  unfold p
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff (by positivity : 0 < (q:ℝ)+1)]
  rw [show L q = 4*y by dsimp [y]; ring]
  nlinarith only [hkyprod,hprod]

theorem rho_bounds {q : ℕ} (hq : 64 ≤ q) :
    0 ≤ rho q ∧ L q * rho q ≤ 1/16 ∧ (rho q)^(K q) ≤ 1/(q:ℝ)^7 := by
  have ht := le_t (q:=q) (by omega)
  have htr : (1:ℝ) ≤ t q := by exact_mod_cast (show 1 ≤ t q by omega)
  have htpos : (0:ℝ) < t q := by linarith
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h0 : 0 ≤ rho q := div_nonneg (exp_pos _).le htpos.le
  have hr : rho q ≤ exp (-63) := by
    apply (div_le_iff htpos).mpr
    simpa using mul_le_mul_of_nonneg_left htr (exp_pos (-63)).le
  have he63 : exp (-63) ≤ 1/16 := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [add_one_le_exp (63:ℝ)]
  refine ⟨h0,?_,?_⟩
  · unfold rho
    rw [← mul_div_assoc]
    apply le_trans ((div_le_iff htpos).mpr ?_) he63
    simpa [mul_comm] using mul_le_mul_of_nonneg_right ht.2 (exp_pos (-63)).le
  · calc
      _ ≤ (exp (-63))^(K q) := pow_le_pow_left h0 hr _
      _ = exp ((K q:ℝ)*(-63)) := (exp_nat_mul _ _).symm
      _ ≤ exp (-(7 * L q)) := exp_le_exp.mpr (by
        linarith only [(K_bounds hq).1, four_le_L hq])
      _ = _ := by
        rw [exp_neg, show exp (7*L q) = (exp (L q))^7 from exp_nat_mul (L q) 7,
          show exp (L q) = q from exp_log hqr, one_div]

#print axioms A0_bound
#print axioms collision_bound
#print axioms rho_bounds
end Erdos1159.Parameters
