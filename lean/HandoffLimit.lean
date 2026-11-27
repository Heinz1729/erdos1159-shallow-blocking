import HandoffPlane
import HistoryLimit
import Mathlib.Data.Complex.ExponentialBounds

namespace Erdos1159.Handoff
open Filter Real NibbleLimit
open scoped Topology

def base (n : ℕ) := cap n+3
def witnessCap (D n : ℕ) := (D+1)*base n

/-- With a linear reserve of usable rows, every residual size below a fixed
    multiple of that reserve passes the exponential-potential budget. -/
theorem witness_budget (n i b D m : ℕ) (hn : 2≤n) (hb : 0<b) (hi : i≤D*b) (mon : m≤n^2) :
    (b+(base n-1))^i * m < b^i * (base n)^(witnessCap D n) := by
  let w := base n
  have hw : 3≤w := by dsimp [w,base]; omega
  have bw : 0<(b:ℝ) := by exact_mod_cast hb
  have hwr : (3:ℝ)≤w := by exact_mod_cast hw
  have step : ((b:ℝ)+(w-1:ℕ))/b ≤ exp ((w:ℝ)/b) := by
    apply le_trans _ (add_one_le_exp _)
    have hle : ((w-1:ℕ):ℝ)≤w := by exact_mod_cast Nat.sub_le w 1
    rw [div_add_one bw.ne']
    exact (div_le_div_right bw).mpr (by linarith)
  have total : (i:ℝ)*(w/b)≤(D*w:ℕ) := by
    have h : (i:ℝ)≤(D:ℝ)*b := by exact_mod_cast hi
    push_cast
    calc
      _ ≤ ((D:ℝ)*b)*(w/b) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by field_simp; ring
  have geom : (((b:ℝ)+(w-1:ℕ))/b)^i ≤ (w:ℝ)^(D*w) := by
    calc
      _ ≤ (exp ((w:ℝ)/b))^i := pow_le_pow_left (by positivity) step _
      _ = exp ((i:ℝ)*(w/b)) := (exp_nat_mul _ _).symm
      _ ≤ exp (D*w:ℕ) := exp_le_exp.mpr total
      _ = (exp 1)^(D*w) := by simp [← exp_nat_mul]
      _ ≤ (w:ℝ)^(D*w) := pow_le_pow_left (exp_pos _).le (exp_one_lt_d9.le.trans
        ((by norm_num : (2.7182818286:ℝ)≤3).trans hwr)) _
  rw [div_pow] at geom
  have grown : (b+(w-1))^i ≤ b^i*w^(D*w) := by
    have h := (div_le_iff (pow_pos bw i)).mp geom
    exact_mod_cast (by simpa [mul_comm] using h :
      ((b:ℝ)+(w-1:ℕ))^i ≤ (b:ℝ)^i*(w:ℝ)^(D*w))
  have kpos : 1≤w := by omega
  have four : n^4≤w^w := (factorial_budget n).trans <| (Nat.factorial_le_pow _).trans <|
    (Nat.pow_le_pow_left (show cap n≤w by dsimp [w,base]; omega) _).trans <|
      Nat.pow_le_pow_right kpos (by dsimp [w,base]; omega)
  have bigger : m<w^w := lt_of_lt_of_le (lt_of_le_of_lt mon (by nlinarith [show n^2≥4 by nlinarith])) four
  change (b+(w-1))^i*m < b^i*w^((D+1)*w)
  calc
    _ ≤ (b^i*w^(D*w))*m := Nat.mul_le_mul_right _ grown
    _ < (b^i*w^(D*w))*w^w := Nat.mul_lt_mul_of_pos_left bigger (by positivity)
    _ = _ := by rw [Nat.add_mul,one_mul,pow_add]; ring

/-- The full second matching consists of a protected set and a completion;
    both caps together grow sublogarithmically. -/
theorem completed_cap_sublog (D : ℕ) :
    Tendsto (fun n : ℕ => ((witnessCap D n+cap n:ℕ):ℝ)/log n) atTop (𝓝 0) := by
  have lg : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₃ : Tendsto (fun n : ℕ => (3:ℝ)/log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lg
  have h := (((cap_sublog.add h₃).const_mul ((D:ℝ)+1)).add cap_sublog)
  simpa [witnessCap,base,add_div,mul_div_assoc] using h

#print axioms witness_budget
#print axioms completed_cap_sublog
end Erdos1159.Handoff
