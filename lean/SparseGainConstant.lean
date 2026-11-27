import SparseGainCover
import Mathlib.Data.Complex.ExponentialBounds

namespace Erdos1159.PencilKernel
open Finset Real GridRepair
attribute [local instance] Classical.propDecidable

/-- A constant-cost potential budget in the genuinely sublinear regime.
    At most i accidental chances cost a combined factor below exp(1)<3. -/
theorem constant_budget (b a w i m K : ℕ) (hb : 0<b)
    (space : i*a≤b) (limit : 3*m<w^K) :
    (b+a)^i*m < b^i*w^K := by
  have pos : 0<(b:ℝ) := by exact_mod_cast hb
  have frac : ((b:ℝ)+a)/b ≤ exp ((a:ℝ)/b) := by
    calc
      _ = (a:ℝ)/b+1 := by field_simp; ring
      _ ≤ _ := add_one_le_exp _
  have exponent : (i:ℝ)*((a:ℝ)/b)≤1 := by
    rw [← mul_div_assoc,div_le_one pos]
    exact_mod_cast space
  have bound : (((b:ℝ)+a)/b)^i ≤ 3 := by
    calc
      _ ≤ (exp ((a:ℝ)/b))^i := pow_le_pow_left (by positivity) frac _
      _ = exp ((i:ℝ)*(a/b)) := (exp_nat_mul _ _).symm
      _ ≤ exp 1 := exp_le_exp.mpr exponent
      _ ≤ _ := exp_one_lt_d9.le.trans (by norm_num)
  rw [div_pow,div_le_iff (pow_pos pos _)] at bound
  have nat : (b+a)^i≤3*b^i := by exact_mod_cast bound
  calc
    (b+a)^i*m ≤ (3*b^i)*m := Nat.mul_le_mul_right _ nat
    _ = b^i*(3*m) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left limit (Nat.pow_pos hb)

/-- Fully numeric witness for the exponent 1/3. If t^6 ≤ q ≤ 64*t^6,
    every t^4 actual residual tasks fit a partial matching of peak fifteen.
    For a pencil core with at most t^2 centers, the quadratic kernel has at
    most t^4 such residuals. -/
theorem constant_fifteen {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (a : L → Equiv.Perm (Fin q)) (R : Finset L) (t : ℕ)
    (large : 32≤t) (lower : t^6≤q) (upper : q≤64*t^6)
    (tasks : R.card≤t^4) (monitors : Fintype.card L≤q^2)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) :
    ∃ S : Finset (Cell q), S.card≤R.card ∧ S⊆R.biUnion (fun l => graph (a l)) ∧
      (∀ l∈R, ∃ x, (x,a l x)∈S) ∧
      (∀ i, (S.filter (fun z => z.1=i)).card≤1 ∧ (S.filter (fun z => z.2=i)).card≤1) ∧
      (∀ l, (S.filter (fun z => a l z.1=z.2)).card≤15) := by
  let b := q/2
  have t4 : 0<t^4 := pow_pos (by omega) _
  have four : 4*t^4≤q := by
    have h := Nat.mul_le_mul_right (t^4) (show 4≤t^2 by nlinarith [Nat.mul_le_mul large large])
    exact (by simpa [pow_succ,Nat.mul_assoc] using h : 4*t^4≤t^6) |>.trans lower
  have two : 2*t^5≤q := by
    have h := Nat.mul_le_mul_right (t^5) (show 2≤t by omega)
    exact (h.trans_eq (by ring)).trans lower
  have hb : 0<b := by dsimp [b]; omega
  have enough : b+2*R.card≤q := by dsimp [b]; omega
  have spent : R.card*(t-1)≤b := by
    have v := Nat.mul_le_mul tasks (Nat.sub_le t 1)
    have eq : t^4*t=t^5 := by ring
    rw [eq] at v
    dsimp [b]
    omega
  have m : Fintype.card L≤4096*t^12 := monitors.trans
    ((Nat.pow_le_pow_left upper 2).trans_eq (by ring))
  have cube : 12288<t^3 := lt_of_lt_of_le (by decide : 12288<(32:ℕ)^3) (Nat.pow_le_pow_left large 3)
  have bound : 3*Fintype.card L < t^15 := by
    have h := Nat.mul_lt_mul_of_pos_right cube (pow_pos (show 0<t by omega) 12)
    have small := Nat.mul_le_mul_left 3 m
    nlinarith only [h,small]
  obtain ⟨S,cnt,supp,hit,axis,peak⟩ := shallow_partial_matching a R t b 15 unique (by omega)
    hb (by decide) enough (constant_budget b (t-1) t R.card (Fintype.card L) 15 hb spent bound)
  exact ⟨S,cnt,supp,hit,fun i => by simpa using axis i,peak⟩

#print axioms constant_budget
#print axioms constant_fifteen
end Erdos1159.PencilKernel
