import SampleRate

namespace Erdos1159.SampleReuse
open Real Filter
open scoped Topology

noncomputable def ownershipFactor (fracLen : ℝ) (h : ℕ → ℕ) (q : ℕ) : ℝ :=
  let η := precision h q
  (1-η)*exp (-(((steps fracLen q:ℝ)/q)*(1+η)/(1-(1+η)/(q:ℝ))))

theorem owner_floor (q s : ℕ) (η : ℝ) (qp : 1<q) (_ep : 0<η) (e1 : η<1) :
    exp (-(((s:ℝ)/q)*(1+η)/(1-(1+η)/(q:ℝ))))≤(1-(1+η)/(q:ℝ))^s := by
  have q2 : (2:ℝ)≤q := by exact_mod_cast qp
  have qpos : (0:ℝ)<q := by linarith only [q2]
  let x := (1+η)/(q:ℝ)
  have xl : x<1 := (div_lt_one qpos).mpr (by linarith)
  have pos := sub_pos.mpr xl
  have inv := log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv] at inv
  have lb : -(x/(1-x))≤log (1-x) := by
    have eqn : (1-x)⁻¹-1=x/(1-x) := by field_simp [pos.ne']
    rw [eqn] at inv
    linarith only [inv]
  have seq := exp_le_exp.mpr (mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg s))
  rw [exp_nat_mul (log (1-x)) s,exp_log pos] at seq
  convert seq using 2
  dsimp only [x]
  ring

theorem owner_limit (h : ℕ → ℕ) (fracLen : ℝ) (lp : 0≤fracLen)
    (thin : Tendsto (precision h) atTop (𝓝 0)) :
    Tendsto (ownershipFactor fracLen h) atTop (𝓝 (exp (-fracLen))) := by
  have len : Tendsto (fun q : ℕ => (steps fracLen q:ℝ)/q) atTop (𝓝 fracLen) :=
    (tendsto_nat_floor_mul_div_atTop lp).comp tendsto_natCast_atTop_atTop
  have up := (tendsto_const_nhds (x:=(1:ℝ))).add thin
  have down := (tendsto_const_nhds (x:=(1:ℝ))).sub thin
  have rat := up.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have div := (len.mul up).div ((tendsto_const_nhds (x:=(1:ℝ))).sub rat) (by norm_num)
  have e := (Real.continuous_exp.tendsto _).comp div.neg
  simpa [ownershipFactor,Function.comp_def] using down.mul e

#print axioms owner_floor
#print axioms owner_limit
end Erdos1159.SampleReuse
