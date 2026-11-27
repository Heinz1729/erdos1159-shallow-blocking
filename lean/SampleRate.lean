import SampleFull
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos1159.SampleReuse
open Finset Real Filter NibbleLimit Handoff
open scoped Topology

noncomputable def steps (fracLen : ℝ) (q : ℕ) : ℕ := ⌊fracLen*q⌋₊
noncomputable def precision (h : ℕ → ℕ) (q : ℕ) : ℝ := ((h q:ℝ)/q)^(-(1/4:ℝ))
noncomputable def residualFactor (fracLen : ℝ) (h : ℕ → ℕ) (q : ℕ) : ℝ :=
  exp (-((1-precision h q)*((steps fracLen q:ℝ)/q)))

theorem factor_bound (q s : ℕ) (η : ℝ) (hq : 1<q) (ep : 0<η) :
    (1-(1-η)/(q:ℝ))^s ≤ exp (-((1-η)*((s:ℝ)/q))) := by
  have pos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have q2 : (2:ℝ)≤q := by exact_mod_cast hq
  have nonneg : 0≤1-(1-η)/(q:ℝ) := sub_nonneg.mpr ((div_le_one pos).mpr (by linarith))
  have grow := Real.add_one_le_exp (-((1-η)/(q:ℝ)))
  calc
    _ ≤ (exp (-((1-η)/(q:ℝ))))^s := pow_le_pow_left nonneg (by linarith only [grow]) _
    _ = exp ((s:ℝ)*(-((1-η)/(q:ℝ)))) := (exp_nat_mul _ _).symm
    _ = _ := by congr 1; ring

private theorem slack_of (q t J : ℕ) (β : ℝ) (qp : (0:ℝ)<q) (bp : 0<β)
    (width : 1≤(J:ℝ)*β) (room : (t:ℝ)/q≤1-β) : q≤J*(q-t) := by
  have slack := (div_le_iff qp).mp room
  have tq : t≤q := by exact_mod_cast (by nlinarith only [slack,mul_nonneg bp.le qp.le] : (t:ℝ)≤q)
  have left := mul_le_mul_of_nonneg_right width qp.le
  have right := mul_le_mul_of_nonneg_left slack (show 0≤(J:ℝ) by positivity)
  have z : (q:ℝ)≤J*((q:ℝ)-t) := by nlinarith only [left,right]
  exact_mod_cast (by simpa only [Nat.cast_sub tq] using z : (q:ℝ)≤J*((q-t:ℕ):ℝ))

/-- For every sublinear forbidden degree, superlinear task supply, and fixed
    positive remaining board margin, all finite width and mass tests hold. -/
theorem schedule (g h : ℕ → ℕ) (fracLen : ℝ) (lp : 0<fracLen) (l1 : fracLen<1)
    (sparse : Tendsto (fun q : ℕ => (g q:ℝ)/q) atTop (𝓝 0))
    (rich : Tendsto (fun q : ℕ => (h q:ℝ)/q) atTop atTop) :
    ∃ J : ℕ, 0<J ∧ Tendsto (precision h) atTop (𝓝 0) ∧
      Tendsto (residualFactor fracLen h) atTop (𝓝 (exp (-fracLen))) ∧
      ∀ᶠ q : ℕ in atTop, let s := steps fracLen q; let η := precision h q; let δ := (1-fracLen)/2
        0<η ∧ η<1 ∧ q≤J*(q-s) ∧ q≤J*(q-(2*g q+s)) ∧
        (s:ℝ)*(1+η)≤(1-δ)*q ∧ ((8*J^2:ℕ):ℝ)*q≤η^2*δ*h q := by
  let δ := (1-fracLen)/2
  have dp : 0<δ := by dsimp [δ]; linarith
  have gap : fracLen<1-δ := by dsimp [δ]; linarith
  obtain ⟨J,large⟩ := exists_nat_gt (1/δ)
  have width := (div_lt_iff dp).mp large
  have Jp : 0<J := by
    by_contra! z
    norm_num [show J=0 by omega] at width
  let d := fun q : ℕ => (h q:ℝ)/q
  have thin : Tendsto (precision h) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0<(1/4:ℝ))).comp rich
  have grows : Tendsto (fun q => (d q)^(1/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0<(1/2:ℝ))).comp rich
  have len : Tendsto (fun q : ℕ => (steps fracLen q:ℝ)/q) atTop (𝓝 fracLen) :=
    (tendsto_nat_floor_mul_div_atTop lp.le).comp tendsto_natCast_atTop_atTop
  have frac : Tendsto (residualFactor fracLen h) atTop (𝓝 (exp (-fracLen))) := by
    have z := (Real.continuous_exp.tendsto _).comp (((tendsto_const_nhds (x:=(1:ℝ))).sub thin).mul len).neg
    simpa [residualFactor,Function.comp_def] using z
  have slack : Tendsto (fun q : ℕ => 2*((g q:ℝ)/q) + (steps fracLen q:ℝ)/q) atTop (𝓝 fracLen) := by
    simpa using (sparse.const_mul 2).add len
  have bern : Tendsto (fun q : ℕ => ((steps fracLen q:ℝ)/q)*(1+precision h q)) atTop (𝓝 fracLen) := by
    simpa using len.mul (tendsto_const_nhds.add thin : Tendsto (fun q => 1+precision h q) atTop (𝓝 (1+0)))
  refine ⟨J,Jp,thin,frac,?_⟩
  filter_upwards [eventually_ge_atTop 2,rich.eventually_gt_atTop 0,thin.eventually (gt_mem_nhds zero_lt_one),
    slack.eventually (gt_mem_nhds gap),bern.eventually (gt_mem_nhds gap),
    grows.eventually_ge_atTop (((8*J^2:ℕ):ℝ)/δ)] with q q2 dpos e1 space bernq supply
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hp : 0<d q := dpos
  have ep : 0<precision h q := rpow_pos_of_pos dpos _
  have m0 := slack_of q (2*g q+steps fracLen q) J δ qp dp width.le (by push_cast; simpa [add_div,mul_div_assoc] using space.le)
  refine ⟨ep,e1,m0.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (by omega) _)),m0,?_,?_⟩
  · have z : ((steps fracLen q:ℝ)*(1+precision h q))/q ≤ 1-δ := by
      simpa only [div_mul_eq_mul_div] using bernq.le
    exact (div_le_iff qp).mp z
  · have key : (precision h q)^2*(d q)=(d q)^(1/2:ℝ) := by
      change ((d q)^(-(1/4:ℝ)))^2*d q=_
      rw [← Real.rpow_mul_natCast hp.le,←Real.rpow_add_one hp.ne']
      norm_num
    have supply' := (div_le_iff dp).mp supply
    rw [←key] at supply'
    have scale := mul_le_mul_of_nonneg_right supply' qp.le
    dsimp only [d] at scale
    have cancel : (h q:ℝ)/q*q=h q := by field_simp
    calc
      _ ≤ ((precision h q)^2*((h q:ℝ)/q)*δ)*q := scale
      _ = _ := by rw [show ((precision h q)^2*((h q:ℝ)/q)*δ)*q=
        (precision h q)^2*δ*((h q:ℝ)/q*q) by ring,cancel]

#print axioms schedule
end Erdos1159.SampleReuse
