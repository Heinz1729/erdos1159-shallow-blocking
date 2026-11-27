import HandoffLimit

namespace Erdos1159.Colored
open Filter Real NibbleLimit Handoff
open scoped Topology

def donors (J q : ℕ) := q/(2*J)+1

/-- Uniform switching and completion budgets, allowing arbitrary board data
    once each of the two remaining widths is a fixed fraction of q. -/
theorem uniform_budgets (J : ℕ) (jh : 0<J) :
    ∀ᶠ q : ℕ in atTop, ∀ s g n m : ℕ, n≤s → m≤q^2 →
      q≤J*(q-2*s) → q≤J*(q-(2*(g+1)+s)) →
      (0<q-2*s) ∧ ((q-2*s)+2*s≤q) ∧
      (∀ i≤n, ((q-2*s)+(base q-1))^i*m < (q-2*s)^i*(base q)^(witnessCap J q)) ∧
      (2*(g+1)+s≤q) ∧
      (donors J q+cap q+2*(g+1)+s≤q+1) ∧
      m*q.choose (cap q)<(donors J q)^(cap q) := by
  let j := 2*J
  have jp : 0<j := by dsimp [j]; omega
  have dom (q : ℕ) : q≤donors J q*j := by
    change q≤(q/j+1)*j
    exact (Nat.div_lt_iff_lt_mul jp).mp (Nat.lt_succ_self (q/j)) |>.le
  have rare := rare_limit (fun q => q^2) (donors J) j jp (eventually_of_forall (fun _ => le_rfl))
    (eventually_of_forall dom)
  have logn : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have capn : Tendsto (fun n : ℕ => (cap n:ℝ)/n) atTop (𝓝 0) := by
    have h := cap_sublog.mul logn
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2] with q hq
    have ln := Real.log_pos (by exact_mod_cast (show 1<q by omega) : 1<(q:ℝ))
    field_simp [ln.ne']
  have lim := (capn.const_mul (j:ℝ)).eventually (gt_mem_nhds (by simp : (j:ℝ)*0<1))
  filter_upwards [rare.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    lim,eventually_ge_atTop 2] with q rareQ capQ qh
  intro s g n m ns mm rs hs
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have capBound : cap q≤q/j := by
    have h : (j:ℝ)*(cap q:ℝ)/q < 1 := by simpa [mul_div_assoc] using capQ
    have h' := (div_lt_iff qp).mp h
    exact (Nat.le_div_iff_mul_le jp).mpr (by exact_mod_cast (by linarith only [h'] : (cap q:ℝ)*j≤q))
  have rb : 0<q-2*s := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at rs
    omega
  have hb : 0<q-(2*(g+1)+s) := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at hs
    omega
  have guard : 2*(q/j) ≤ q-(2*(g+1)+s) := by
    apply Nat.le_of_mul_le_mul_right (c:=J) _ jh
    calc
      _ = (q/j)*j := by dsimp [j]; ring
      _ ≤ q := Nat.div_mul_le_self _ _
      _ ≤ _ := by simpa only [mul_comm J] using hs
  have cp : 0<(donors J q:ℝ) := by dsimp [donors]; positivity
  unfold penalty at rareQ
  have tail : q^2*q.choose (cap q)<(donors J q)^(cap q) := by
    exact_mod_cast (by simpa using (div_lt_iff (pow_pos cp _)).mp rareQ :
      (q^2:ℕ)*(q.choose (cap q):ℝ)<(donors J q:ℝ)^(cap q))
  refine ⟨rb,by omega,fun i hi => witness_budget q i _ J _ qh rb
    ((show i≤q by omega).trans rs) mm,by omega,?_,lt_of_le_of_lt (Nat.mul_le_mul_right _ mm) tail⟩
  change q/j+1+cap q+2*(g+1)+s≤q+1
  omega

#print axioms uniform_budgets
end Erdos1159.Colored
