import NibbleAdaptive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos1159.NibbleLimit
open Filter Real
open scoped Topology

private theorem threshold_exists (n : ℕ) : ∃ w : ℕ,n^4 ≤ (w+1)^(w+1) := by
  use n^4
  exact (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

/-- Search in increasing order. The first acceptable w is always at most n⁴. -/
def width (n : ℕ) := Nat.find (threshold_exists n)
def cap (n : ℕ) := 2*(width n+1)

theorem factorial_budget (n : ℕ) : n^4 ≤ (cap n).factorial := by
  let w := width n+1
  have h : n^4 ≤ w^w := Nat.find_spec (threshold_exists n)
  have h₁ := Nat.pow_le_pow_left (Nat.le_succ w) w
  have h₂ : (w+1)^w ≤ w.factorial*(w+1)^w := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  exact h.trans <| h₁.trans <| h₂.trans (by simpa [cap,w,two_mul] using
    (Nat.factorial_mul_pow_le_factorial (m:=w) (n:=w)))

private theorem width_top : Tendsto width atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [eventually_ge_atTop ((C+1)^(C+1)+1)] with n hn
  by_contra! small
  have h := Nat.find_spec (threshold_exists n)
  change n^4 ≤ (width n+1)^(width n+1) at h
  have h₁ := Nat.pow_le_pow_left (show width n+1≤C+1 by omega) (width n+1)
  have h₂ := Nat.pow_le_pow_right (Nat.succ_pos C) (show width n+1≤C+1 by omega)
  have h₃ : n ≤ n^4 := Nat.le_self_pow (by decide) _
  exact (not_lt_of_ge (h₃.trans (h.trans (h₁.trans h₂)))) hn

theorem cap_sublog : Tendsto (fun n : ℕ => (cap n : ℝ)/log n) atTop (𝓝 0) := by
  have lg : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have wlog := lg.comp width_top
  have top : Tendsto (fun n : ℕ => (8:ℝ)/log (width n) + 2/log n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop wlog).add (tendsto_const_nhds.div_atTop lg)
  apply squeeze_zero' _ _ top
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega)))
  · filter_upwards [eventually_ge_atTop 2,width_top.eventually (eventually_ge_atTop 2)] with n hn hw
    have wpos : 0<width n := by omega
    have min := Nat.find_min (threshold_exists n) (m:=width n-1) (by change width n-1<width n; omega)
    rw [Nat.sub_add_cancel (by omega : 1≤width n)] at min
    have lt : (width n : ℝ)^(width n) < (n:ℝ)^4 := by exact_mod_cast lt_of_not_ge min
    have ln := Real.log_lt_log (by positivity : 0<(width n:ℝ)^(width n)) lt
    rw [Real.log_pow,Real.log_pow] at ln
    have hL : 0<log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have hwL : 0<log (width n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<width n by omega))
    have key : (2*(width n:ℝ))/log n ≤ 8/log (width n) := by
      rw [div_le_div_iff hL hwL]
      push_cast at ln
      nlinarith
    calc
      _ = 2*(width n:ℝ)/log n + 2/log n := by simp [cap]; ring
      _ ≤ _ := add_le_add_right key _

noncomputable def miss (n b : ℕ) := ((n:ℝ)^2 / ((n:ℝ)^2 + b))^n
noncomputable def penalty (n m k c : ℕ) := (m:ℝ)*(n.choose k)/(c:ℝ)^k
noncomputable def factor (n m k b c : ℕ) := miss n b / (1-penalty n m k c)

private theorem geometric_budget (D : ℕ) (dpos : 0<D) : ∀ᶠ n in atTop,D^(cap n) ≤ n := by
  have h : Tendsto (fun n : ℕ => ((cap n:ℝ)/log n)*log D) atTop (𝓝 0) := by
    simpa using cap_sublog.mul_const (log D)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop 2] with n small hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have dp : (0:ℝ)<D := by exact_mod_cast dpos
  have ln : 0<log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have prod : (cap n:ℝ)*log D < log n := by
    rw [div_mul_eq_mul_div,div_lt_iff ln] at small
    simpa using small
  have realLt : (D:ℝ)^(cap n) < (n:ℝ) := by
    apply (Real.log_lt_log_iff (pow_pos dp _) np).mp
    simpa only [Real.log_pow] using prod
  exact_mod_cast realLt.le

/-- At most n² monitors and any residual board of linear width suffice. -/
theorem rare_limit (m c : ℕ → ℕ) (D : ℕ) (dp : 0<D)
    (mon : ∀ᶠ n in atTop,m n≤n^2) (room : ∀ᶠ n in atTop,n≤c n*D) :
    Tendsto (fun n => penalty n (m n) (cap n) (c n)) atTop (𝓝 0) := by
  apply squeeze_zero' (eventually_of_forall (fun n => by unfold penalty; positivity))
    _ tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [mon,room,geometric_budget D dp,eventually_ge_atTop 1] with n hm hc geo hn
  let k := cap n
  have cp : 0<c n := by by_contra! zero; rw [Nat.eq_zero_of_le_zero zero,zero_mul] at hc; omega
  have choose : n.choose k * k.factorial ≤ n^k := by
    rw [mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]
    exact n.descFactorial_le_pow _
  have num : n*m n*(n.choose k) ≤ (c n)^k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
    calc
      _ = (n*m n)*(n.choose k * k.factorial) := by ring
      _ ≤ (n*n^2)*((c n*D)^k) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
          (choose.trans (Nat.pow_le_pow_left hc _))
      _ = (c n)^k*(n^3*D^k) := by rw [mul_pow]; ring
      _ ≤ (c n)^k*(n^3*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ geo)
      _ ≤ (c n)^k*k.factorial := Nat.mul_le_mul_left _ (by simpa [k,pow_succ] using factorial_budget n)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  unfold penalty
  rw [div_le_div_iff (pow_pos (by exact_mod_cast cp) _) np,one_mul]
  norm_cast
  simpa only [mul_comm,mul_left_comm,mul_assoc,k] using num

theorem miss_limit (b : ℕ → ℕ) (β : ℝ) (pos : 0<β)
    (lim : Tendsto (fun n : ℕ => (b n:ℝ)/n) atTop (𝓝 β)) :
    Tendsto (fun n => miss n (b n)) atTop (𝓝 (exp (-β))) := by
  let z := fun n : ℕ => ((b n:ℝ)/n)/(n:ℝ)
  have z0 : Tendsto z atTop (𝓝 0) := lim.div_atTop tendsto_natCast_atTop_atTop
  have zpos : ∀ᶠ n in atTop,0<z n := by
    filter_upwards [lim.eventually (lt_mem_nhds pos),eventually_ge_atTop 1] with n hb hn
    exact div_pos hb (by exact_mod_cast (show 0<n by omega))
  have deriv : Tendsto (fun y : ℝ => log (1+y)/y) (𝓝[≠] 0) (𝓝 1) := by
    simpa [hasDerivAt_iff_tendsto_slope,slope_fun_def,div_eq_inv_mul] using
      (((hasDerivAt_id (0:ℝ)).const_add 1).log (by simp))
  have zde : Tendsto z atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨z0,zpos.mono (fun _ h => h.ne')⟩
  have e := Real.continuous_exp.continuousAt.tendsto.comp ((lim.mul (deriv.comp zde)).neg)
  simp only [mul_one] at e
  apply e.congr'
  filter_upwards [zpos,eventually_ge_atTop 1] with n hz hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have prod : (b n:ℝ)/n*(log (1+z n)/z n)=(n:ℝ)*log (1+z n) := by
    have h : z n * n = (b n:ℝ)/n := by dsimp [z]; field_simp; ring
    rw [← h]
    field_simp [hz.ne']
    <;> ring
  change exp (-((b n:ℝ)/n*(log (1+z n)/z n))) = _
  rw [prod,exp_neg,exp_nat_mul,exp_log (by linarith)]
  unfold miss
  rw [← inv_pow]
  congr 1
  dsimp [z]
  field_simp
  <;> ring

theorem pair_factor_limit (b m k c : ℕ → ℕ) (ρ : ℝ) (sparse : ρ<1/2)
    (witness : Tendsto (fun n : ℕ => (b n:ℝ)/n) atTop (𝓝 (1-2*ρ)))
    (rare : Tendsto (fun n => penalty n (m n) (k n) (c n)) atTop (𝓝 0)) :
    Tendsto (fun n => (factor n (m n) (k n) (b n) (c n))^2) atTop (𝓝 (exp (-2*(1-2*ρ)))) := by
  have h := (miss_limit b (1-2*ρ) (by linarith) witness).div
    (tendsto_const_nhds.sub rare) (by norm_num : (1:ℝ)-0≠0)
  have f := h.pow 2
  convert f using 1
  congr 1
  rw [sub_zero,div_one,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

#print axioms cap_sublog
#print axioms pair_factor_limit

private theorem sub_limit (h : ℕ → ℕ) (t : ℝ) (lt : t<1)
    (lim : Tendsto (fun n : ℕ => (h n:ℝ)/n) atTop (𝓝 t)) :
    (∀ᶠ n in atTop,h n≤n) ∧ Tendsto (fun n : ℕ => ((n-h n:ℕ):ℝ)/n) atTop (𝓝 (1-t)) := by
  have sub : ∀ᶠ n in atTop,h n≤n := by
    filter_upwards [lim.eventually (gt_mem_nhds lt),eventually_ge_atTop 1] with n hn sz
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have small := (div_lt_iff np).mp hn
    exact_mod_cast (by simpa using small.le : (h n:ℝ)≤n)
  refine ⟨sub,(tendsto_const_nhds.sub lim).congr' ?_⟩
  filter_upwards [sub,eventually_ge_atTop 1] with n hn sz
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [Nat.cast_sub hn]
  field_simp

def choicesB (g n : ℕ) := n-(2*g+6)
def choicesC (g n : ℕ) := n-(2*g+cap n+1)

/-- All numerical hypotheses, except the supplied history density, follow
    from integer choices of b, c and k. The squared multiplicative loss is
    exactly the one arising from the adaptive second matching. -/
theorem parameters (g m : ℕ → ℕ) (H : ℕ) (ρ : ℝ) (sparse : ρ<1/2)
    (history : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 ρ))
    (mon : ∀ᶠ n in atTop,m n≤H*n^2) :
    (∀ᶠ n in atTop,choicesB (g n) n+2*(g n+2)+2 ≤ n ∧
      choicesC (g n) n+cap n+2*(g n+1) ≤ n+1 ∧
      penalty n (m n) (cap n) (choicesC (g n) n)<1 ∧ 0<choicesC (g n) n) ∧
    Tendsto (fun n => (factor n (m n) (cap n) (choicesB (g n) n) (choicesC (g n) n))^2)
      atTop (𝓝 (exp (-2*(1-2*ρ)))) := by
  have logn : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => (cap n:ℝ)/n) atTop (𝓝 0) := by
    have h := cap_sublog.mul logn
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have ln := (Real.log_pos (by exact_mod_cast (show 1<n by omega)) : 0<log (n:ℝ))
    field_simp [ln.ne']
  have con (d : ℝ) : Tendsto (fun n : ℕ => d/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim₁ : Tendsto (fun n : ℕ => ((2*g n+6:ℕ):ℝ)/n) atTop (𝓝 (2*ρ)) := by
    simpa [add_div,mul_div_assoc] using (history.const_mul 2).add (con 6)
  have lim₂ : Tendsto (fun n : ℕ => ((2*g n+cap n+1:ℕ):ℝ)/n) atTop (𝓝 (2*ρ)) := by
    simpa [add_div,mul_div_assoc] using ((history.const_mul 2).add small).add (con 1)
  obtain ⟨r₁,B⟩ := sub_limit _ _ (by linarith) lim₁
  obtain ⟨r₂,C⟩ := sub_limit _ _ (by linarith) lim₂
  let β : ℝ := 1-2*ρ
  have pos : 0<β := by dsimp [β]; linarith
  obtain ⟨D,hd⟩ := exists_nat_gt (2/β)
  have dp : 0<D := by exact_mod_cast (lt_trans (by positivity : (0:ℝ)<2/β) hd)
  have enough : ∀ᶠ n in atTop,n≤choicesC (g n) n*D := by
    filter_upwards [C.eventually (lt_mem_nhds (show β/2<1-2*ρ by dsimp [β] at *; linarith)),
      eventually_ge_atTop 1] with n h sz
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have h' := (lt_div_iff np).mp h
    change β/2*(n:ℝ)<(choicesC (g n) n:ℝ) at h'
    have estimate : (n:ℝ) ≤ (choicesC (g n) n:ℝ)*D := calc
      (n:ℝ) = (β/2*n)*(2/β) := by field_simp <;> ring
      _ ≤ (β/2*n)*D := mul_le_mul_of_nonneg_left hd.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h'.le (by positivity)
    exact_mod_cast estimate
  have base := rare_limit (fun n => n^2) (fun n => choicesC (g n) n) D dp
    (eventually_of_forall (fun _ => le_rfl)) enough
  have scaled : Tendsto (fun n => (H:ℝ)*penalty n (n^2) (cap n) (choicesC (g n) n)) atTop (𝓝 0) := by
    simpa using base.const_mul (H:ℝ)
  have rare : Tendsto (fun n => penalty n (m n) (cap n) (choicesC (g n) n)) atTop (𝓝 0) := by
    apply squeeze_zero' (eventually_of_forall (fun _ => by unfold penalty; positivity)) _ scaled
    filter_upwards [mon] with n hm
    unfold penalty
    rw [← mul_div_assoc,← mul_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  refine ⟨?_,pair_factor_limit _ _ _ _ ρ sparse B rare⟩
  filter_upwards [r₁,r₂,rare.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),enough,
    eventually_ge_atTop 1] with n h₁ h₂ hr en hn
  refine ⟨by dsimp [choicesB]; omega,by dsimp [choicesC]; omega,hr,?_⟩
  by_contra! zero
  rw [Nat.eq_zero_of_le_zero zero,zero_mul] at en
  omega

#print axioms parameters
end Erdos1159.NibbleLimit
