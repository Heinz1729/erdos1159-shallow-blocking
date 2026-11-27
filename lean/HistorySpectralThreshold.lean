import HistoryThreshold

namespace Erdos1159.HistorySpectralThreshold
open Filter
open scoped Topology

noncomputable def ratio (g h : ℕ) : ℝ := (g:ℝ)/h
noncomputable def scale (g h : ℕ) : ℝ := Real.sqrt (Real.sqrt (ratio g h))
noncomputable def margin (n g h : ℕ) := ⌈(n:ℝ)*scale g h⌉₊+2
noncomputable def cutSize (n g h : ℕ) := g+margin n g h
noncomputable def depth (n g h : ℕ) := n+1-cutSize n g h
def allowance (n g v : ℕ) := n^2*g/(v-g)^2

/-- An explicit finite upper bound for the spectral exceptional fraction. -/
theorem allowance_ratio (n g h : ℕ) (hn : 0<n) :
    (allowance n g (cutSize n g h):ℝ)/h ≤ Real.sqrt (ratio g h) := by
  by_cases hz : h=0
  · simp [hz,ratio]
  by_cases gz : g=0
  · simp [gz,allowance,ratio]
  have hp : (0:ℝ)<h := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  have gp : (0:ℝ)<g := by exact_mod_cast (Nat.pos_of_ne_zero gz)
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have rat : 0<ratio g h := div_pos gp hp
  have rt : 0<Real.sqrt (ratio g h) := Real.sqrt_pos.mpr rat
  let v := cutSize n g h
  let E := allowance n g v
  have gap : v-g=margin n g h := Nat.add_sub_cancel_left _ _
  have lower : (n:ℝ)*scale g h≤((v-g:ℕ):ℝ) := by
    rw [gap]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(n:ℝ)*scale g h⌉₊ ≤ margin n g h by
      dsimp [margin]; omega))
  have numN : E*(v-g)^2 ≤ n^2*g := Nat.div_mul_le_self _ _
  have numR : (E:ℝ)*(((v-g:ℕ):ℝ))^2 ≤ (n:ℝ)^2*g := by exact_mod_cast numN
  have sub : (E:ℝ)*((n:ℝ)*scale g h)^2 ≤ (n:ℝ)^2*g :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left (mul_nonneg np.le (Real.sqrt_nonneg _)) lower 2)
      (Nat.cast_nonneg E)).trans numR
  have num : (E:ℝ)*Real.sqrt (ratio g h) ≤ g := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos np)
    calc
      (n:ℝ)^2*((E:ℝ)*Real.sqrt (ratio g h)) = (E:ℝ)*(n*(scale g h))^2 := by
        rw [mul_pow,show (scale g h)^2=Real.sqrt (ratio g h) from Real.sq_sqrt rt.le]
        ring
      _ ≤ _ := sub
  apply le_of_mul_le_mul_right _ rt
  calc
    ((allowance n g (cutSize n g h):ℝ)/h)*Real.sqrt (ratio g h) =
        ((E:ℝ)*Real.sqrt (ratio g h))/h := by dsimp [E,v]; ring
    _ ≤ (g:ℝ)/h := div_le_div_of_nonneg_right num hp.le
    _ = _ := (Real.mul_self_sqrt rat.le).symm

/-- For a historical density tending to ρ, the spectral threshold spends
    only ρ+o(1) of the window and discards o(h) arbitrary assigned tasks. -/
theorem spectral_threshold (g h : ℕ → ℕ) (ρ : ℝ) (below : ρ<1)
    (density : Tendsto (fun n => (g n:ℝ)/n) atTop (𝓝 ρ))
    (sparse : Tendsto (fun n => (g n:ℝ)/h n) atTop (𝓝 0)) :
    let v := fun n => cutSize n (g n) (h n)
    let d := fun n => depth n (g n) (h n)
    (∀ n, g n<v n) ∧ (∀ᶠ n in atTop, d n+v n=n+1) ∧
    Tendsto (fun n => (v n:ℝ)/n) atTop (𝓝 ρ) ∧
    Tendsto (fun n => (d n:ℝ)/n) atTop (𝓝 (1-ρ)) ∧
    Tendsto (fun n => (allowance n (g n) (v n):ℝ)/h n) atTop (𝓝 0) := by
  let v := fun n => cutSize n (g n) (h n)
  let d := fun n => depth n (g n) (h n)
  change (∀ n, g n<v n) ∧ (∀ᶠ n in atTop, d n+v n=n+1) ∧ _
  have root : Tendsto (fun n => Real.sqrt (ratio (g n) (h n))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,ratio] using sparse.sqrt
  have small : Tendsto (fun n => scale (g n) (h n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,scale] using root.sqrt
  have inv : Tendsto (fun n : ℕ => (3:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have slack : Tendsto (fun n => (margin n (g n) (h n):ℝ)/n) atTop (𝓝 0) := by
    apply squeeze_zero' (eventually_of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _
      (by simpa only [add_zero] using small.add inv)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have upper := Nat.ceil_lt_add_one (show 0≤(n:ℝ)*scale (g n) (h n) from
      mul_nonneg np.le (Real.sqrt_nonneg _))
    rw [div_le_iff np]
    change (↑(⌈(n:ℝ)*scale (g n) (h n)⌉₊+2):ℝ) ≤ _
    push_cast
    rw [add_mul,div_mul_cancel₀ _ np.ne']
    linarith
  have vl : Tendsto (fun n => (v n:ℝ)/n) atTop (𝓝 ρ) := by
    simpa only [v,cutSize,Nat.cast_add,add_div,add_zero] using density.add slack
  have sum : ∀ᶠ n in atTop, d n+v n=n+1 := by
    filter_upwards [vl.eventually (gt_mem_nhds below),eventually_ge_atTop 1] with n lt hn
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have h' : v n<n := by exact_mod_cast (by simpa only [one_mul] using (div_lt_iff np).mp lt : (v n:ℝ)<n)
    exact Nat.sub_add_cancel (by omega : v n≤n+1)
  have ones : Tendsto (fun n : ℕ => (1:ℝ)+1/n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  have dl : Tendsto (fun n => (d n:ℝ)/n) atTop (𝓝 (1-ρ)) := by
    apply (ones.sub vl).congr'
    filter_upwards [sum,eventually_ge_atTop 1] with n dt hn
    have tr : (d n:ℝ)+(v n:ℝ)=(n:ℝ)+1 := by exact_mod_cast dt
    have np : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    change (1:ℝ) + 1/n - (v n:ℝ)/n = (d n:ℝ)/n
    field_simp
    linarith
  have al : Tendsto (fun n => (allowance n (g n) (v n):ℝ)/h n) atTop (𝓝 0) := by
    apply squeeze_zero' (eventually_of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _ root
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact allowance_ratio n _ _ (by omega)
  refine ⟨?_,sum,vl,dl,al⟩
  intro n
  dsimp [v,cutSize,margin]
  omega

#print axioms spectral_threshold
end Erdos1159.HistorySpectralThreshold
