import HistoryRepair
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos1159.HistoryThreshold
open Filter HistoryRepair
open scoped Topology

private theorem scaled (n g v : ℕ) (a : ℝ) (hn : 0<n) (ha : 0≤a)
    (cut : (n:ℝ)*a ≤ (v-1 : ℕ)) :
    (allowance n g v:ℝ)*a^2 ≤ (g:ℝ)^2 := by
  have natBound : allowance n g v*(v*(v-1)) ≤ (n*g)*(n*g) :=
    (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have realBound : (allowance n g v:ℝ)*((v:ℝ)*((v-1 : ℕ):ℝ)) ≤ ((n:ℝ)*g)*((n:ℝ)*g) := by
    exact_mod_cast natBound
  have up : ((v-1:ℕ):ℝ) ≤ (v:ℝ) := by exact_mod_cast (Nat.sub_le v 1)
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul (cut.trans up) cut (mul_nonneg (Nat.cast_nonneg _) ha) (Nat.cast_nonneg _))
    (Nat.cast_nonneg (allowance n g v))
  apply le_of_mul_le_mul_left _ (by positivity : 0<(n:ℝ)^2)
  calc
    (n:ℝ)^2*((allowance n g v:ℝ)*a^2) = (allowance n g v:ℝ)*((n*a)*(n*a)) := by ring
    _ ≤ _ := h.trans realBound
    _ = _ := by ring

/-- At the literal ceiling of n times eps, the usable fraction is at least
    1-eps and the discarded fraction has constant at most 4/eps². -/
theorem fixed_threshold (n g h : ℕ) (ε : ℝ) (pos : 0<ε) (small : ε≤1)
    (room : 2≤(n:ℝ)*ε) :
    let v := ⌈(n:ℝ)*ε⌉₊
    let d := n+1-v
    2≤v ∧ d+v=n+1 ∧ 1-ε≤(d:ℝ)/n ∧
      (allowance n g v:ℝ)/h ≤ (4/ε^2)*((g:ℝ)^2/h) := by
  let v := ⌈(n:ℝ)*ε⌉₊
  let d := n+1-v
  change 2≤v ∧ d+v=n+1 ∧ 1-ε≤(d:ℝ)/n ∧ _
  have hn : 0<n := by
    by_contra! z
    have e : n=0 := by omega
    norm_num [e] at room
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  have down : (n:ℝ)*ε ≤ (v:ℝ) := Nat.le_ceil _
  have up : (v:ℝ)<(n:ℝ)*ε+1 := Nat.ceil_lt_add_one (by positivity)
  have le : v≤n := Nat.ceil_le.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left small npos.le)
  have two : 2≤v := by exact_mod_cast room.trans down
  have dt : d+v=n+1 := Nat.sub_add_cancel (by omega : v≤n+1)
  have dr : (d:ℝ)+v=(n:ℝ)+1 := by exact_mod_cast dt
  have cut : (n:ℝ)*(ε/2) ≤ ((v-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤v),Nat.cast_one]
    linarith
  have bound := scaled n g v (ε/2) hn (by positivity) cut
  have num : (allowance n g v:ℝ) ≤ (4/ε^2)*(g:ℝ)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff (sq_pos_of_pos pos)]
    linarith
  refine ⟨two,dt,(le_div_iff npos).mpr (by linarith),?_⟩
  calc
    _ ≤ ((4/ε^2)*(g:ℝ)^2)/h := div_le_div_of_nonneg_right num (Nat.cast_nonneg h)
    _ = _ := by ring

noncomputable def ratio (g h : ℕ) : ℝ := (g:ℝ)^2/h
noncomputable def scale (g h : ℕ) : ℝ := Real.sqrt (Real.sqrt (ratio g h))
noncomputable def cutSize (n g h : ℕ) : ℕ := ⌈(n:ℝ)*scale g h⌉₊+2
noncomputable def depth (n g h : ℕ) : ℕ := n+1-cutSize n g h

theorem allowance_ratio (n g h : ℕ) (hn : 0<n) :
    (allowance n g (cutSize n g h):ℝ)/h ≤ Real.sqrt (ratio g h) := by
  by_cases hz : h=0
  · simp [hz,ratio]
  by_cases gz : g=0
  · simp [gz,allowance,ratio]
  have hp : (0:ℝ)<h := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  have gp : (0:ℝ)<g := by exact_mod_cast (Nat.pos_of_ne_zero gz)
  have rat : 0<ratio g h := div_pos (sq_pos_of_pos gp) hp
  have rt : 0<Real.sqrt (ratio g h) := Real.sqrt_pos.mpr rat
  let v := cutSize n g h
  have cut : (n:ℝ)*scale g h ≤ ((v-1 : ℕ):ℝ) := by
    have h' := Nat.le_ceil ((n:ℝ)*scale g h)
    change _ ≤ ((⌈(n:ℝ)*scale g h⌉₊ + 2 - 1:ℕ):ℝ)
    exact h'.trans (by exact_mod_cast (show ⌈(n:ℝ)*scale g h⌉₊ ≤ ⌈(n:ℝ)*scale g h⌉₊+2-1 by omega))
  have num := scaled n g v (scale g h) hn (Real.sqrt_nonneg _) cut
  rw [show (scale g h)^2=Real.sqrt (ratio g h) from Real.sq_sqrt rt.le] at num
  apply le_of_mul_le_mul_right _ rt
  calc
    ((allowance n g (cutSize n g h):ℝ)/h)*Real.sqrt (ratio g h) =
        ((allowance n g v:ℝ)*Real.sqrt (ratio g h))/h := by dsimp [v]; ring
    _ ≤ (g:ℝ)^2/h := div_le_div_of_nonneg_right num hp.le
    _ = _ := (Real.mul_self_sqrt rat.le).symm

/-- A single threshold for arbitrary sequences with g²/h tending to zero.
    Real division by zero is total in Lean; the bounds remain valid at empty
    batches. Actual residual fractions use nonempty task batches. -/
theorem adaptive_threshold (g h : ℕ → ℕ)
    (sparse : Tendsto (fun n => (g n:ℝ)^2/h n) atTop (𝓝 0)) :
    let v := fun n => cutSize n (g n) (h n)
    let d := fun n => depth n (g n) (h n)
    (∀ n, 2≤v n) ∧ (∀ᶠ n in atTop, d n+v n=n+1) ∧
    Tendsto (fun n => (v n:ℝ)/n) atTop (𝓝 0) ∧
    Tendsto (fun n => (d n:ℝ)/n) atTop (𝓝 1) ∧
    Tendsto (fun n => (allowance n (g n) (v n):ℝ)/h n) atTop (𝓝 0) := by
  let v := fun n => cutSize n (g n) (h n)
  let d := fun n => depth n (g n) (h n)
  change (∀ n, 2≤v n) ∧ (∀ᶠ n in atTop, d n+v n=n+1) ∧ _
  have root : Tendsto (fun n => Real.sqrt (ratio (g n) (h n))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,ratio] using sparse.sqrt
  have small : Tendsto (fun n => scale (g n) (h n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,scale] using root.sqrt
  have inv : Tendsto (fun n : ℕ => (3:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have shrinks : Tendsto (fun n => (v n:ℝ)/n) atTop (𝓝 0) := by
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
  have sum : ∀ᶠ n in atTop, d n+v n=n+1 := by
    filter_upwards [shrinks.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1] with n lt hn
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have h' : v n<n := by exact_mod_cast (by simpa only [one_mul] using (div_lt_iff np).mp lt : (v n:ℝ)<n)
    exact Nat.sub_add_cancel (by omega : v n≤n+1)
  have ones : Tendsto (fun n : ℕ => (1:ℝ)+1/n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  have dl : Tendsto (fun n => (d n:ℝ)/n) atTop (𝓝 1) := by
    apply (by simpa only [sub_zero] using ones.sub shrinks :
      Tendsto (fun n : ℕ => (1:ℝ)+1/n-(v n:ℝ)/n) atTop (𝓝 1)).congr'
    filter_upwards [sum,eventually_ge_atTop 1] with n dt hn
    have tr : (d n:ℝ)+(v n:ℝ)=(n:ℝ)+1 := by exact_mod_cast dt
    have np : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    field_simp
    linarith
  have al : Tendsto (fun n => (allowance n (g n) (v n):ℝ)/h n) atTop (𝓝 0) := by
    apply squeeze_zero' (eventually_of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _ root
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact allowance_ratio n _ _ (by omega)
  exact ⟨fun n => Nat.le_add_left 2 _,sum,shrinks,dl,al⟩

#print axioms fixed_threshold
#print axioms adaptive_threshold
end Erdos1159.HistoryThreshold
