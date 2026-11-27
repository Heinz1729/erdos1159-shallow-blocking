import HandoffThreshold

namespace Erdos1159.Handoff
open Filter Real Finset Configuration GeometryPair NibbleLimit
open ProjectivePlane (order)
open scoped Topology
universe u v
attribute [local instance] Classical.propDecidable

/-- Entirely explicit hard/soft trade-off. The allowed optional miss count
    is rounded down, and the core is monitored on all physical lines. -/
theorem mixed_capacity (g : ℕ → ℕ) (C β : ℝ) (cp : 0≤C) (bp : 0<β)
    (slack : 2*C+1/β<exp 1)
    (thin : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 0)) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
      [Fintype P] [Fintype L], order P L=n → ∀ (F : Frame P L) (T O : Finset (Across F))
      (bad : P → Prop), (T.card:ℝ)≤C*n →
      (∀ l∈T∪O, ∀ p : P, p∉F.horizon → p∈l.val → ¬bad p) →
      (∀ l : L, (F.r∈l ∨ F.c∈l) → l≠F.horizon →
        (univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad p)).card ≤ g n) →
      ∃ A B : Finset P, A.card=n ∧ B.card=n ∧ Disjoint A B ∧
        (∀ p∈A∪B, p∉F.horizon ∧ ¬bad p) ∧
        (∀ l : L, (A.filter (fun p => p∈l)).card<cap n ∧
          (B.filter (fun p => p∈l)).card<witnessCap D n+cap n) ∧
        (∀ l : L, (F.r∈l ∨ F.c∈l) → (A.filter (fun p => p∈l)).card≤1 ∧
          (B.filter (fun p => p∈l)).card≤1) ∧
        (∀ t∈T, ∃ p∈A∪B, p∈t.val) ∧
        (O.filter (fun l => ∀ p∈A∪B, p∉l.val)).card≤⌊β*O.card⌋₊ := by
  classical
  let v := exp 1-1/β
  have vp : 0<v := by dsimp [v]; linarith
  have small : C/v<1/2 := (div_lt_iff vp).mpr (by dsimp [v]; linarith)
  let a : ℝ := (C/v+1/2)/2
  have hp : 0<a := by dsimp [a]; positivity
  have ha : C/v<a := by dsimp [a]; linarith
  have half : 2*a<1 := by dsimp [a]; linarith
  have den : 0<1-2*a := by linarith
  obtain ⟨D,HD⟩ := exists_nat_ge (a/(1-2*a))
  have GD : a≤(D:ℝ)*(1-2*a) := (div_le_iff den).mp HD
  let H := C/a+1/β
  have Hslack : H*exp (-1)<1 := by
    have h : C/a<v := (div_lt_iff hp).mpr (by simpa [mul_comm] using (div_lt_iff vp).mp ha)
    rw [exp_neg,←div_eq_mul_inv]
    apply (div_lt_one (exp_pos _)).mpr
    dsimp [H,v] at *
    linarith only [h]
  refine ⟨D,?_⟩
  filter_upwards [threshold_plane.{u,v} g D H Hslack thin,eventually_ge_atTop 1] with n all hn
  intro P L _ _ _ _ ord F T O bad size untouched history
  let r := ⌊a*n⌋₊
  let s := ⌊β*O.card⌋₊
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have fl : (r:ℝ)≤a*n := Nat.floor_le (mul_nonneg hp.le np.le)
  have top : a*n < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hd : 2*r<n := by
    have t := mul_lt_mul_of_pos_right half np
    exact_mod_cast (by linarith : 2*(r:ℝ)<n)
  have rb : r≤D*(n-2*r) := by
    have gc := mul_le_mul_of_nonneg_right GD np.le
    have extra := mul_le_mul_of_nonneg_left fl (by positivity : 0≤2*(D:ℝ))
    have a' : (r:ℝ)≤(D:ℝ)*((n:ℝ)-2*(r:ℝ)) := by nlinarith only [gc,extra,fl]
    have eq : ((n-2*r:ℕ):ℝ)=(n:ℝ)-2*(r:ℝ) := by rw [Nat.cast_sub hd.le]; norm_num
    rw [←eq] at a'
    exact_mod_cast a'
  have tCost : (T.card:ℝ)≤C/a*((r:ℝ)+1) := by
    have p := mul_le_mul_of_nonneg_left top.le (div_nonneg cp hp.le)
    have eq : C/a*(a*n)=C*n := by field_simp; ring
    rw [eq] at p
    exact size.trans p
  have oCost : (O.card:ℝ)≤1/β*((s:ℝ)+1) := by
    have top' : β*O.card < (s:ℝ)+1 := Nat.lt_floor_add_one _
    rw [one_div,mul_comm,←div_eq_mul_inv]
    exact (le_div_iff bp).mpr (by simpa [mul_comm] using top'.le)
  apply all P L ord F T O bad r s hd rb _ untouched history
  push_cast
  dsimp [H]
  nlinarith only [mul_le_mul_of_nonneg_left tCost (by positivity : 0≤(s:ℝ)+1),
    mul_le_mul_of_nonneg_left oCost (by positivity : 0≤(r:ℝ)+1)]

#print axioms mixed_capacity
end Erdos1159.Handoff
