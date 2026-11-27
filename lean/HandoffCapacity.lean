import HandoffThreshold

namespace Erdos1159.Handoff
open Filter Real Finset Configuration GeometryPair NibbleLimit
open ProjectivePlane (order)
open scoped Topology
universe u v
attribute [local instance] Classical.propDecidable

/-- Any fixed number C<e/2 of compulsory lines per unit order is feasible
    with two fresh full layers and a sublogarithmic peak. The integer D
    depends on C, uniformly over planes and forbidden histories. -/
theorem exact_capacity (g : ℕ → ℕ) (C : ℝ) (cp : 0≤C) (slack : 2*C<exp 1)
    (thin : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 0)) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
      [Fintype P] [Fintype L], order P L=n → ∀ (F : Frame P L) (T : Finset (Across F))
      (bad : P → Prop), (T.card:ℝ)≤C*n →
      (∀ l∈T, ∀ p : P, p∉F.horizon → p∈l.val → ¬bad p) →
      (∀ l : L, (F.r∈l ∨ F.c∈l) → l≠F.horizon →
        (univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad p)).card ≤ g n) →
      ∃ A B : Finset P, A.card=n ∧ B.card=n ∧ Disjoint A B ∧
        (∀ p∈A∪B, p∉F.horizon ∧ ¬bad p) ∧
        (∀ l : L, (A.filter (fun p => p∈l)).card<cap n ∧
          (B.filter (fun p => p∈l)).card<witnessCap D n+cap n) ∧
        (∀ l : L, (F.r∈l ∨ F.c∈l) → (A.filter (fun p => p∈l)).card≤1 ∧
          (B.filter (fun p => p∈l)).card≤1) ∧
        (∀ t∈T, ∃ p∈A∪B, p∈t.val) := by
  classical
  have small : C*exp (-1)<1/2 := by
    rw [exp_neg,← div_eq_mul_inv]
    exact (div_lt_iff (exp_pos _)).mpr (by linarith)
  let a : ℝ := (C*exp (-1)+1/2)/2
  have hp : 0<a := by dsimp [a]; positivity
  have ha : C*exp (-1)<a := by dsimp [a]; linarith
  have half : 2*a<1 := by dsimp [a]; linarith
  have den : 0<1-2*a := by linarith
  obtain ⟨D,HD⟩ := exists_nat_ge (a/(1-2*a))
  have GD : a≤(D:ℝ)*(1-2*a) := (div_le_iff den).mp HD
  have s : C/a*exp (-1)<1 := by
    rw [div_mul_eq_mul_div,(div_lt_iff hp)]
    simpa using ha
  refine ⟨D,?_⟩
  filter_upwards [threshold_plane.{u,v} g D (C/a) s thin,
    eventually_ge_atTop 1] with n theoremAt hn
  intro P L _ _ _ _ ord F T bad counted untouched history
  let r := ⌊a*n⌋₊
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have fl : (r:ℝ)≤a*n := Nat.floor_le (mul_nonneg hp.le np.le)
  have top : a*n < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hd : 2*r<n := by
    have t := mul_lt_mul_of_pos_right half np
    exact_mod_cast (by linarith : 2*(r:ℝ)<n)
  have rb : r≤D*(n-2*r) := by
    have gc := mul_le_mul_of_nonneg_right GD np.le
    have extra := mul_le_mul_of_nonneg_left fl (by positivity : 0≤2*(D:ℝ))
    have v : (r:ℝ)≤(D:ℝ)*((n:ℝ)-2*(r:ℝ)) := by nlinarith only [gc,extra,fl]
    have eq : ((n-2*r:ℕ):ℝ)=(n:ℝ)-2*(r:ℝ) := by rw [Nat.cast_sub hd.le]; norm_num
    rw [←eq] at v
    exact_mod_cast v
  have cost : (T.card:ℝ)≤C/a*(r+1:ℕ) := by
    have p := mul_le_mul_of_nonneg_left top.le (div_nonneg cp hp.le)
    have eq : C/a*(a*n)=C*n := by field_simp; ring
    rw [eq] at p
    exact counted.trans (by simpa using p)
  obtain ⟨A,B,hA,hB,dis,clean,peak,axes,allT,_⟩ := theoremAt P L ord F T ∅ bad r 0 hd rb
    (by simpa only [zero_add,one_mul,card_empty,mul_zero,add_zero,mul_one] using cost)
    (by simpa using untouched) history
  exact ⟨A,B,hA,hB,dis,clean,peak,axes,allT⟩

#print axioms exact_capacity
end Erdos1159.Handoff
