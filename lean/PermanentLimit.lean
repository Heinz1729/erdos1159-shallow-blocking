import PermanentFull
import ColoredBudget

namespace Erdos1159.PermanentTask
open NibbleGain Finset Real Filter NibbleLimit Handoff Colored
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable def privateConstant : ℝ := 1/(3*exp 3)

private theorem fits (m q b p h s K : ℝ)
    (mp : 0<m) (bp : 0<b) (pp : 0<p) (kp : 0<K)
    (density : q≤m) (donors : q≤3*b) (ks : K*p*q=32*m)
    (hs : 8*h*q≤p*m) (ss : 256*s≤p^2*q) :
    K*h*q+K^2*s + m*(m+q)/b + K*m*(p/8) < K*p*m := by
  have km : K*h*q ≤ K*p*m/8 := by nlinarith only [mul_le_mul_of_nonneg_left hs kp.le]
  have kr : K^2*s ≤ K*p*m/8 := by
    nlinarith only [mul_le_mul_of_nonneg_left ss (sq_nonneg K),
      congrArg (fun v : ℝ => v*(K*p)) ks]
  have second : m*(m+q)/b ≤ K*p*m/4 := by
    apply (div_le_iff bp).mpr
    have d := mul_le_mul_of_nonneg_left density mp.le
    have v := mul_le_mul_of_nonneg_right donors (mul_nonneg (mul_nonneg kp.le pp.le) mp.le)
    nlinarith only [d,v,congrArg (fun x : ℝ => x*m) ks,sq_nonneg m]
  nlinarith only [km,kr,second,mul_pos (mul_pos kp pp) mp]

/-- Fixed constants work for every task family of size at least q, for all
    large q. Each private task has exactly one hit on the completed matching. -/
theorem many_private_centers :
    0<privateConstant ∧
    Tendsto (fun q : ℕ => (cap q:ℝ)/log q) atTop (𝓝 0) ∧
    ∀ᶠ q : ℕ in atTop, ∀ {L : Type*} [DecidableEq L] (T M : Finset L)
      (a : L → Perm q) (bad : Fin q → Fin q → Prop) (g : ℕ),
      8*g≤q → q≤T.card → M.card≤q^2 →
      (∀ x, (univ.filter (bad x)).card ≤ g) →
      (∀ y, (univ.filter (fun x => bad x y)).card ≤ g) →
      (∀ l∈T, ∀ x, ¬bad x (a l x)) →
      (∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) →
      ∃ f : Perm q, (∀ x, ¬bad x (f x)) ∧
        (∀ l∈M, (univ.filter (fun x => f x=a l x)).card<cap q) ∧
        ⌊privateConstant^2*q/256⌋₊ ≤
          (centers T a bad f ⌊privateConstant*T.card/(8*q)⌋₊).card := by
  classical
  have pp : 0<privateConstant := by unfold privateConstant; positivity
  refine ⟨pp,cap_sublog,?_⟩
  have cp (q : ℕ) : 0<donors 2 q := by unfold donors; omega
  have dom (q : ℕ) : q≤donors 2 q*4 := by unfold donors; omega
  have rare := rare_limit (fun q => q^2) (donors 2) 4 (by decide)
    (eventually_of_forall (fun _ => le_rfl)) (eventually_of_forall dom)
  have small := rare.eventually (gt_mem_nhds (show (0:ℝ)<privateConstant/8 by positivity))
  filter_upwards [small,uniform_budgets 2 (by decide),eventually_ge_atTop 32] with q tailQ widths large
  intro L _ T M a bad g history count mon row col clean unique
  let b := q/2
  let p := privateConstant
  let m := (T.card:ℝ)
  let K := 32*m/(p*q)
  let h := ⌊p*m/(8*q)⌋₊
  let s := ⌊p^2*q/256⌋₊
  have qpos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have mpos : 0<m := by dsimp only [m];exact_mod_cast (show 0<T.card by omega)
  have pro : 0<p := pp
  have bp : 1<b := by dsimp [b]; omega
  have br : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have kp : 0<K := by dsimp [K]; positivity
  have kpEq : K*p*q=32*m := by dsimp [K]; field_simp [pro.ne',qpos.ne']; ring
  have width := widths 0 g 0 M.card (by omega) mon (by omega) (by omega)
  have cpos : (0:ℝ)<donors 2 q := by exact_mod_cast cp q
  have msmall : (M.card:ℝ)≤(q^2:ℕ) := by exact_mod_cast mon
  have tlim : (M.card:ℝ)*(q.choose (cap q))≤(donors 2 q:ℝ)^(cap q)*(p/8) := by
    unfold penalty at tailQ
    have bound := (div_lt_iff (pow_pos cpos (cap q))).mp tailQ
    exact (mul_le_mul_of_nonneg_right msmall (Nat.cast_nonneg _)).trans (by linarith only [bound])
  have hlim : 8*(h:ℝ)*q≤p*m := by
    have z := Nat.floor_le (show 0≤p*m/(8*q) by positivity)
    dsimp only [h]
    have z' := (le_div_iff (show 0<8*(q:ℝ) by positivity)).mp z
    linarith only [z']
  have slim : 256*(s:ℝ)≤p^2*q := by
    dsimp only [s]
    have z := Nat.floor_le (show 0≤p^2*(q:ℝ)/256 by positivity)
    linarith only [z]
  have donorsB : (q:ℝ) ≤ 3*(b:ℝ) := by exact_mod_cast (show q≤3*b by dsimp [b];omega)
  have lim : p≤privateFloor q b := privateFloor_lower q b 3 (by omega) bp (by norm_num)
    (by have n : q≤3*(b-1) := by dsimp [b]; omega
        have r : (q:ℝ)≤3*((b-1:ℕ):ℝ) := by exact_mod_cast n
        simpa only [Nat.cast_sub bp.le,Nat.cast_one] using r)
  have num := fits m q b p h s K mpos br pro kp (by dsimp only [m]; exact_mod_cast count) donorsB kpEq hlim slim
  have endBudget := num.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lim kp.le) mpos.le)
  have z := shallow_private T M a bad g b (donors 2 q) (cap q) h s K (p/8)
    row col clean (card_pos.mp (by omega)) bp.le (by dsimp [b];omega) (cp q)
    (by omega) unique kp.le tlim endBudget
  exact z

#print axioms many_private_centers
end Erdos1159.PermanentTask
