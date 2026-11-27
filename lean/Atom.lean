import Tilt
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
An elementary binomial concentration bound. Discrete summation by parts
computes the first two moments and bounds every atom from the same
binomial recurrence.
-/
namespace Erdos1159
open Finset
open scoped BigOperators

theorem binomialMass_nonneg (n k : ℕ) {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) :
    0 ≤ binomialMass n k p := by
  unfold binomialMass
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h _))
    (pow_nonneg (sub_nonneg.mpr h') _)

theorem sum_binomialMass (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n+1), binomialMass n k p = 1 := by
  calc
    _ = (p+(1-p))^n := by
      rw [add_pow]
      apply sum_congr rfl
      intro k _
      unfold binomialMass
      ring
    _ = _ := by simp

private noncomputable def flux (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  k * (1-p) * binomialMass n k p

private theorem next_flux (n k : ℕ) (p : ℝ) (hk : k ≤ n) :
    flux n p (k+1) = (n-k:ℝ) * p * binomialMass n k p := by
  by_cases he : k = n
  · subst k
    simp [flux,binomialMass]
  have hk' : n-(k+1)+1=n-k := by omega
  have hc : (n.choose (k+1):ℝ)*((k:ℝ)+1) = (n.choose k:ℝ)*((n:ℝ)-k) := by
    exact_mod_cast (Nat.choose_succ_right_eq n k) |>.trans (by rfl)
  unfold flux binomialMass
  push_cast
  rw [← hk', pow_succ (1-p), pow_succ p]
  linear_combination (1-p)^(n-(k+1))*(1-p)*p^k*p*hc

private theorem flux_step (n k : ℕ) (p : ℝ) (hk : k ≤ n) :
    ((k:ℝ)-n*p) * binomialMass n k p = flux n p k - flux n p (k+1) := by
  rw [next_flux n k p hk]
  unfold flux
  ring

private theorem flux_zero (n : ℕ) (p : ℝ) : flux n p 0 = 0 := by simp [flux]
private theorem flux_last (n : ℕ) (p : ℝ) : flux n p (n+1) = 0 := by
  simp [flux,binomialMass]

private theorem sum_central (n r : ℕ) (p : ℝ) (hr : r ≤ n+1) :
    ∑ k ∈ range r, ((k:ℝ)-n*p) * binomialMass n k p = -flux n p r := by
  induction r with
  | zero => simp [flux]
  | succ r ih =>
    rw [sum_range_succ, ih (by omega), flux_step n r p (by omega)]
    ring

private theorem discrete_partial_sum (F : ℕ → ℝ) (r : ℕ) :
    ∑ k ∈ range r, (k:ℝ)*(F k - F (k+1)) =
    (∑ k ∈ range r, F k) - F 0 + (1-(r:ℝ))*F r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    push_cast
    ring

private theorem binomial_first_moment (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n+1), (k:ℝ)*binomialMass n k p = n*p := by
  have h := sum_central n (n+1) p (le_refl _)
  simp_rw [sub_mul] at h
  rw [sum_sub_distrib, ← mul_sum, sum_binomialMass, flux_last] at h
  linarith

theorem binomial_second_central (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n+1), ((k:ℝ)-n*p)^2*binomialMass n k p = n*p*(1-p) := by
  have hsum := sum_central n (n+1) p (le_refl _)
  rw [flux_last, neg_zero] at hsum
  calc
    _ = ∑ k ∈ range (n+1), ((k:ℝ)*(flux n p k - flux n p (k+1))
        - n*p*(((k:ℝ)-n*p)*binomialMass n k p)) := by
      apply sum_congr rfl
      intro k hk
      rw [← flux_step _ _ _ (Nat.le_of_lt_succ (mem_range.mp hk))]
      ring
    _ = ∑ k ∈ range (n+1), flux n p k := by
      rw [sum_sub_distrib, ← mul_sum, hsum, discrete_partial_sum, flux_zero, flux_last]
      ring
    _ = (1-p)*(∑ k ∈ range (n+1), (k:ℝ)*binomialMass n k p) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      unfold flux
      ring
    _ = _ := by rw [binomial_first_moment]; ring

private theorem flux_le_half (n r : ℕ) (hr : r ≤ n+1) {p s : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hs : 0 < s) (hv : s^2 = n*p*(1-p)) :
    2 * flux n p r ≤ s := by
  let d := fun k : ℕ => (k:ℝ)-n*p
  let b := fun k => binomialMass n k p
  have hmean : ∑ k ∈ range (n+1), d k*b k = 0 := by
    simpa [d,b,flux_last] using sum_central n (n+1) p (le_refl _)
  have hmass : ∑ k ∈ range (n+1), b k = 1 := sum_binomialMass n p
  have hvar : ∑ k ∈ range (n+1), d k^2*b k = s^2 :=
    (binomial_second_central n p).trans hv.symm
  have hfull : ∑ k ∈ range (n+1), (d k-s)^2*b k = 2*s^2 := by
    calc
      _ = ∑ k ∈ range (n+1), (d k^2*b k - (2*s)*(d k*b k) + s^2*b k) := by
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib, ← mul_sum,← mul_sum,hmean,hmass,hvar]; ring
  have hb : ∀ k, 0 ≤ b k := fun k => binomialMass_nonneg n k hp hp'
  have hbound : 4*s*flux n p r ≤ 2*s^2 := by
    calc
      _ = ∑ k ∈ range r, ((-4*s)*(d k*b k)) := by
        rw [← mul_sum, show ∑ k ∈ range r, d k*b k = -flux n p r from sum_central n r p hr]
        ring
      _ ≤ ∑ k ∈ range r, (d k-s)^2*b k := by
        apply sum_le_sum
        intro k _
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hb k)
        nlinarith [sq_nonneg (d k+s)]
      _ ≤ ∑ k ∈ range (n+1), (d k-s)^2*b k :=
        sum_le_sum_of_subset_of_nonneg (range_subset.mpr hr)
          (fun k _ _ => mul_nonneg (sq_nonneg _) (hb k))
      _ = _ := hfull
  nlinarith [((mul_le_mul_left hs).mp
    (show s*(2*flux n p r) ≤ s*s by nlinarith [hbound]))]

/-- A binomial atom is at most one half times the inverse standard deviation.
The proof uses only the adjacent-mass recurrence and the variance identity. -/
theorem binomial_atom_le (n k : ℕ) (hk : k ≤ n) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hv : 0 < n*p*(1-p)) :
    binomialMass n k p ≤ 1/(2*Real.sqrt (n*p*(1-p))) := by
  let s := Real.sqrt (n*p*(1-p))
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  have hv' : s^2 = n*p*(1-p) := Real.sq_sqrt hv.le
  have h0 := binomialMass_nonneg n k hp hp'
  have hval : n*p*(1-p)*binomialMass n k p ≤ s/2 := by
    by_cases h : (k:ℝ) ≤ n*p
    · have hle : n*p*(1-p) ≤ ((n:ℝ)-k)*p := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) hp]
      have hf := flux_le_half n (k+1) (by omega) hp hp' hs hv'
      rw [next_flux _ _ _ hk] at hf
      linarith [mul_le_mul_of_nonneg_right hle h0]
    · have hle : n*p*(1-p) ≤ (k:ℝ)*(1-p) :=
        mul_le_mul_of_nonneg_right (le_of_not_ge h) (sub_nonneg.mpr hp')
      have hf := flux_le_half n k (by omega) hp hp' hs hv'
      unfold flux at hf
      linarith [mul_le_mul_of_nonneg_right hle h0]
  change _ ≤ 1/(2*s)
  apply (le_div_iff (by linarith : 0 < 2*s)).mpr
  apply (mul_le_mul_left hs).mp
  rw [← hv'] at hval
  nlinarith [hval]

#print axioms binomial_atom_le

theorem exp_one_bounds : (8:ℝ)/3 ≤ Real.exp 1 ∧ Real.exp 1 ≤ 11/4 := by
  have hlo := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 4
  have hhi := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [sum_range_succ,Nat.factorial] at hlo hhi ⊢
  constructor <;> linarith

/-- Uniform anti-concentration for the tilted line occupancies used in the proof.
The order of the underlying plane enters only through the two displayed
conditions on the Bernoulli parameter and the mean. -/
theorem tilted_binomial_atom (n k : ℕ) (hk : k ≤ n) (p L : ℝ) (hp : 0 ≤ p)
    (hsmall : p ≤ 1/8) (hL : 0 < L) (hmean : L ≤ 2*(n:ℝ)*p) :
    binomialMass n k (Real.exp 1*p/(1+(Real.exp 1-1)*p)) ≤ 1/Real.sqrt L := by
  let e := Real.exp 1
  let z := 1+(e-1)*p
  let a := e*p/z
  change binomialMass n k a ≤ _
  have he : 1 ≤ e := Real.one_le_exp (by norm_num)
  have he3 : e ≤ 3 := by linarith [exp_one_bounds.2,show e=Real.exp 1 from rfl]
  have hzp : 1 ≤ z := by dsimp [z]; linarith [mul_nonneg (sub_nonneg.mpr he) hp]
  have hzpos : 0 < z := by linarith
  have hze : z ≤ e := by
    dsimp [z]
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 1-p by linarith)]
  have hpa : p ≤ a := (le_div_iff hzpos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hze hp])
  have ha : a ≤ 1/2 := by
    apply (div_le_iff hzpos).mpr
    nlinarith [mul_le_mul_of_nonneg_right he3 hp]
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hh : L ≤ 4*((n:ℝ)*a*(1-a)) := by
    have h1 := mul_le_mul_of_nonneg_left hpa hn
    have h2 := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-a by linarith)
      (mul_nonneg hn (hp.trans hpa))
    linarith
  have vv : 0 < (n:ℝ)*a*(1-a) := by linarith
  have vs := Real.sq_sqrt vv.le
  have ls := Real.sq_sqrt hL.le
  have sr : Real.sqrt L ≤ 2*Real.sqrt ((n:ℝ)*a*(1-a)) := by
    nlinarith [Real.sqrt_nonneg L, Real.sqrt_nonneg ((n:ℝ)*a*(1-a))]
  exact (binomial_atom_le n k hk (hp.trans hpa) (by linarith) vv).trans
    ((div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hL) sr))

private theorem neg_exp_nat (j : ℕ) : Real.exp (-(j:ℝ)) = (Real.exp (-1))^j := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The finite exponentially damped first moment costs less than one,
uniformly in the truncation. -/
theorem sum_damped_excess_le_one (m : ℕ) :
    ∑ j ∈ range m, (j:ℝ)*Real.exp (-(j:ℝ)) ≤ 1 := by
  let r := Real.exp (-1)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hsmall : r ≤ 3/8 := by
    dsimp [r]
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff (Real.exp_pos _)]
    linarith [exp_one_bounds.1]
  let F := fun j : ℕ => ((j:ℝ)*(1-r)+r)*r^j
  have hstep (j : ℕ) :
      (1-r)^2*((j:ℝ)*r^j) = F j-F (j+1) := by
    dsimp [F]
    rw [pow_succ]
    push_cast
    ring
  have hm : 0 ≤ F m := by
    apply mul_nonneg _ (pow_nonneg hr _)
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg m) (by linarith)) hr
  have hh : (1-r)^2 * ∑ j ∈ range m, (j:ℝ)*r^j ≤ r := by
    rw [mul_sum]
    simp_rw [hstep]
    rw [sum_range_sub']
    simpa [F] using sub_le_self (F 0) hm
  have hden : r ≤ (1-r)^2 := by nlinarith [sq_nonneg (r-3/8)]
  simp_rw [neg_exp_nat]
  change (∑ j ∈ range m, (j:ℝ)*r^j) ≤ 1
  apply (mul_le_mul_left (pow_pos (show 0 < 1-r by linarith) 2)).mp
  simpa using hh.trans hden

#print axioms tilted_binomial_atom
#print axioms sum_damped_excess_le_one

theorem line_atom_majorant (n k t : ℕ) (hk : k ≤ n) (p L : ℝ) (hp : 0 ≤ p)
    (hsmall : p ≤ 1/8) (hL : 0 < L) (hlo : L ≤ 2*(n:ℝ)*p) (hhi : n*p ≤ L) :
    binomialMass n k p ≤
      Real.exp ((Real.exp 1-1)*L - t)/Real.sqrt L * Real.exp ((t:ℝ)-k) := by
  let r := Real.exp 1
  let z := 1+(r-1)*p
  let a := r*p/z
  have he : 0 ≤ r-1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have hz : 0 < z := by dsimp [z]; linarith [mul_nonneg he hp]
  have hZ : z^n ≤ Real.exp ((r-1)*L) := by
    calc
      z^n ≤ (Real.exp ((r-1)*p))^n := by
        apply pow_le_pow_left hz.le _ _
        dsimp [z]
        linarith [Real.add_one_le_exp ((r-1)*p)]
      _ = Real.exp ((n:ℝ)*((r-1)*p)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hhi he])
  have hat := binomial_tilt_at n k hk p r hz.ne'
  have hat' : Real.exp (k:ℝ) * binomialMass n k p = z^n * binomialMass n k a := by
    simpa [r, z, a, ←Real.exp_nat_mul] using hat
  apply (mul_le_mul_left (Real.exp_pos (k:ℝ))).mp
  rw [hat']
  calc
    _ ≤ Real.exp ((r-1)*L)*(1/Real.sqrt L) :=
      mul_le_mul hZ (tilted_binomial_atom n k hk p L hp hsmall hL hlo)
        (binomialMass_nonneg n k (div_nonneg (mul_nonneg (Real.exp_pos _).le hp) hz.le)
          ((div_le_iff hz).mpr (by dsimp [z]; nlinarith))) (Real.exp_pos _).le
    _ = _ := by
      dsimp [r]
      rw [div_eq_mul_inv,div_eq_mul_inv]
      rw [show Real.exp (k:ℝ) * (Real.exp ((Real.exp 1-1)*L-t) * (Real.sqrt L)⁻¹ *
        Real.exp ((t:ℝ)-k)) = (Real.exp ((Real.exp 1-1)*L-t)*Real.exp ((t:ℝ)-k)*
        Real.exp (k:ℝ)) * (Real.sqrt L)⁻¹ by ring]
      rw [←Real.exp_add, ←Real.exp_add]
      simp

/-- Reindex a nonnegative finite sum into a longer finite interval. -/
private theorem reindex_le (B : Finset ℕ) (g : ℕ → ℕ) (m : ℕ) (f : ℕ → ℝ)
    (hinj : Set.InjOn g (B:Set ℕ)) (hrange : ∀ j ∈ B, g j < m) (hf : ∀ i, 0 ≤ f i) :
    (∑ j ∈ B, f (g j)) ≤ ∑ i ∈ range m, f i := by
  rw [← sum_image hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hrange j hj)
  · exact fun i _ _ => hf i

/-- Transfer the pointwise tilted envelope to the natural-subtraction excess
appearing in a trimming probability. -/
theorem excess_of_envelope (n w t : ℕ) (b : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (henv : ∀ j ≤ n, b j ≤ A*Real.exp ((t:ℝ)-j)) :
    ∑ j ∈ range (n+1), ((j+w-t:ℕ):ℝ)*b j ≤ A*Real.exp w := by
  let B := (range (n+1)).filter (fun j => t < j+w)
  let g := fun j : ℕ => j+w-t
  have hmem {j} (hj : j ∈ B) : t < j+w := (mem_filter.mp hj).2
  have hjn {j} (hj : j ∈ B) : j ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  have hsum : (∑ j ∈ range (n+1), ((g j):ℝ)*b j) = ∑ j ∈ B, ((g j):ℝ)*b j := by
    symm
    refine sum_subset (filter_subset _ _) fun j hj hout => ?_
    have hh : j+w ≤ t := by
      by_contra! h
      exact hout (mem_filter.mpr ⟨hj,h⟩)
    simp [g, Nat.sub_eq_zero_of_le hh]
  change (∑ j ∈ range (n+1), ((g j):ℝ)*b j) ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ j ∈ B, A*Real.exp w * ((g j:ℝ)*Real.exp (-(g j:ℝ))) := by
      apply sum_le_sum
      intro j hj
      have hg : (g j:ℝ) = j+w-(t:ℝ) := by
        dsimp [g]
        rw [Nat.cast_sub (hmem hj).le, Nat.cast_add]
      have he : Real.exp ((t:ℝ)-j) = Real.exp (w:ℝ)*Real.exp (-(g j:ℝ)) := by
        rw [← Real.exp_add, hg]
        congr 1
        ring
      have h := mul_le_mul_of_nonneg_left (henv j (hjn hj)) (Nat.cast_nonneg (g j) : 0 ≤ (g j:ℝ))
      rw [he] at h
      exact h.trans_eq (by ring)
    _ = A*Real.exp w * (∑ j ∈ B, (g j:ℝ)*Real.exp (-(g j:ℝ))) := (mul_sum ..).symm
    _ ≤ _ := by
      have h1 := reindex_le B g (n+w+1) (fun i => (i:ℝ)*Real.exp (-(i:ℝ)))
        (by intro x hx y hy hxy; have := hmem hx; have := hmem hy; dsimp [g] at hxy; omega)
        (by intro j hj; have := hjn hj; dsimp [g]; omega)
        (fun i => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      simpa using mul_le_mul_of_nonneg_left (h1.trans (sum_damped_excess_le_one _))
        (mul_nonneg hA (Real.exp_pos _).le)

#print axioms line_atom_majorant
#print axioms excess_of_envelope

private theorem geom_bound (m : ℕ) {r c : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hc : 1 ≤ c*(1-r)) : (∑ j ∈ range m, r^j) ≤ c := by
  have hs (j : ℕ) : (1-r)*r^j = r^j-r^(j+1) := by rw [pow_succ]; ring
  have hh : (1-r)*(∑ j ∈ range m, r^j) = 1-r^m := by
    rw [mul_sum]
    simp_rw [hs]
    rw [sum_range_sub']
    simp
  apply (mul_le_mul_left (show 0 < 1-r by linarith)).mp
  rw [hh]
  linarith [pow_nonneg hr m]

/-- Sum of the strict upper tail of the exponentially tilted envelope. -/
theorem tail_of_envelope (n t : ℕ) (b : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (henv : ∀ j ≤ n, b j ≤ A*Real.exp ((t:ℝ)-j)) :
    ∑ j ∈ (range (n+1)).filter (fun j => t < j), b j ≤ (3/4)*A := by
  let B := (range (n+1)).filter (fun j => t < j)
  let g := fun j : ℕ => j-(t+1)
  let r := Real.exp (-1)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr' : r ≤ 3/8 := by
    dsimp [r]
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff (Real.exp_pos _)]
    linarith [exp_one_bounds.1]
  have hmem {j} (hj : j ∈ B) : t < j := (mem_filter.mp hj).2
  have hjn {j} (hj : j ∈ B) : j ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  change (∑ j ∈ B, b j) ≤ _
  calc
    _ ≤ ∑ j ∈ B, (A*r)*r^(g j) := by
      apply sum_le_sum
      intro j hj
      have ht : t+1 ≤ j := hmem hj
      have hg : (g j:ℝ) = (j:ℝ)-(t+1) := by dsimp [g]; rw [Nat.cast_sub ht]; push_cast; rfl
      have ee : Real.exp ((t:ℝ)-j) = r*r^(g j) := by
        change Real.exp _ = Real.exp (-1)*(Real.exp (-1))^_
        rw [←neg_exp_nat, ←Real.exp_add, hg]
        congr 1
        ring
      exact (henv j (hjn hj)).trans_eq (by rw [ee]; ring)
    _ = A*r*(∑ j ∈ B, r^(g j)) := (mul_sum ..).symm
    _ ≤ A*r*2 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hr)
      exact (reindex_le B g (n+1) (fun i => r^i)
        (by intro x hx y hy hxy; have := hmem hx; have := hmem hy; dsimp [g] at hxy; omega)
        (by intro j hj; have := hjn hj; dsimp [g]; omega) (pow_nonneg hr)).trans
        (geom_bound _ hr (by linarith) (by linarith))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hr' hA]

/-- Capping the exponent at the threshold produces a bounded repair potential. -/
theorem cap_of_envelope (n t : ℕ) (b : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (henv : ∀ j ≤ n, b j ≤ A*Real.exp ((t:ℝ)-j)) :
    ∑ j ∈ range (n+1), ((4:ℝ)^(min j t)/4^t)*b j ≤ 4*A := by
  let s := range (n+1)
  let B := s.filter (fun j => ¬t<j)
  let v := fun j : ℕ => ((4:ℝ)^(min j t)/4^t)*b j
  let g := fun j : ℕ => t-j
  let r := Real.exp 1 / 4
  have hr : 0 ≤ r := div_nonneg (Real.exp_pos _).le (by norm_num)
  have hr' : r ≤ 11/16 := by dsimp [r]; linarith [exp_one_bounds.2]
  have hjt {j} (hj : j ∈ B) : j ≤ t := le_of_not_gt (mem_filter.mp hj).2
  have hjn {j} (hj : j ∈ B) : j ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  have hlow : (∑ j ∈ B, v j) ≤ A*(16/5) := by
    calc
      _ ≤ ∑ j ∈ B, A*r^(g j) := by
        apply sum_le_sum
        intro j hj
        have ht := hjt hj
        have he : Real.exp ((t:ℝ)-j) = (Real.exp 1)^(g j) := by
          rw [←Real.exp_nat_mul, mul_one]
          dsimp [g]
          rw [Nat.cast_sub ht]
        have h4 : (4:ℝ)^t = 4^j *4^(g j) := by rw [←pow_add]; congr 1; dsimp [g]; omega
        dsimp [v]
        rw [min_eq_left ht]
        have h := mul_le_mul_of_nonneg_left (henv j (hjn hj))
          (show 0 ≤ (4:ℝ)^j/4^t by positivity)
        apply h.trans_eq
        rw [he,h4]
        dsimp [r]
        rw [div_pow]
        field_simp
        ring
      _ = A*(∑ j ∈ B, r^(g j)) := (mul_sum ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact (reindex_le B g (t+1) (fun i => r^i)
          (by intro x hx y hy hxy; have := hjt hx; have := hjt hy; dsimp [g] at hxy; omega)
          (by intro j _; dsimp [g]; omega) (pow_nonneg hr)).trans
          (geom_bound _ hr (by linarith) (by linarith))
  have hhigh : (∑ j ∈ s.filter (fun j => t<j), v j) ≤ (3/4)*A := by
    apply le_trans _ (tail_of_envelope n t b A hA henv)
    apply sum_le_sum
    intro j hj
    have ht : t ≤ j := (mem_filter.mp hj).2.le
    simp [v, min_eq_right ht]
  change (∑ j ∈ s, v j) ≤ _
  rw [←sum_filter_add_sum_filter_not s (fun j => t<j) v]
  change _ + (∑ j ∈ B, v j) ≤ _
  linarith

#print axioms tail_of_envelope
#print axioms cap_of_envelope

/-- All three estimates for a private or complete line in the random sample. -/
theorem binomial_line_estimates (n t : ℕ) (p L : ℝ) (hp : 0 ≤ p)
    (hsmall : p ≤ 1/8) (hL : 0 < L) (hlo : L ≤ 2*(n:ℝ)*p) (hhi : n*p ≤ L) :
    let A := Real.exp ((Real.exp 1-1)*L-t)/Real.sqrt L
    (∀ w : ℕ, (∑ j ∈ range (n+1), ((j+w-t:ℕ):ℝ)*binomialMass n j p) ≤ A*Real.exp w) ∧
    (∑ j ∈ (range (n+1)).filter (fun j => t < j), binomialMass n j p) ≤ A ∧
    (∑ j ∈ range (n+1), ((4:ℝ)^(min j t)/4^t)*binomialMass n j p) ≤ 4*A := by
  dsimp only
  let A := Real.exp ((Real.exp 1-1)*L-t)/Real.sqrt L
  have hA : 0 ≤ A := div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have h (j : ℕ) (hj : j ≤ n) : binomialMass n j p ≤ A*Real.exp ((t:ℝ)-j) :=
    line_atom_majorant _ _ _ hj _ _ hp hsmall hL hlo hhi
  refine ⟨fun w => excess_of_envelope n w t _ A hA h, ?_, cap_of_envelope _ _ _ A hA h⟩
  exact (tail_of_envelope n t _ A hA h).trans (by change _ ≤ A; linarith)

#print axioms binomial_line_estimates

end Erdos1159
