import NibbleLimit

namespace Erdos1159.NibbleRatio
open Finset Erdos1159.NibbleAdaptive Erdos1159.NibbleCompletion Erdos1159.NibbleLimit
attribute [local instance] Classical.propDecidable
variable {P I L : Type*} [Fintype P] [DecidableEq P]

/-- The real factor describes the actual simultaneous task remainder.
    The underlying pair is extracted by integer counting, including rounding. -/
theorem adaptive_ratio (T : Finset L) (a : L → Equiv.Perm P) (bad : P → P → Prop)
    (usable : ∀ l ∈ T, ∀ x, ¬bad x (a l x)) (M : Finset I) (m : I → P → P)
    (g b c k : ℕ) (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room₁ : b+2*(g+2)+2 ≤ Fintype.card P)
    (room₂ : c+k+2*(g+1) ≤ Fintype.card P+1)
    (rare : penalty (Fintype.card P) M.card k c < 1) (cp : 0<c) :
    ∃ f j : Equiv.Perm P, (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
      (∀ i ∈ M,(hits f (m i)).card < k ∧ (hits j (m i)).card < k) ∧
      ((T.filter (fun l => ∀ x, f x≠a l x ∧ j x≠a l x)).card : ℝ) ≤
        T.card*(factor (Fintype.card P) M.card k b c)^2 := by
  classical
  let n := Fintype.card P
  let u := M.card*n.choose k
  let v := c^k
  let X := (n^2)^n*v
  let Y := (n^2+b)^n*(v-u)
  have np : 0<n := by dsimp [n]; omega
  have vp : 0<v := Nat.pow_pos cp
  have less : u<v := by
    have vp' : (0:ℝ)<(c:ℝ)^k := pow_pos (by exact_mod_cast cp) _
    have h := (div_lt_iff vp').mp rare
    exact_mod_cast (by simpa using h : (M.card:ℝ)*(n.choose k:ℝ)<(c:ℝ)^k)
  have yp : 0<Y := Nat.mul_pos (Nat.pow_pos (by positivity)) (Nat.sub_pos_of_lt less)
  let r := T.card*X/Y
  let s := r*X/Y
  have step (h : ℕ) : (h*(n^2)^n)*v < (h*X/Y+1)*(n^2+b)^n*(v-u) := by
    simpa only [X,Y,Nat.mul_assoc] using
      fraction_budget X Y X Y h yp yp (Nat.le_of_eq (Nat.mul_comm _ _))
  obtain ⟨f,j,clean,low,_,rem⟩ := adaptive_pair T a bad usable M m g b c k r s row col
    room₁ room₂ (step _) (step _)
  refine ⟨f,j,clean,low,?_⟩
  have first : r*Y ≤ T.card*X := Nat.div_mul_le_self _ _
  have second : s*Y ≤ r*X := Nat.div_mul_le_self _ _
  have total : s*Y^2 ≤ T.card*X^2 := by
    calc
      _ = (s*Y)*Y := by ring
      _ ≤ (r*X)*Y := Nat.mul_le_mul_right _ second
      _ = (r*Y)*X := by ring
      _ ≤ (T.card*X)*X := Nat.mul_le_mul_right _ first
      _ = _ := by ring
  have q : factor n M.card k b c=(X:ℝ)/Y := by
    have sub : ((v-u:ℕ):ℝ)=(v:ℝ)-u := Nat.cast_sub less.le
    simp only [X,Y,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,sub]
    unfold factor miss penalty
    dsimp [v,u]
    push_cast
    rw [div_pow]
    ring_nf
    field_simp
    <;> ring
  rw [q]
  have yreal : (0:ℝ)<Y := by exact_mod_cast yp
  rw [div_pow,← mul_div_assoc,le_div_iff (pow_pos yreal _)]
  exact_mod_cast (Nat.mul_le_mul_right (Y^2) rem).trans total

#print axioms adaptive_ratio

open Filter
open scoped Topology

/-- Along any history-density sequence below one half, with arbitrary monitors
    and target permutations at each n. Relabel the rows and columns by Fin n.
    All choices are uniform over the actual target family at that order. -/
theorem asymptotic_exchange (g counts : ℕ → ℕ) (H : ℕ) (ρ ε : ℝ) (sparse : ρ<1/2) (eps : 0<ε)
    (history : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 ρ))
    (mon : ∀ᶠ n in atTop,counts n≤H*n^2) :
    ∀ᶠ n in atTop, ∀ (T : Finset L) (a : L → Equiv.Perm (Fin n))
      (bad : Fin n → Fin n → Prop) (M : Finset I) (m : I → Fin n → Fin n),
      M.card=counts n → (∀ l ∈ T, ∀ x, ¬bad x (a l x)) →
      (∀ x, (univ.filter (bad x)).card ≤ g n) →
      (∀ y, (univ.filter (fun x => bad x y)).card ≤ g n) →
      ∃ f j : Equiv.Perm (Fin n), (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
        (∀ i ∈ M,(hits f (m i)).card < cap n ∧ (hits j (m i)).card < cap n) ∧
        ((T.filter (fun l => ∀ x, f x≠a l x ∧ j x≠a l x)).card : ℝ) ≤
          T.card*(Real.exp (-2*(1-2*ρ))+ε) := by
  classical
  obtain ⟨room,lim⟩ := parameters g counts H ρ sparse history mon
  filter_upwards [room,lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ eps))] with n cert frac
  intro T a bad M m hM usable row col
  obtain ⟨r₁,r₂,rare,cp⟩ := cert
  obtain ⟨f,j,clean,low,bound⟩ := adaptive_ratio T a bad usable M m (g n) (choicesB (g n) n)
    (choicesC (g n) n) (cap n) row col (by simpa using r₁) (by simpa using r₂)
    (by simpa only [Fintype.card_fin,hM] using rare) cp
  rw [Fintype.card_fin,hM] at bound
  exact ⟨f,j,clean,low,bound.trans (mul_le_mul_of_nonneg_left frac.le (Nat.cast_nonneg _))⟩

#print axioms asymptotic_exchange
end Erdos1159.NibbleRatio
