import PermanentMoments

namespace Erdos1159.PermanentTask
open NibbleGain Finset
open scoped BigOperators
variable {q : ℕ} {L : Type*} [DecidableEq L]
attribute [local instance] Classical.propDecidable

noncomputable def privateFloor (q b : ℕ) : ℝ :=
  (b:ℝ)*((b:ℝ)-1)^q/((q:ℝ)*(b:ℝ)^q)

theorem first_mass (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop) (g b : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (clean : ∀ l∈T, ∀ x, ¬bad x (a l x)) (pos : 1≤b) (room : b+2*(g+1)+2≤q) :
    privateFloor q b * T.card * (legal bad).card ≤
      ∑ f∈legal bad, ∑ x, (owned T a bad f x:ℝ) := by
  classical
  have each (l) (hl : l∈T) : b*q*(b-1)^q*(legal bad).card ≤
      b^q*q^2*(∑ x, (privateAt bad (a l) x).card) := by
    simpa using private_mass bad (a l) g b row col (clean l hl) pos (by simpa using room)
  have all := sum_le_sum (s:=T) each
  simp only [sum_const,nsmul_eq_mul,←mul_sum,←mass_identity] at all
  have h : (T.card:ℝ)*((b:ℝ)*q*((b:ℝ)-1)^q*(legal bad).card) ≤
      (b:ℝ)^q*(q:ℝ)^2*(∑ f∈legal bad, ∑ x, (owned T a bad f x:ℝ)) := by
    rw [← Nat.cast_one,←Nat.cast_sub pos]
    exact_mod_cast all
  have qb : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have bp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  unfold privateFloor
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff (mul_pos qb (pow_pos bp _))]
  apply (le_of_mul_le_mul_left (a:=(q:ℝ)) _ qb)
  linarith only [h]

noncomputable def centers (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop)
    (f : Perm q) (h : ℕ) := univ.filter (fun x => h≤owned T a bad f x)

private theorem row_bound (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop)
    (f : Perm q) (h : ℕ) (K : ℝ) (kp : 0≤K) :
    K*(∑ x, (owned T a bad f x:ℝ)) ≤ K*h*q+K^2*(centers T a bad f h).card +
      ∑ x, (owned T a bad f x:ℝ)^2 := by
  classical
  have point (x : Fin q) : K*(owned T a bad f x:ℝ) ≤
      K*h+(if h≤owned T a bad f x then K^2 else 0)+(owned T a bad f x:ℝ)^2 := by
    by_cases hx : h≤owned T a bad f x
    · rw [if_pos hx]
      nlinarith only [sq_nonneg (K-(owned T a bad f x:ℝ)),sq_nonneg ((owned T a bad f x:ℝ)+K),
        sq_nonneg K,sq_nonneg (owned T a bad f x:ℝ),mul_nonneg kp (Nat.cast_nonneg h)]
    · rw [if_neg hx]
      have t : (owned T a bad f x:ℝ) ≤ h := by exact_mod_cast (le_of_not_ge hx)
      linarith only [mul_le_mul_of_nonneg_left t kp,sq_nonneg (owned T a bad f x:ℝ)]
  have z := sum_le_sum (s:=univ) (fun x _ => point x)
  simp only [←mul_sum,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at z
  unfold centers
  linarith only [z]

/-- A family W of excluded permutations may contain all overloads.  Every
    private task has exactly one witness in the *entire* second permutation. -/
theorem extract (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop)
    (W : Finset (Perm q)) (g b h s : ℕ) (K β : ℝ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (clean : ∀ l∈T, ∀ x, ¬bad x (a l x)) (pos : 1≤b) (room : b+2*(g+1)+2≤q)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (nonempty : (legal bad).Nonempty) (kp : 0≤K) (Wsub : W⊆legal bad)
    (tail : (W.card:ℝ)≤β*(legal bad).card)
    (budget : K*h*q+K^2*s + (T.card:ℝ)*(T.card+q)/b + K*T.card*β
      < K*privateFloor q b*T.card) :
    ∃ f∈legal bad, f∉W ∧ s≤(centers T a bad f h).card := by
  classical
  by_contra! fail
  let Ω := legal bad
  let Y (f : Perm q) := ∑ x, (owned T a bad f x:ℝ)
  let Z (f : Perm q) := ∑ x, (owned T a bad f x:ℝ)^2
  let v := K*h*q+K^2*s
  have vp : 0≤v := by dsimp [v]; positivity
  have costs (f : Perm q) (hf : f∈Ω) : K*Y f ≤ v+Z f+(if f∈W then K*T.card else 0) := by
    by_cases fw : f∈W
    · rw [if_pos fw]
      have all : Y f ≤ T.card := by
        dsimp [Y]
        exact_mod_cast total_owned_le T a bad f
      have nonneg : 0≤Z f := sum_nonneg (fun _ _ => sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left all kp,nonneg,vp]
    · rw [if_neg fw,add_zero]
      have poor : ((centers T a bad f h).card:ℝ)≤s := by exact_mod_cast (fail f hf fw).le
      have z := row_bound T a bad f h K kp
      dsimp only [v,Y,Z]
      linarith only [z,mul_le_mul_of_nonneg_left poor (sq_nonneg K)]
  have tot := sum_le_sum costs
  have cut : Ω.filter (fun f => f∈W)=W := by ext f; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨Wsub h,h⟩⟩
  simp only [←mul_sum,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,cut] at tot
  have low := first_mass T a bad g b row col clean pos room
  change _ ≤ ∑ f∈Ω,Y f at low
  have sec := square_mass T a bad g b row col (by omega) unique
  change (b:ℝ)*(∑ f∈Ω,Z f) ≤ (Ω.card:ℝ)*T.card*(T.card+q) at sec
  have bp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have zbound : (∑ f∈Ω,Z f) ≤ (Ω.card:ℝ)*((T.card:ℝ)*(T.card+q)/b) := by
    rw [←mul_div_assoc,le_div_iff bp]
    linarith only [sec]
  have positive : (0:ℝ)<Ω.card := by exact_mod_cast card_pos.mpr nonempty
  have crit := mul_lt_mul_of_pos_right budget positive
  change _ ≤ β*(Ω.card:ℝ) at tail
  linarith only [mul_le_mul_of_nonneg_left low kp,tot,zbound,
    mul_le_mul_of_nonneg_left tail (mul_nonneg kp (Nat.cast_nonneg T.card)),crit]

#print axioms first_mass
#print axioms extract
end Erdos1159.PermanentTask
