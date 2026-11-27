import PermanentLimit
import PermanentHistory

namespace Erdos1159.PermanentTask
open NibbleGain Finset Real Filter NibbleLimit Handoff Colored
open scoped BigOperators Topology
variable {q : ℕ} {L : Type*} [DecidableEq L]
attribute [local instance] Classical.propDecidable

private theorem history_row_bound (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop)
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
private theorem extract_history (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop)
    (W : Finset (Perm q)) (g b h s : ℕ) (K β : ℝ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (many : q≤T.card) (thin : 8*g≤q) (pos : 1≤b) (room : b+2*(g+1)+2≤q)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (nonempty : (legal bad).Nonempty) (kp : 0≤K) (Wsub : W⊆legal bad)
    (tail : (W.card:ℝ)≤β*(legal bad).card)
    (budget : K*h*q+K^2*s + (T.card:ℝ)*(T.card+q)/b + K*T.card*β
      < K*(privateFloor q b/2)*T.card) :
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
      have z := history_row_bound T a bad f h K kp
      dsimp only [v,Y,Z]
      linarith only [z,mul_le_mul_of_nonneg_left poor (sq_nonneg K)]
  have tot := sum_le_sum costs
  have cut : Ω.filter (fun f => f∈W)=W := by ext f; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨Wsub h,h⟩⟩
  simp only [←mul_sum,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,cut] at tot
  have low := first_mass_history T a bad g b row col pos room many thin unique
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

/-- A quantitatively shallow *full* matching with many private centers.
    All hypotheses after incidence and history are explicit numeric budgets. -/
private theorem shallow_history (T M : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop)
    (g b c k h s : ℕ) (K β : ℝ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (many : q≤T.card) (thin : 8*g≤q)
    (pos : 1≤b) (room : b+2*(g+1)+2≤q) (cp : 0<c) (space : c+k+2*g≤q+1)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (kp : 0≤K) (tail : (M.card:ℝ)*(q.choose k)≤(c:ℝ)^k*β)
    (budget : K*h*q+K^2*s + (T.card:ℝ)*(T.card+q)/b + K*T.card*β
      < K*(privateFloor q b/2)*T.card) :
    ∃ f : Perm q, (∀ x, ¬bad x (f x)) ∧
      (∀ l∈M, (univ.filter (fun x => f x=a l x)).card<k) ∧
      s≤(centers T a bad f h).card := by
  classical
  let W := (legal bad).filter (fun f => ∃ l∈M, k≤(univ.filter (fun x => f x=a l x)).card)
  have pc : (0:ℝ)<c := by exact_mod_cast cp
  have count := Permanent.full_tail bad M a g c k row col space
  have co : (c:ℝ)^k*(W.card:ℝ)≤(M.card:ℝ)*(q.choose k)*(legal bad).card := by
    exact_mod_cast count
  have prob : (W.card:ℝ) ≤ β*(legal bad).card := by
    apply (mul_le_mul_left (pow_pos pc k)).mp
    exact co.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right tail (Nat.cast_nonneg (legal bad).card : (0:ℝ)≤_))
  obtain ⟨j,_,ok,_⟩ := NibbleCompletion.shallow_completion univ (Equiv.refl (Fin q)) bad g 1 0 row col
    (fun x hx => (hx (mem_univ x)).elim) (by simpa using (show 2*g≤q by omega))
    (∅ : Finset (Fin q)) (fun _ x => x) (by simpa using (show 1+2*g≤q+1 by omega)) (by simp)
  have nonempty : (legal bad).Nonempty := ⟨j,mem_legal.mpr ok⟩
  obtain ⟨f,hf,good,win⟩ := extract_history T a bad W g b h s K β row col many thin pos room unique nonempty kp
    (filter_subset _ _) prob budget
  exact ⟨f,mem_legal.mp hf,fun l hl => lt_of_not_ge (fun large => good (mem_filter.mpr ⟨hf,l,hl,large⟩)),win⟩

noncomputable def historyConstant : ℝ := privateConstant/2

private theorem fit_history (m q b p h s K : ℝ)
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
theorem many_private_history_centers :
    0<historyConstant ∧
    Tendsto (fun q : ℕ => (cap q:ℝ)/log q) atTop (𝓝 0) ∧
    ∀ᶠ q : ℕ in atTop, ∀ {L : Type*} [DecidableEq L] (T M : Finset L)
      (a : L → Perm q) (bad : Fin q → Fin q → Prop) (g : ℕ),
      8*g≤q → q≤T.card → M.card≤q^2 →
      (∀ x, (univ.filter (bad x)).card ≤ g) →
      (∀ y, (univ.filter (fun x => bad x y)).card ≤ g) →
      (∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) →
      ∃ f : Perm q, (∀ x, ¬bad x (f x)) ∧
        (∀ l∈M, (univ.filter (fun x => f x=a l x)).card<cap q) ∧
        ⌊historyConstant^2*q/256⌋₊ ≤
          (centers T a bad f ⌊historyConstant*T.card/(8*q)⌋₊).card := by
  classical
  have pp : 0<historyConstant := by unfold historyConstant privateConstant; positivity
  refine ⟨pp,cap_sublog,?_⟩
  have cp (q : ℕ) : 0<donors 2 q := by unfold donors; omega
  have dom (q : ℕ) : q≤donors 2 q*4 := by unfold donors; omega
  have rare := rare_limit (fun q => q^2) (donors 2) 4 (by decide)
    (eventually_of_forall (fun _ => le_rfl)) (eventually_of_forall dom)
  have small := rare.eventually (gt_mem_nhds (show (0:ℝ)<historyConstant/8 by positivity))
  filter_upwards [small,uniform_budgets 2 (by decide),eventually_ge_atTop 32] with q tailQ widths large
  intro L _ T M a bad g history count mon row col unique
  let b := q/2
  let p := historyConstant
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
  have original : privateConstant≤privateFloor q b := privateFloor_lower q b 3 (by omega) bp (by norm_num)
    (by have n : q≤3*(b-1) := by dsimp [b]; omega
        have r : (q:ℝ)≤3*((b-1:ℕ):ℝ) := by exact_mod_cast n
        simpa only [Nat.cast_sub bp.le,Nat.cast_one] using r)
  have lim : p≤privateFloor q b/2 := by dsimp [p,historyConstant];linarith only [original]
  have num := fit_history m q b p h s K mpos br pro kp (by dsimp only [m]; exact_mod_cast count) donorsB kpEq hlim slim
  have endBudget := num.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lim kp.le) mpos.le)
  have z := shallow_history T M a bad g b (donors 2 q) (cap q) h s K (p/8)
    row col count history bp.le (by dsimp [b];omega) (cp q)
    (by omega) unique kp.le tlim endBudget
  exact z

#print axioms many_private_history_centers
end Erdos1159.PermanentTask
