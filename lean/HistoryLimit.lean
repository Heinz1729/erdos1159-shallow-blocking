import HistoryGeometry
import NibbleRatio
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos1159.HistoryLimit
open Filter Finset Real NibbleLimit NibbleAdaptive HistoryRepair
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def window (n d b : ℕ) := ((n:ℝ)^2 / ((n:ℝ)^2+b))^d
noncomputable def ratio (n d m k b c : ℕ) := window n d b/(1-penalty n m k c)

theorem window_limit (b d : ℕ → ℕ) (β frac : ℝ) (hb : 0<β)
    (B : Tendsto (fun n : ℕ => (b n:ℝ)/n) atTop (𝓝 β))
    (D : Tendsto (fun n : ℕ => (d n:ℝ)/n) atTop (𝓝 frac)) :
    Tendsto (fun n => window n (d n) (b n)) atTop (𝓝 (exp (-β*frac))) := by
  have h := (miss_limit b β hb B).rpow D (Or.inl (exp_pos _).ne')
  rw [← Real.exp_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  unfold miss window
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),mul_div_cancel' _ np.ne',Real.rpow_natCast]

/-- Two exact integer budgets, with both rounding errors in the favorable direction. -/
theorem rounded (n h m d b c k : ℕ) (np : 0<n) (cp : 0<c) (rare : penalty n m k c<1) :
    ∃ r s : ℕ, (h*(n^2)^d)*c^k < (r+1)*(n^2+b)^d*(c^k-m*n.choose k) ∧
      (r*(n^2)^d)*c^k < (s+1)*(n^2+b)^d*(c^k-m*n.choose k) ∧
      (r:ℝ) ≤ h*ratio n d m k b c ∧ (s:ℝ) ≤ h*(ratio n d m k b c)^2 := by
  let u := m*n.choose k
  let v := c^k
  let X := (n^2)^d*v
  let Y := (n^2+b)^d*(v-u)
  have less : u<v := by
    have h := (div_lt_iff (pow_pos (by exact_mod_cast cp : (0:ℝ)<c) k)).mp rare
    exact_mod_cast (by simpa using h : (m:ℝ)*(n.choose k:ℝ)<(c:ℝ)^k)
  have yp : 0<Y := Nat.mul_pos (Nat.pow_pos (by positivity)) (Nat.sub_pos_of_lt less)
  let r := h*X/Y
  let s := r*X/Y
  have step (h : ℕ) : (h*(n^2)^d)*v < (h*X/Y+1)*(n^2+b)^d*(v-u) := by
    simpa only [X,Y,Nat.mul_assoc] using
      fraction_budget X Y X Y h yp yp (Nat.le_of_eq (Nat.mul_comm _ _))
  refine ⟨r,s,step _,step _,?_⟩
  have first : r*Y ≤ h*X := Nat.div_mul_le_self _ _
  have second : s*Y ≤ r*X := Nat.div_mul_le_self _ _
  have total : s*Y^2 ≤ h*X^2 := by
    calc
      _ = (s*Y)*Y := by ring
      _ ≤ (r*X)*Y := Nat.mul_le_mul_right _ second
      _ = (r*Y)*X := by ring
      _ ≤ (h*X)*X := Nat.mul_le_mul_right _ first
      _ = _ := by ring
  have q : ratio n d m k b c=(X:ℝ)/Y := by
    have sub : ((v-u:ℕ):ℝ)=(v:ℝ)-u := Nat.cast_sub less.le
    simp only [X,Y,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,sub]
    unfold ratio window penalty
    dsimp [v,u]
    push_cast
    rw [div_pow]
    ring_nf
    field_simp <;> ring
  rw [q]
  have yp' : (0:ℝ)<Y := by exact_mod_cast yp
  constructor
  · rw [← mul_div_assoc,le_div_iff yp']
    exact_mod_cast first
  · rw [div_pow,← mul_div_assoc,le_div_iff (pow_pos yp' _)]
    exact_mod_cast total

theorem factors (g m d : ℕ → ℕ) (H : ℕ) (ρ : ℝ) (sparse : ρ<1/2)
    (history : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 ρ))
    (mon : ∀ᶠ n in atTop,m n≤H*n^2) (depth : Tendsto (fun n : ℕ => (d n:ℝ)/n) atTop (𝓝 1)) :
    let Q := fun n => ratio n (d n) (m n) (cap n) (choicesB (g n) n) (choicesC (g n) n)
    Tendsto Q atTop (𝓝 (exp (-(1-2*ρ)))) ∧
    Tendsto (fun n => Q n ^ 2) atTop (𝓝 (exp (-2*(1-2*ρ)))) := by
  let β := 1-2*ρ
  have bp : 0<β := by dsimp [β]; linarith
  obtain ⟨event,full⟩ := parameters g m H ρ sparse history mon
  have six : Tendsto (fun n : ℕ => (6:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have out : Tendsto (fun n : ℕ => ((2*g n+6:ℕ):ℝ)/n) atTop (𝓝 (2*ρ)) := by
    simpa [add_div,mul_div_assoc] using (history.const_mul 2).add six
  have bLim : Tendsto (fun n : ℕ => (choicesB (g n) n:ℝ)/n) atTop (𝓝 β) := by
    apply (tendsto_const_nhds.sub out).congr'
    filter_upwards [out.eventually (gt_mem_nhds (show 2*ρ<1 by linarith)),eventually_ge_atTop 1] with n h sz
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have sub : 2*g n+6≤n := by exact_mod_cast (by simpa using ((div_lt_iff np).mp h).le : ((2*g n+6:ℕ):ℝ)≤n)
    dsimp [choicesB]
    rw [Nat.cast_sub sub]
    field_simp
  have wl := window_limit (fun n => choicesB (g n) n) d β 1 bp bLim depth
  have ml := miss_limit (fun n => choicesB (g n) n) β bp bLim
  have corr := wl.div ml (exp_pos _).ne'
  simp only [mul_one,div_self (exp_pos _).ne'] at corr
  let Q := fun n => ratio n (d n) (m n) (cap n) (choicesB (g n) n) (choicesC (g n) n)
  have sq : Tendsto (fun n => Q n^2) atTop (𝓝 (exp (-2*(1-2*ρ)))) := by
    have h := full.mul (corr.pow 2)
    simp only [one_pow,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1,event] with n sz cert
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have pos : 0<miss n (choicesB (g n) n) := by unfold miss; positivity
    have den : 1-penalty n (m n) (cap n) (choicesC (g n) n) ≠ 0 := (sub_pos.mpr cert.2.2.1).ne'
    dsimp [Q,factor,ratio]
    field_simp [pos.ne',den] <;> ring
  refine ⟨?_,sq⟩
  have root := Real.continuous_sqrt.continuousAt.tendsto.comp sq
  have er : exp (-2*(1-2*ρ)) = (exp (-β))^2 := by rw [← Real.exp_nat_mul]; congr 1; dsimp [β]; push_cast; ring
  rw [er,Real.sqrt_sq (exp_pos _).le] at root
  apply root.congr'
  filter_upwards [event] with n cert
  have pos : 0≤Q n := div_nonneg (by unfold window; positivity) (sub_nonneg.mpr cert.2.2.1.le)
  exact Real.sqrt_sq pos

#print axioms factors

/-- When only a fixed proportion of the rows can be retained, each matching
    still saves a constant proportion governed by that exact depth. -/
theorem fractional_factors (g m d : ℕ → ℕ) (H : ℕ) (ρ θ : ℝ) (sparse : ρ<1/2)
    (history : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 ρ)) (mon : ∀ᶠ n in atTop,m n≤H*n^2)
    (depth : Tendsto (fun n : ℕ => (d n:ℝ)/n) atTop (𝓝 θ)) :
    let Q := fun n => ratio n (d n) (m n) (cap n) (choicesB (g n) n) (choicesC (g n) n)
    Tendsto Q atTop (𝓝 (exp (-(1-2*ρ)*θ))) ∧
    Tendsto (fun n => Q n ^ 2) atTop (𝓝 (exp (-2*(1-2*ρ)*θ))) := by
  let β := 1-2*ρ
  have pos : 0<β := by dsimp [β]; linarith
  have natLim : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [div_self (Nat.cast_ne_zero.mpr (by omega))]
  have full := (factors g m id H ρ sparse history mon natLim).1
  have six : Tendsto (fun n : ℕ => (6:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have out : Tendsto (fun n : ℕ => ((2*g n+6:ℕ):ℝ)/n) atTop (𝓝 (2*ρ)) := by
    simpa [add_div,mul_div_assoc] using (history.const_mul 2).add six
  have B : Tendsto (fun n : ℕ => (choicesB (g n) n:ℝ)/n) atTop (𝓝 β) := by
    apply (tendsto_const_nhds.sub out).congr'
    filter_upwards [out.eventually (gt_mem_nhds (show 2*ρ<1 by linarith)),eventually_ge_atTop 1] with n z hn
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have sub : 2*g n+6≤n := by exact_mod_cast (by simpa using ((div_lt_iff np).mp z).le : ((2*g n+6:ℕ):ℝ)≤n)
    dsimp [choicesB]
    rw [Nat.cast_sub sub]
    field_simp
  have wl := window_limit (fun n => choicesB (g n) n) d β θ pos B depth
  have ml := miss_limit (fun n => choicesB (g n) n) β pos B
  have mixed := full.mul (wl.div ml (exp_pos _).ne')
  have val : exp (-β)*(exp (-β*θ)/exp (-β))=exp (-β*θ) := by field_simp
  change Tendsto _ _ (𝓝 (exp (-β)*(exp (-β*θ)/exp (-β)))) at mixed
  rw [val] at mixed
  let Q := fun n => ratio n (d n) (m n) (cap n) (choicesB (g n) n) (choicesC (g n) n)
  have one : Tendsto Q atTop (𝓝 (exp (-β*θ))) := by
    apply mixed.congr'
    filter_upwards [eventually_ge_atTop 1,(parameters g m H ρ sparse history mon).1] with n hn cert
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have pp : 0<miss n (choicesB (g n) n) := by unfold miss; positivity
    have den : 1-penalty n (m n) (cap n) (choicesC (g n) n)≠0 := (sub_pos.mpr cert.2.2.1).ne'
    change (miss n _ / _)*(window n _ _/miss n _) = window n _ _ / _
    field_simp [pp.ne',den] <;> ring
  refine ⟨one,?_⟩
  have sq := one.pow 2
  convert sq using 1
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  dsimp [β]
  push_cast
  ring

#print axioms fractional_factors

open Configuration GeometryPair
open ProjectivePlane (order)
universe u v

/-- Uniform over all planes of each sufficiently large order, all frames and
    all histories of the displayed axis degree. Tasks may meet the history. -/
theorem arbitrary_plane (g t h : ℕ → ℕ) (ρ ε : ℝ)
    (sparse : ρ<1/2) (eps : 0<ε)
    (history : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 ρ))
    (thin : Tendsto (fun n : ℕ => (t n:ℝ)/n) atTop (𝓝 0))
    (threshold : ∀ᶠ n in atTop,2≤t n ∧ 0<h n)
    (few : Tendsto (fun n : ℕ => (allowance n (g n) (t n):ℝ)/h n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
      [Fintype P] [Fintype L], order P L=n → ∀ (F : Frame P L) (T : Finset (Across F))
      (bad : P → Prop), h n≤T.card →
      (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) → l ≠ F.horizon →
        (univ.filter (fun p : P => p ∈ l ∧ p ∉ F.horizon ∧ bad p)).card ≤ g n) →
      ∃ A B : Finset P, A.card=n ∧ B.card=n ∧ Disjoint A B ∧
        (∀ p ∈ A ∪ B, p ∉ F.horizon ∧ ¬bad p) ∧
        (∀ l : L, (A.filter (fun p => p ∈ l)).card < cap n ∧
          (B.filter (fun p => p ∈ l)).card < cap n) ∧
        (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) →
          (A.filter (fun p => p ∈ l)).card ≤ 1 ∧ (B.filter (fun p => p ∈ l)).card ≤ 1) ∧
        ((T.filter (fun l => ∀ p ∈ A ∪ B, p ∉ l.val)).card : ℝ) ≤
          T.card*(exp (-2*(1-2*ρ))+ε) := by
  classical
  let d := fun n => n-t n
  let m := fun n : ℕ => n^2-n
  have mon : ∀ᶠ n in atTop,m n≤1*n^2 := eventually_of_forall (fun n => by dsimp [m]; omega)
  have below : ∀ᶠ n in atTop,t n≤n := by
    filter_upwards [thin.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1] with n z np
    have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    exact_mod_cast (by simpa using ((div_lt_iff pos).mp z).le : (t n:ℝ)≤n)
  have D : Tendsto (fun n : ℕ => (d n:ℝ)/n) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1-(t n:ℝ)/n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub thin
    apply h.congr'
    filter_upwards [below,eventually_ge_atTop 1] with n z np
    dsimp [d]
    rw [Nat.cast_sub z]
    have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    field_simp
  have par := (parameters g m 1 ρ sparse history mon).1
  have lim := (factors g m d 1 ρ sparse history mon D).2
  have ep : 0<ε/2 := by linarith
  filter_upwards [par,lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ ep)),
    few.eventually (gt_mem_nhds ep),threshold,below,eventually_ge_atTop 1] with n room frac exc ht le np
  intro P L _ _ _ _ ord F T bad size axis
  let b := choicesB (g n) n
  let c := choicesC (g n) n
  obtain ⟨r,s,one,two,_,bound⟩ := rounded n T.card (m n) (d n) b c (cap n) (by omega) room.2.2.2 room.2.2.1
  obtain ⟨A,B,As,Bs,dis,clean,low,ax,_,rem⟩ :=
    HistoryGeometry.arbitrary_history F T bad (g n) (t n) (d n) b c (cap n) r s
      (by dsimp [cap]; omega) ht.1 (by rw [ord]; dsimp [d]; omega) axis
      (by rw [ord]; exact room.1) (by rw [ord]; exact room.2.1)
      (by simpa only [ord,m] using one) (by simpa only [ord,m] using two)
  rw [ord] at As Bs rem
  refine ⟨A,B,As,Bs,dis,clean,low,ax,?_⟩
  let miss := (T.filter (fun l => ∀ p ∈ A ∪ B, p ∉ l.val)).card
  have cert : (miss:ℝ) ≤ s+(allowance n (g n) (t n):ℝ) := by exact_mod_cast rem
  have hp : (0:ℝ)<h n := by exact_mod_cast ht.2
  have szreal : (h n:ℝ) ≤ T.card := by exact_mod_cast size
  have err := ((div_lt_iff hp).mp exc).le.trans (mul_le_mul_of_nonneg_left szreal ep.le)
  have main := bound.trans (mul_le_mul_of_nonneg_left frac.le (Nat.cast_nonneg T.card))
  change (miss:ℝ) ≤ _
  linarith

#print axioms arbitrary_plane

noncomputable def fourth (n : ℕ) := (n:ℝ) ^ (1/4 : ℝ)
noncomputable def thresholdValue (n : ℕ) := ⌈(fourth n)^3⌉₊+2

private theorem fourth_pow (n : ℕ) : fourth n^4=(n:ℝ) := by
  dsimp [fourth]
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- Explicit heavy-line cutoff for any family of at least n arbitrary tasks.
    Its exceptional fraction tends to zero whenever g=o(log n). -/
theorem power_cutoff (g : ℕ → ℕ) (lg : Tendsto (fun n : ℕ => (g n:ℝ)/log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (thresholdValue n:ℝ)/n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (allowance n (g n) (thresholdValue n):ℝ)/n) atTop (𝓝 0) := by
  have gsmall (a : ℝ) (ha : 0<a) :
      Tendsto (fun n : ℕ => (g n:ℝ)/(n:ℝ)^a) atTop (𝓝 0) := by
    have lim := ((isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have total := lg.mul lim
    simp only [zero_mul] at total
    apply total.congr'
    filter_upwards [eventually_ge_atTop 2] with n h
    have pos : 0<log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    dsimp
    field_simp [pos.ne']
  refine ⟨by simpa using gsmall 1 (by norm_num),?_,?_⟩
  · have jt : Tendsto fourth atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
      tendsto_natCast_atTop_atTop
    have major : Tendsto (fun n : ℕ => 1/fourth n + 3/(n:ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop jt).add
        ((tendsto_const_nhds (x:=(3:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    apply squeeze_zero' (eventually_of_forall (fun _ => by positivity)) _ major
    filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have jp : 0<fourth n := Real.rpow_pos_of_pos np _
    have vcap : (thresholdValue n:ℝ) ≤ fourth n^3+3 := by
      dsimp [thresholdValue]
      push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : 0≤fourth n^3)]
    calc
      _ ≤ (fourth n^3+3)/(n:ℝ) := div_le_div_of_nonneg_right vcap np.le
      _ = _ := by rw [← fourth_pow n]; field_simp <;> ring
  · have major := (gsmall (1/4) (by norm_num)).pow 2
    simp only [zero_pow (by decide : 2≠0)] at major
    apply squeeze_zero' (eventually_of_forall (fun _ => by positivity)) _ major
    filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have jp : 0<fourth n := Real.rpow_pos_of_pos np _
    let V := thresholdValue n
    let A := allowance n (g n) V
    have low : fourth n^3 ≤ (V-1:ℕ) := by
      rw [show V-1 = ⌈fourth n^3⌉₊+1 by dsimp [V,thresholdValue] <;> omega]
      push_cast
      linarith [Nat.le_ceil (fourth n^3)]
    have more : ((V-1:ℕ):ℝ)≤V := by exact_mod_cast Nat.sub_le V 1
    have natprod : A*(V*(V-1)) ≤ (n*g n)^2 := (Nat.div_mul_le_self _ _).trans (by
      rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have realprod : (A:ℝ)*((V:ℝ)*(V-1:ℕ)) ≤ ((n:ℝ)*g n)^2 := by exact_mod_cast natprod
    have weight := mul_le_mul (low.trans more) low (by positivity) (by positivity : (0:ℝ)≤V)
    have bound := (mul_le_mul_of_nonneg_left weight (Nat.cast_nonneg A)).trans realprod
    change (A:ℝ)/n ≤ ((g n:ℝ)/fourth n)^2
    calc
      _ ≤ ((n:ℝ)*g n)^2 / ((n:ℝ)*(fourth n^3*fourth n^3)) := by
        rw [div_le_div_iff np (by positivity)]
        calc
          _ = ((A:ℝ)*(fourth n^3*fourth n^3))*n := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right bound np.le
      _ = _ := by rw [← fourth_pow n]; field_simp <;> ring

#print axioms power_cutoff

/-- No heavy-line or depth hypothesis remains. Quantifies over every
    designated family of at least n lines, including histories touching it. -/
theorem sublog_plane (g : ℕ → ℕ) (ε : ℝ) (eps : 0<ε)
    (sparse : Tendsto (fun n : ℕ => (g n:ℝ)/log n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
      [Fintype P] [Fintype L], order P L=n → ∀ (F : Frame P L) (T : Finset (Across F))
      (bad : P → Prop), n≤T.card →
      (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) → l ≠ F.horizon →
        (univ.filter (fun p : P => p ∈ l ∧ p ∉ F.horizon ∧ bad p)).card ≤ g n) →
      ∃ A B : Finset P, A.card=n ∧ B.card=n ∧ Disjoint A B ∧
        (∀ p ∈ A ∪ B, p ∉ F.horizon ∧ ¬bad p) ∧
        (∀ l : L, (A.filter (fun p => p ∈ l)).card < cap n ∧
          (B.filter (fun p => p ∈ l)).card < cap n) ∧
        (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) →
          (A.filter (fun p => p ∈ l)).card ≤ 1 ∧ (B.filter (fun p => p ∈ l)).card ≤ 1) ∧
        ((T.filter (fun l => ∀ p ∈ A ∪ B, p ∉ l.val)).card : ℝ) ≤ T.card*(exp (-2)+ε) := by
  obtain ⟨density,thin,exc⟩ := power_cutoff g sparse
  have ht : ∀ᶠ n : ℕ in atTop,2 ≤thresholdValue n ∧ 0<n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ⟨by dsimp [thresholdValue]; omega,by omega⟩
  simpa only [mul_zero,sub_zero,mul_one,id_eq] using
    arbitrary_plane.{u,v} g thresholdValue id 0 ε (by norm_num) eps density thin ht exc

#print axioms sublog_plane
end Erdos1159.HistoryLimit
