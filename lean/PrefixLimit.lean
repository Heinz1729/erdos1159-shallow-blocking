import UniversalPrefix
import ColoredBudget

namespace Erdos1159.Handoff
open Filter Finset Real NibbleLimit NibbleAdaptive GridRepair
open scoped Topology
attribute [local instance] Classical.propDecidable
universe u

/-- A single shallow first layer works before any later task list is named.
    Coverage is uniform over every true-hole pool (including the empty one).
    For every post hoc task list whose actual misses have density at most
    rho<1/2, a fresh disjoint second layer finishes all its tasks. Both
    displayed peak bounds divided by log q tend to zero. -/
theorem universal_prefix_limit (g : ℕ → ℕ) (ρ η : ℝ)
    (nonneg : 0≤ρ) (rho : ρ<1/2) (eps : 0<η)
    (history : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 0)) :
    ∃ J : ℕ, Tendsto (fun q : ℕ => (cap q:ℝ)/log q) atTop (𝓝 0) ∧
      Tendsto (fun q : ℕ => ((witnessCap J q+cap q:ℕ):ℝ)/log q) atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, ∀ (L : Type u) [DecidableEq L] (H M : Finset L)
      (a : L → Equiv.Perm (Fin q)) (bad : Fin q → Fin q → Prop), M.card≤q^2 →
      (∀ t∈H, ∀ l∈M, t≠l → ∀ x y, a t x=a l x → a t y=a l y → x=y) →
      (∀ l∈H, ∀ x, ¬bad x (a l x)) →
      (∀ x, (univ.filter (bad x)).card≤g q) →
      (∀ y, (univ.filter (fun x => bad x y)).card≤g q) →
      ∃ f : Equiv.Perm (Fin q), (∀ x, ¬bad x (f x)) ∧
        (∀ l∈M, (hits f (a l)).card<cap q) ∧
        ((missed H a f).card:ℝ) ≤ H.card*(exp (-1)+η) ∧
        ∀ T⊆H, ((missed T a f).card:ℝ)≤ρ*q →
          ∃ j : Equiv.Perm (Fin q), (∀ x, ¬bad x (j x) ∧ f x≠j x) ∧
            (∀ l∈M, (hits j (a l)).card<witnessCap J q+cap q) ∧
            (∀ t∈T, ∃ x, f x=a t x ∨ j x=a t x) := by
  classical
  let gap := 1/2-ρ
  have gp : 0<gap := by dsimp [gap]; linarith
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/gap)
  have Jgap : 1≤(J:ℝ)*gap := ((div_lt_iff gp).mp hJ).le
  have jp : 0<J := by
    by_contra! hz
    have eq : J=0 := by omega
    norm_num [eq] at Jgap
  refine ⟨J,cap_sublog,completed_cap_sublog J,?_⟩
  let m := fun q : ℕ => q^2
  have mon : ∀ᶠ q in atTop, m q≤1*q^2 := eventually_of_forall (by simp [m])
  have depth : Tendsto (fun n : ℕ => (id n:ℝ)/n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have ne : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    simp [ne]
  have lim := (HistoryLimit.factors g m id 1 0 (by norm_num) history mon depth).1
  have fraction := lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ eps))
  have half : ∀ᶠ q : ℕ in atTop, ((2*(g q+1):ℕ):ℝ)≤q/2 := by
    have two : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have small : Tendsto (fun q : ℕ => ((2*(g q+1):ℕ):ℝ)/q) atTop (𝓝 0) := by
      simpa [Nat.mul_add,add_div,mul_div_assoc] using (history.const_mul 2).add two
    filter_upwards [small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      eventually_ge_atTop 1] with q sm sq
    have pos : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
    have b := (div_lt_iff pos).mp sm
    linarith
  filter_upwards [fraction,(parameters g m 1 0 (by norm_num) history mon).1,
    Colored.uniform_budgets J jp,half,eventually_ge_atTop 2] with q frac first budget historyHalf big
  intro L inst H M a bad monitor unique holes row col
  let r := ⌊ρ*q⌋₊
  have realR : (r:ℝ)≤ρ*q := Nat.floor_le (mul_nonneg nonneg (Nat.cast_nonneg _))
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have scaled (z : ℕ) (step : (z:ℝ)≤(1-gap)*q) : q≤J*(q-z) := by
    have zqR : (z:ℝ)≤q := le_trans step (by nlinarith only [mul_nonneg gp.le qp.le])
    have zq : z≤q := by exact_mod_cast zqR
    have diff : gap*q≤(q:ℝ)-z := by linarith
    have a' := mul_le_mul_of_nonneg_right Jgap qp.le
    have b' := mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg J)
    have out : (q:ℝ)≤J*((q:ℝ)-z) := by nlinarith only [a',b']
    exact_mod_cast (by simpa only [Nat.cast_mul,Nat.cast_sub zq] using out :
      (q:ℝ)≤(J*(q-z):ℕ))
  have width : q≤J*(q-2*r) := scaled _ (by
    dsimp [gap]
    push_cast
    nlinarith only [realR,mul_nonneg (sub_nonneg.mpr rho.le) qp.le])
  have full : q≤J*(q-(2*(g q+1)+r)) := scaled _ (by
    dsimp [gap]
    rw [Nat.cast_add]
    nlinarith only [realR,historyHalf])
  obtain ⟨rb,rbq,pot,hall,space,tail⟩ := budget r (g q) r M.card le_rfl monitor width full
  let c := choicesC (g q) q
  let b := choicesB (g q) q
  obtain ⟨u,_,one,_,loss,_⟩ := HistoryLimit.rounded q H.card (m q) q b c (cap q) (by omega)
    first.2.2.2 first.2.2.1
  have numer : H.card*(q^2)^q*c^(cap q) <
      (u+1)*(q^2+b)^q*(c^(cap q)-M.card*q.choose (cap q)) := by
    exact lt_of_lt_of_le one (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
      (Nat.mul_le_mul_right _ monitor) _))
  have usable (t) (ht : t∈H) : q≤(univ.filter (fun x => ¬bad x (a t x))).card := by
    simp [holes t ht]
  have reserve (t) (ht : t∈H) : (q-2*r)+2*r≤((graph (a t)).filter (fun z => ¬bad z.1 z.2)).card := by
    have all : (graph (a t)).filter (fun z => ¬bad z.1 z.2)=graph (a t) := by
      apply filter_true_of_mem
      intro z hz
      exact (mem_graph _ _).mp hz ▸ holes t ht z.1
    rwa [all,graph_card]
  obtain ⟨f,clean,low,sz,after⟩ := universal_prefix H M a bad (g q) q b c (cap q) u r (base q)
    (q-2*r) (witnessCap J q) (Colored.donors J q) (cap q)
    (by dsimp [base]; omega) rb unique usable reserve row col
    (by dsimp [b]; exact Nat.le_trans (by omega) first.1)
    (by dsimp [c]; exact Nat.le_trans (by omega) first.2.1)
    numer pot hall space tail
  have Qle : HistoryLimit.ratio q q (m q) (cap q) b c < exp (-1)+η := by
    simpa only [mul_zero,sub_zero,neg_one_mul,id_eq,b,c] using frac
  refine ⟨f,clean,low,?_,fun T sub rem => after T sub (Nat.le_floor rem)⟩
  have castSz : ((missed H a f).card:ℝ)≤u := by exact_mod_cast sz
  exact (castSz.trans loss).trans (mul_le_mul_of_nonneg_left Qle.le (Nat.cast_nonneg _))

#print axioms universal_prefix_limit
end Erdos1159.Handoff
