import SampleBudget
import SampleOwnership

namespace Erdos1159.SampleReuse
open Finset Real Filter NibbleLimit Handoff Colored NibbleAdaptive GridRepair
open scoped Topology
attribute [local instance] Classical.propDecidable
universe u

/-- Starting with any actual superlinear residual family, a linear number
    of points of a fresh, shallow permutation carry disjoint, large bundles
    of *new* witnesses. The work left after registration (and therefore after
    the full permutation) is at most exp(-fracLen)+o(1) of its initial size. -/
theorem registered_limit (g h : ℕ → ℕ) (fracLen : ℝ) (lp : 0<fracLen) (l1 : fracLen<1)
    (sparse : Tendsto (fun q : ℕ => (g q:ℝ)/q) atTop (𝓝 0))
    (rich : Tendsto (fun q : ℕ => (h q:ℝ)/q) atTop atTop) :
    ∃ D : ℕ, Tendsto (fun q : ℕ => ((witnessCap D q+cap q:ℕ):ℝ)/log q) atTop (𝓝 0) ∧
      Tendsto (precision h) atTop (𝓝 0) ∧
      Tendsto (ownershipFactor fracLen h) atTop (𝓝 (exp (-fracLen))) ∧
      Tendsto (residualFactor fracLen h) atTop (𝓝 (exp (-fracLen))) ∧
      ∀ᶠ q : ℕ in atTop, ∀ (L : Type u) [Fintype L] [DecidableEq L] (a : L → Equiv.Perm (Fin q))
      (H : Finset L) (bad : Fin q→Fin q→Prop),
      Fintype.card L≤q^2 → h q≤H.card →
      (∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) →
      (∀ x, (univ.filter (bad x)).card≤g q) → (∀ y, (univ.filter (fun x => bad x y)).card≤g q) →
      ∃ S : Finset (Cell q), ∃ R : Finset L, ∃ f : Equiv.Perm (Fin q), ∃ W : Cell q → Finset L,
        S.card=steps fracLen q ∧ Trace a H (precision h q) S R ∧
        (∀ x, ¬bad x (f x)) ∧ (∀ z∈S, f z.1=z.2) ∧
        (∀ l, (hits f (a l)).card<witnessCap D q+cap q) ∧
        (∀ z∈S, W z⊆H \ R ∧ (∀ l∈W z, z∈graph (a l)) ∧
          ownershipFactor fracLen h q*H.card≤(q:ℝ)*(W z).card) ∧
        (∀ z∈S, ∀ v∈S, z≠v → Disjoint (W z) (W v)) ∧
        (R.card:ℝ)≤residualFactor fracLen h q*H.card ∧ missed H a f⊆R := by
  classical
  obtain ⟨J,Jp,prec,lim,sch⟩ := schedule g h fracLen lp l1 sparse rich
  let D := 8*J^2
  refine ⟨D,completed_cap_sublog D,prec,owner_limit h fracLen lp.le prec,lim,?_⟩
  have Dp : 0<(D:ℝ) := by dsimp [D];positivity
  have smallG := sparse.eventually (gt_mem_nhds (one_div_pos.mpr Dp))
  filter_upwards [sch,parameters J Jp,smallG,eventually_ge_atTop 1] with q tick pars gq qp0
  intro L _ _ a H bad num many unique row col
  have qp : (0:ℝ)<q := by exact_mod_cast qp0
  have gsmall : g q≤q/D+1 := by
    have z := (div_lt_div_iff qp Dp).mp gq
    have bound : g q*D≤q := by exact_mod_cast (by simpa using z.le : (g q:ℝ)*D≤q)
    exact ((Nat.le_div_iff_mul_le (by dsimp [D];positivity)).mpr bound).trans (Nat.le_succ _)
  let s := steps fracLen q
  let η := precision h q
  let δ := (1-fracLen)/2
  obtain ⟨ep,e1,bd,room,bern,counts⟩ := tick
  have dp : 0<δ := by dsimp [δ]; linarith
  have count : ((8*J^2:ℕ):ℝ)*q≤η^2*δ*H.card := counts.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast many) (mul_nonneg (sq_nonneg _) dp.le))
  obtain ⟨hq,bp,wp,space,mass,peak,hall,fillRoom,tail⟩ :=
    pars s (g q) (Fintype.card L) H.card η δ num gsmall ep e1 dp bd room bern count
  obtain ⟨S,R,f,W,sz,trace,_,good,fix,low,owners,sep,lower,upper,miss⟩ :=
    completed a H bad η s _ _ _ _ (g q) _ _ hq ep e1 bp wp unique space mass peak row col hall fillRoom tail
  refine ⟨S,R,f,W,sz,trace,good,fix,low,?_,sep,?_,miss⟩
  · intro z hz
    obtain ⟨sub,inc,own⟩ := owners z hz
    have r := mul_le_mul_of_nonneg_right (owner_floor q s η hq ep e1) (show 0≤(H.card:ℝ) by positivity)
    refine ⟨sub,inc,?_⟩
    unfold ownershipFactor
    exact (mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left (r.trans lower) (sub_nonneg.mpr e1.le)).trans own)
  · exact upper.trans (mul_le_mul_of_nonneg_right (factor_bound q s η hq ep) (by positivity))

#print axioms registered_limit
end Erdos1159.SampleReuse
