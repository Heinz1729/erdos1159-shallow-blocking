import SamplePlane

namespace Erdos1159.SampleReuse
open Finset Real Filter Configuration GeometryPair GeometryAdaptive HistoryGeometry NibbleAdaptive NibbleLimit Handoff
open ProjectivePlane (order)
open scoped Topology
attribute [local instance] Classical.propDecidable
universe u v

/-- The same error controls the unregistered fraction, the full-set peak
    divided by log q, and both e⁻¹ factors. -/
def PhysicalAccuracy (g h q : ℕ) (err : ℝ) : Prop :=
  ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
    [Fintype P] [Fintype L], order P L=q → ∀ (F : Frame P L) (H : Finset (Across F)) (bad : P → Prop),
    h≤H.card → (∀ l : L, (F.r∈l ∨ F.c∈l) → l≠F.horizon →
      (univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad p)).card≤g) →
    ∃ A C : Finset P, ∃ W : P → Finset (Across F),
      A.card=q ∧ C⊆A ∧ (1-err)*q≤C.card ∧
      (∀ p∈A, p∉F.horizon ∧ ¬bad p) ∧
      (∀ l : L, ((A.filter (fun p => p∈l)).card:ℝ)≤err*log q) ∧
      (∀ l : L, (F.r∈l ∨ F.c∈l) → (A.filter (fun p => p∈l)).card≤1) ∧
      (∀ p∈C, W p⊆H ∧ (∀ l∈W p, p∈l.val) ∧ (exp (-1)-err)*H.card≤(q:ℝ)*(W p).card) ∧
      (∀ p∈C, ∀ r∈C, p≠r → Disjoint (W p) (W r)) ∧
      ((H.filter (fun l => ∀ p∈C, p∉l.val)).card:ℝ)≤(exp (-1)+err)*H.card

private theorem accuracy (g h : ℕ → ℕ) (err : ℝ) (ep : 0<err) (e1 : err<1)
    (sparse : Tendsto (fun q : ℕ => (g q:ℝ)/q) atTop (𝓝 0))
    (rich : Tendsto (fun q : ℕ => (h q:ℝ)/q) atTop atTop) :
    ∀ᶠ q : ℕ in atTop, PhysicalAccuracy.{u,v} (g q) (h q) q err := by
  let t := 1-err/2
  have tp : 0<t := by dsimp [t];linarith
  have t1 : t<1 := by dsimp [t];linarith
  have left : 1-err<t := by dsimp [t];linarith
  have lower : exp (-1)-err<exp (-t) := by linarith only [ep,exp_le_exp.mpr (show -1≤ -t by linarith)]
  have upper : exp (-t)<exp (-1)+err := by
    have p := mul_le_mul_of_nonneg_right (add_one_le_exp (t-1)) (exp_pos (-t)).le
    rw [←exp_add,show t-1+ -t= -1 by ring] at p
    have mon := exp_le_one_iff.mpr (show -t≤0 by linarith)
    have cap := mul_le_mul_of_nonneg_left mon (sub_nonneg.mpr t1.le)
    dsimp only [t] at *
    nlinarith only [p,cap,ep]
  obtain ⟨D,caplim,_,ownership,residual,ev⟩ := physical_registered.{u,v} g h t tp t1 sparse rich
  have len : Tendsto (fun q : ℕ => (steps t q:ℝ)/q) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop tp.le).comp tendsto_natCast_atTop_atTop
  filter_upwards [ev,caplim.eventually (gt_mem_nhds ep),ownership.eventually (lt_mem_nhds lower),
    residual.eventually (gt_mem_nhds upper),len.eventually (lt_mem_nhds left),eventually_ge_atTop 2]
    with q run capped own miss length large
  intro P L _ _ _ _ ord F H bad many history
  obtain ⟨A,C,W,sz,sub,cnt,fresh,peak,ax,alloc,sep,res⟩ := run P L ord F H bad many history
  have qp : (1:ℝ)<q := by exact_mod_cast large
  have pos := lt_trans zero_lt_one qp
  refine ⟨A,C,W,sz,sub,?_,fresh,?_,ax,?_,sep,res.trans
    (mul_le_mul_of_nonneg_right miss.le (by positivity))⟩
  · rw [cnt]
    exact ((lt_div_iff pos).mp length).le
  · intro l
    have capBound := (div_lt_iff (log_pos qp)).mp capped
    exact (by exact_mod_cast (peak l).le : ((A.filter (fun p => p∈l)).card:ℝ)≤(witnessCap D q+cap q:ℕ)).trans capBound.le
  · intro p hp
    obtain ⟨inside,inc,gain⟩ := alloc p hp
    exact ⟨inside,inc,(mul_le_mul_of_nonneg_right own.le (by positivity)).trans gain⟩

private theorem diagonal (P : ℕ → ℕ → Prop) (each : ∀ j, ∀ᶠ q : ℕ in atTop, P q j) :
    ∃ f : ℕ→ℕ, Tendsto f atTop atTop ∧ ∀ᶠ q : ℕ in atTop, P q (f q) := by
  classical
  choose N spec using (fun j => eventually_atTop.mp (each j))
  let f q := Nat.findGreatest (fun j => N j≤q) q
  refine ⟨f,tendsto_atTop.mpr (fun j => ?_),?_⟩
  · filter_upwards [eventually_ge_atTop j,eventually_ge_atTop (N j)] with q jq hi
    exact Nat.le_findGreatest jq hi
  · filter_upwards [eventually_ge_atTop (N 0)] with q hi
    exact spec (f q) q (Nat.findGreatest_spec (P:=fun j => N j≤q) (Nat.zero_le q) hi)

/-- Uniform across planes: q−o(q) points each own at least (e⁻¹−o(1))|H|/q
    distinct tasks; at most (e⁻¹+o(1))|H| survive, with peak o(log q). -/
theorem physical_nearly_all (g h : ℕ → ℕ)
    (sparse : Tendsto (fun q : ℕ => (g q:ℝ)/q) atTop (𝓝 0))
    (rich : Tendsto (fun q : ℕ => (h q:ℝ)/q) atTop atTop) :
    ∃ err : ℕ→ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, 0<err q ∧ PhysicalAccuracy.{u,v} (g q) (h q) q (err q) := by
  let pad (j : ℕ) : ℝ := 1/((j:ℝ)+2)
  have pos j : 0<pad j := by dsimp [pad]; positivity
  have below j : pad j<1 := (div_lt_one (by positivity : 0<(j:ℝ)+2)).mpr (by linarith only [(show 0≤(j:ℝ) by positivity)])
  obtain ⟨f,top,allq⟩ := diagonal (fun q j => PhysicalAccuracy.{u,v} (g q) (h q) q (pad j))
    (fun j => accuracy g h (pad j) (pos j) (below j) sparse rich)
  have goes : Tendsto pad atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  refine ⟨pad ∘ f,goes.comp top,?_⟩
  filter_upwards [allq] with q cert
  exact ⟨pos _,cert⟩

#print axioms physical_nearly_all
end Erdos1159.SampleReuse
