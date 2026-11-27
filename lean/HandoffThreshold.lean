import HandoffLimit

namespace Erdos1159.Handoff
open Filter Real Finset Configuration GeometryPair NibbleLimit HistoryLimit
open ProjectivePlane (order)
open scoped Topology
universe u v
attribute [local instance] Classical.propDecidable

/-- The weighted hard/soft threshold, directly on physical planes and for
    all sufficiently large orders. The two final caps are both sublogarithmic.
    No finite switching or potential certificates are required as inputs. -/
theorem threshold_plane (g : ℕ → ℕ) (D : ℕ) (H : ℝ)
    (slack : H*exp (-1)<1)
    (historySmall : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
      [Fintype P] [Fintype L], order P L=n → ∀ (F : Frame P L) (T O : Finset (Across F))
      (bad : P → Prop) (r s : ℕ), 2*r<n → r≤D*(n-2*r) →
      (((s+1)*T.card+(r+1)*O.card:ℕ):ℝ) ≤ H*((r+1)*(s+1):ℕ) →
      (∀ l∈T∪O, ∀ p : P, p∉F.horizon → p∈l.val → ¬bad p) →
      (∀ l : L, (F.r∈l ∨ F.c∈l) → l≠F.horizon →
        (univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad p)).card ≤ g n) →
      ∃ A B : Finset P, A.card=n ∧ B.card=n ∧ Disjoint A B ∧
        (∀ p∈A∪B, p∉F.horizon ∧ ¬bad p) ∧
        (∀ l : L, (A.filter (fun p => p∈l)).card<cap n ∧
          (B.filter (fun p => p∈l)).card<witnessCap D n+cap n) ∧
        (∀ l : L, (F.r∈l ∨ F.c∈l) → (A.filter (fun p => p∈l)).card≤1 ∧
          (B.filter (fun p => p∈l)).card≤1) ∧
        (∀ t∈T, ∃ p∈A∪B, p∈t.val) ∧
        (O.filter (fun l => ∀ p∈A∪B, p∉l.val)).card≤s := by
  classical
  let m := fun n : ℕ => n^2-n
  let b := fun n : ℕ => choicesB (g n) n
  let c := fun n : ℕ => choicesC (g n) n
  let c₂ := fun n : ℕ => n/4+1
  let Q := fun n : ℕ => ratio n n (m n) (cap n) (b n) (c n)
  have mon : ∀ᶠ n in atTop, m n≤1*n^2 := eventually_of_forall (fun n => by dsimp [m]; omega)
  have full : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [Nat.ne_of_gt (show n>0 by omega)]
  have fLim : Tendsto Q atTop (𝓝 (exp (-1))) := by
    simpa [Q,b,c] using (factors g m id 1 0 (by norm_num) historySmall mon full).1
  have smallQ := (fLim.const_mul H).eventually (gt_mem_nhds slack)
  have prm := (parameters g m 1 0 (by norm_num) historySmall mon).1
  have rare := rare_limit m c₂ 4 (by decide) (eventually_of_forall (fun n => Nat.sub_le _ _))
    (eventually_of_forall (fun n => by dsimp [c₂]; omega))
  have logn : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have capn : Tendsto (fun n : ℕ => (cap n:ℝ)/n) atTop (𝓝 0) := by
    have h := cap_sublog.mul logn
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have ln := Real.log_pos (by exact_mod_cast (show 1<n by omega) : 1<(n:ℝ))
    field_simp [ln.ne']
  have cn : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have finalLoad : Tendsto (fun n : ℕ => ((cap n+2*(g n+1):ℕ):ℝ)/n) atTop (𝓝 0) := by
    simpa [add_div,mul_add,mul_div_assoc,add_assoc] using (capn.add (historySmall.const_mul 2)).add cn
  filter_upwards [prm,smallQ,rare.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    finalLoad.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),eventually_ge_atTop 2]
    with n par fq rare₂ loads hn
  intro P L _ _ _ _ ord F T O bad r s rt rb wt untouched history
  let t := (s+1)*T.card+(r+1)*O.card
  let h := (r+1)*(s+1)
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have smallK : 4*(cap n+2*(g n+1)) ≤ n := by
    have z := (div_lt_iff np).mp loads
    exact_mod_cast (by linarith : (4:ℝ)*(cap n+2*(g n+1):ℕ) ≤ n)
  have rareN : m n*n.choose (cap n) < (c₂ n)^(cap n) := by
    have cp : 0<(c₂ n:ℝ) := by dsimp [c₂]; positivity
    unfold penalty at rare₂
    exact_mod_cast (by simpa using (div_lt_iff (pow_pos cp _)).mp rare₂ :
      (m n:ℝ)*(n.choose (cap n):ℝ)<(c₂ n:ℝ)^(cap n))
  obtain ⟨u,_,budget,_,bound,_⟩ := rounded n t (m n) n (b n) (c n) (cap n)
    (by omega) par.2.2.2 par.2.2.1
  have Qpos : 0≤Q n := div_nonneg (by unfold window; positivity) (sub_pos.mpr par.2.2.1).le
  have hp : 0<(h:ℝ) := by dsimp [h]; positivity
  have less : u<h := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    calc
      (u:ℝ) ≤ (t:ℝ)*Q n := bound
      _ ≤ (H*(h:ℝ))*Q n := mul_le_mul_of_nonneg_right wt Qpos
      _ = (H*Q n)*(h:ℝ) := by ring
      _ < 1*(h:ℝ) := mul_lt_mul_of_pos_right fq hp
      _ = _ := one_mul _
  have main := plane_handoff F T O bad (g n) (b n) (c n) (cap n) r s (base n)
    (n-2*r) (witnessCap D n) (c₂ n) (cap n)
    (by dsimp [base]; omega) (by omega) (by dsimp [cap]; omega) (by dsimp [cap]; omega)
    untouched history (by rw [ord]; have := par.1; dsimp [b]; omega)
    (by rw [ord]; have := par.2.1; dsimp [c]; omega) (by rw [ord]; omega)
    (by
      change _ < _
      rw [ord]
      exact budget.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show u+1≤h by omega))))
    (fun i hi => by rw [ord]; exact witness_budget n i _ D _ hn (by omega) (hi.trans rb) (Nat.sub_le _ _))
    (by rw [ord]; omega) (by rw [ord]; dsimp [c₂]; omega) (by simpa only [ord,m] using rareN)
  simpa only [ord] using main

#print axioms threshold_plane
end Erdos1159.Handoff
