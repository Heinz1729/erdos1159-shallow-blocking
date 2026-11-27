import Estimates
import Tilt

namespace Erdos1159
open Finset
open scoped BigOperators

variable {P I : Type*} [DecidableEq P] [DecidableEq I]

noncomputable def trial (U : Finset P) (p : ℝ) (f : Finset P → ℝ) : ℝ :=
  ∑ A ∈ U.powerset, sampleWeight U A (fun _ => p) * f A

theorem trial_congr {U : Finset P} {p : ℝ} {f g : Finset P → ℝ}
    (h : ∀ A ⊆ U, f A = g A) : trial U p f = trial U p g := by
  exact sum_congr rfl fun A hA => congrArg (_ * ·) (h A (mem_powerset.mp hA))

theorem trial_mono {U : Finset P} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g : Finset P → ℝ} (h : ∀ A ⊆ U, f A ≤ g A) : trial U p f ≤ trial U p g := by
  exact sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (h A (mem_powerset.mp hA))
    (sampleWeight_nonneg _ _ _ (fun _ => hp) (fun _ => hp'))

@[simp] theorem trial_const (U : Finset P) (p c : ℝ) : trial U p (fun _ => c) = c := by
  unfold trial
  rw [← sum_mul, sampling_total_weight, one_mul]

theorem trial_mul_const (U : Finset P) (p c : ℝ) (f : Finset P → ℝ) :
    trial U p (fun A => f A * c) = trial U p f * c := by
  simp only [trial, sum_mul, mul_assoc]

theorem trial_const_mul (U : Finset P) (p c : ℝ) (f : Finset P → ℝ) :
    trial U p (fun A => c * f A) = c * trial U p f := by
  simpa only [mul_comm c] using trial_mul_const U p c f

theorem trial_binomial (U : Finset P) (p : ℝ) (f : ℕ → ℝ) :
    trial U p (fun A => f A.card) =
    ∑ j ∈ range (U.card+1), binomialMass U.card j p * f j := by
  unfold trial
  rw [sum_powerset]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ _A ∈ powersetCard j U, p^j*(1-p)^(U.card-j)*f j := by
      apply sum_congr rfl
      intro A hA
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
      simp [sampleWeight, card_sdiff hs, hc]
    _ = _ := by simp [binomialMass, nsmul_eq_mul]; ring

private theorem split_back {U V A B : Finset P} (hd : Disjoint U V)
    (ha : A ⊆ U) (hb : B ⊆ V) : (A ∪ B) ∩ U = A ∧ (A ∪ B) ∩ V = B := by
  constructor
  · ext x
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨hx,hu⟩ => hx.elim id (fun hx => False.elim (disjoint_left.mp hd hu (hb hx))),
      fun hx => ⟨Or.inl hx,ha hx⟩⟩
  · ext x
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨hx,hv⟩ => hx.elim (fun hx => False.elim (disjoint_left.mp hd (ha hx) hv)) id,
      fun hx => ⟨Or.inr hx,hb hx⟩⟩

theorem trial_split (U V : Finset P) (hd : Disjoint U V) (p : ℝ) (f : Finset P → ℝ) :
    trial (U ∪ V) p f = trial U p (fun A => trial V p (fun B => f (A ∪ B))) := by
  unfold trial
  simp_rw [mul_sum]
  rw [← sum_product']
  symm
  apply sum_nbij' (fun ab : Finset P × Finset P => ab.1 ∪ ab.2)
    (fun S : Finset P => (S ∩ U, S ∩ V))
  · intro ab hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha) (mem_powerset.mp hb))
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr (inter_subset_right _ _),
      mem_powerset.mpr (inter_subset_right _ _)⟩
  · rintro ⟨A,B⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨h1,h2⟩ := split_back hd (mem_powerset.mp ha) (mem_powerset.mp hb)
    exact Prod.ext h1 h2
  · intro S hS
    exact (inter_union_distrib_left ..).symm.trans (inter_eq_left.mpr (mem_powerset.mp hS))
  · rintro ⟨A,B⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have ha' := mem_powerset.mp ha
    have hb' := mem_powerset.mp hb
    have he : (U ∪ V) \ (A ∪ B) = (U \ A) ∪ (V \ B) := by
      ext x
      simp only [mem_sdiff, mem_union]
      have h : x ∈ U → x ∈ V → False := fun h1 h2 => disjoint_left.mp hd h1 h2
      have h1 : x ∈ A → x ∈ U := fun hx => ha' hx
      have h2 : x ∈ B → x ∈ V := fun hx => hb' hx
      tauto
    have hd' := hd.mono ha' hb'
    have hd'' := hd.mono (sdiff_subset U A) (sdiff_subset V B)
    simp only [sampleWeight, he, prod_union hd', prod_union hd'', Prod.fst, Prod.snd]
    ring

theorem trial_restrict {U V : Finset P} (h : V ⊆ U) (p : ℝ) (f : Finset P → ℝ) :
    trial U p (fun A => f (A ∩ V)) = trial V p f := by
  let R := U \ V
  have hd : Disjoint V R := disjoint_sdiff
  conv_lhs => rw [← union_sdiff_of_subset h, trial_split V R hd]
  apply trial_congr
  intro A ha
  calc
    _ = trial R p (fun _ => f A) := by
      apply trial_congr
      intro B hb
      rw [(split_back hd ha hb).1]
    _ = _ := trial_const .. 

/-- Independence for arbitrary observables on disjoint blocks of a Bernoulli sample. -/
theorem trial_disjoint_product (U : Finset P) (D : I → Finset P) (T : Finset I)
    (sub : ∀ i ∈ T, D i ⊆ U)
    (disj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (D i) (D j))
    (p : ℝ) (f : I → Finset P → ℝ) :
    trial U p (fun A => ∏ i ∈ T, f i (A ∩ D i)) = ∏ i ∈ T, trial (D i) p (f i) := by
  classical
  induction T using Finset.induction_on generalizing U with
  | empty => simp
  | @insert i T hi ih =>
    let R := U \ D i
    have hsub := sub i (mem_insert_self ..)
    have hd : Disjoint (D i) R := disjoint_sdiff
    have subR : ∀ j ∈ T, D j ⊆ R := by
      intro j hj x hx
      have d := disj i (mem_insert_self ..) j (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm
      exact mem_sdiff.mpr ⟨sub j (mem_insert_of_mem hj) hx, fun h => disjoint_left.mp d h hx⟩
    have disjR := fun j hj k hk => disj j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    simp only [prod_insert hi]
    conv_lhs => rw [← union_sdiff_of_subset hsub, trial_split (D i) R hd]
    calc
      _ = trial (D i) p (fun A => f i A * trial R p (fun B => ∏ j ∈ T, f j (B ∩ D j))) := by
        apply trial_congr
        intro A ha
        rw [← trial_const_mul]
        apply trial_congr
        intro B hb
        rw [(split_back hd ha hb).1]
        congr 1
        apply prod_congr rfl
        intro j hj
        congr 1
        ext x
        simp only [mem_union, mem_inter]
        have hn : x ∈ A → x ∈ D j → False := fun h1 h2 =>
          disjoint_left.mp hd (ha h1) (subR j hj h2)
        tauto
      _ = _ := by rw [trial_mul_const, ih R subR disjR]

end Erdos1159
