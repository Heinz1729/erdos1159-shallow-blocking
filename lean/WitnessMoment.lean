import ProductSampling

namespace Erdos1159
open Finset
open scoped BigOperators
variable {P I : Type*} [DecidableEq P] [DecidableEq I]

private def overlaps (T : Finset I) (H : I → Finset P) (i : I) :=
  (T.erase i).biUnion fun j => H i ∩ H j

private def collisions (T : Finset I) (H : I → Finset P) :=
  T.biUnion (overlaps T H)

private theorem overlap_size (T : Finset I) (H : I → Finset P)
    (hi : i ∈ T) (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (H i ∩ H j).card ≤ 1) :
    (overlaps T H i).card ≤ (T.erase i).card := by
  simpa [overlaps] using card_biUnion_le_card_mul (T.erase i) (fun j => H i ∩ H j) 1
    (fun j hj => h i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)

private theorem inter_collisions (T : Finset I) (H : I → Finset P) (i : I) :
    H i ∩ collisions T H ⊆ overlaps T H i := by
  intro x hx
  obtain ⟨hxi,hx⟩ := mem_inter.mp hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hxj,hxk⟩ := mem_inter.mp hx
  by_cases eq : j = i
  · subst j
    exact mem_biUnion.mpr ⟨k,hk,mem_inter.mpr ⟨hxi,hxk⟩⟩
  · exact mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨eq,hj⟩,mem_inter.mpr ⟨hxi,hxj⟩⟩

private theorem add_inter_card {B V A D H : Finset P}
    (hd : Disjoint B V) (ha : A ⊆ B) (hD : D ⊆ V) :
    ((A ∪ D) ∩ H).card = (A ∩ H).card + (D ∩ (H \ B)).card := by
  have hi : D ∩ (H \ B) = D ∩ H := by
    ext x
    simp only [mem_inter,mem_sdiff]
    have hn : x ∈ D → x ∉ B := fun hx hx' => disjoint_left.mp hd hx' (hD hx)
    tauto
  rw [hi, union_inter_distrib_right, card_union_of_disjoint]
  exact hd.mono ((inter_subset_left ..).trans ha) ((inter_subset_left ..).trans hD)

private theorem rate_dom (t h : ℕ) (ht : 0 < t) : (↑(h-t) : ℝ)/h ≤ (↑(h-t) : ℝ)/t := by
  by_cases he : h ≤ t
  · simp [Nat.sub_eq_zero_of_le he]
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by exact_mod_cast ht) (by exact_mod_cast le_of_not_ge he)

private theorem collision_exponential (T : Finset I) (H : I → Finset P) (B : Finset P)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    trial B p (fun C => Real.exp (∑ i ∈ T, ((C ∩ H i).card : ℝ))) ≤
      Real.exp (p * B.card * Real.exp T.card) := by
  let m := fun x : P => ((T.filter fun i => x ∈ H i).card : ℝ)
  have hdouble (C : Finset P) : (∑ i ∈ T, ((C ∩ H i).card : ℝ)) = ∑ x ∈ C, m x := by
    calc
      _ = ∑ i ∈ T, ∑ x ∈ C, if x ∈ H i then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter]
        simp [filter_mem_eq_inter]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [← sum_filter]
        simp [m]
  simp_rw [hdouble]
  refine (sampling_mgf_le B (fun _ => p) m (fun _ => hp) (fun _ => hp')).trans ?_
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ _x ∈ B, p * Real.exp T.card := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ hp
      have h : m x ≤ T.card := by
        dsimp [m]
        exact_mod_cast card_filter_le T (fun i => x ∈ H i)
      linarith [Real.exp_le_exp.mpr h]
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The joint marking bound for a fixed tuple of distinct witness lines. Here H i
    is the part of line i outside the base. Each of these lines has one additional
    selected point on the base. The sole analytic input is the single-binomial
    excess estimate, with the shift allowed to count selected shared points. -/
theorem fixed_witness_moment (U : Finset P) (T : Finset I) (H : I → Finset P)
    (q t : ℕ) (ht : 0 < t) (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a)
    (hsub : ∀ i ∈ T, H i ⊆ U) (hc : ∀ i ∈ T, (H i).card = q)
    (hpair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (H i ∩ H j).card ≤ 1)
    (hexcess : ∀ n : ℕ, q+1 ≤ n+T.card → n ≤ q → ∀ w : ℕ,
      (∑ j ∈ range (n+1), binomialMass n j p * ((j+w-t : ℕ) : ℝ)) ≤ a*Real.exp w) :
    trial U p (fun S => ∏ i ∈ T,
      (((((S ∩ H i).card+1)-t : ℕ) : ℝ) / ((S ∩ H i).card+1 : ℕ))) ≤
    (a/t)^T.card * Real.exp ((T.card : ℝ) + p*(T.card:ℝ)^2*Real.exp T.card) := by
  classical
  let B := collisions T H
  let R := U \ B
  let D := fun i => H i \ B
  have hB : B ⊆ U := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,_,hx⟩ := mem_biUnion.mp hx
    exact hsub i hi (mem_inter.mp hx).1
  have hsize : B.card ≤ T.card * T.card := by
    apply card_biUnion_le_card_mul
    intro i hi
    exact (overlap_size T H hi hpair).trans (card_le_card (erase_subset ..))
  have hd : Disjoint B R := disjoint_sdiff
  have hD : ∀ i ∈ T, D i ⊆ R := fun i hi =>
    sdiff_subset_sdiff (hsub i hi) (Subset.refl _)
  have hdis : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (D i) (D j) := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
      ⟨j,mem_erase.mpr ⟨hij.symm,hj⟩,mem_inter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hx').1⟩⟩⟩)
  have hdim (i) (hi : i ∈ T) : q+1 ≤ (D i).card + T.card ∧ (D i).card ≤ q := by
    have h1 := (card_le_card (inter_collisions T H i)).trans (overlap_size T H hi hpair)
    have h2 := card_sdiff_add_card_inter (H i) B
    have h3 := card_erase_add_one hi
    change q+1 ≤ (H i \ B).card + T.card ∧ (H i \ B).card ≤ q
    change ((H i) ∩ B).card ≤ (T.erase i).card at h1
    rw [hc i hi] at h2
    omega
  let g := fun (C : Finset P) i (Z : Finset P) =>
    (((Z.card + ((C ∩ H i).card+1) - t : ℕ) : ℝ) /
      ((Z.card + ((C ∩ H i).card+1) : ℕ) : ℝ))
  have hrate (C : Finset P) (i) (hi : i ∈ T) :
      trial (D i) p (g C i) ≤ (a/t)*Real.exp ((C ∩ H i).card+1 : ℕ) := by
    let w := (C ∩ H i).card+1
    calc
      _ ≤ trial (D i) p (fun Z => ((Z.card+w-t : ℕ) : ℝ) * (t:ℝ)⁻¹) := by
        apply trial_mono hp hp'
        intro Z _
        change (↑(Z.card+w-t):ℝ)/↑(Z.card+w) ≤ _
        rw [← div_eq_mul_inv]
        exact rate_dom t _ ht
      _ = (∑ j ∈ range ((D i).card+1), binomialMass (D i).card j p * ((j+w-t : ℕ) : ℝ)) * (t:ℝ)⁻¹ := by
        rw [trial_mul_const, trial_binomial (D i) p (fun j => ((j+w-t : ℕ) : ℝ))]
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (hexcess _ (hdim i hi).1 (hdim i hi).2 w) (inv_nonneg.mpr (Nat.cast_nonneg t))).trans_eq (by
          dsimp [w]; ring)
  have hinner (C : Finset P) (hC : C ⊆ B) :
      trial R p (fun Y => ∏ i ∈ T,
        ((((((C ∪ Y) ∩ H i).card+1)-t : ℕ) : ℝ) / (((C ∪ Y) ∩ H i).card+1 : ℕ))) ≤
        ((a/t)^T.card * Real.exp T.card) * Real.exp (∑ i ∈ T, ((C ∩ H i).card:ℝ)) := by
    calc
      _ = trial R p (fun Y => ∏ i ∈ T, g C i (Y ∩ D i)) := by
        apply trial_congr
        intro Y hY
        apply prod_congr rfl
        intro i _
        dsimp [g,D]
        rw [add_inter_card hd hC hY]
        rw [show (C ∩ H i).card + (Y ∩ (H i \ B)).card + 1 =
          (Y ∩ (H i \ B)).card + ((C ∩ H i).card+1) by omega]
      _ = _ := trial_disjoint_product R D T hD hdis p (g C)
      _ ≤ ∏ i ∈ T, ((a/t)*Real.exp ((C ∩ H i).card+1 : ℕ)) := by
        apply prod_le_prod _ (hrate C)
        intro i _
        unfold trial
        exact sum_nonneg fun Z _ => mul_nonneg
          (sampleWeight_nonneg _ _ _ (fun _ => hp) (fun _ => hp')) (by dsimp [g]; positivity)
      _ = _ := by
        rw [prod_mul_distrib, ← Real.exp_sum]
        simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul,
          mul_one, prod_const]
        rw [add_comm, Real.exp_add]
        ring
  conv_lhs => rw [← union_sdiff_of_subset hB, trial_split B R hd]
  refine (trial_mono hp hp' hinner).trans ?_
  rw [trial_const_mul]
  have hn : 0 ≤ (a / t)^T.card * Real.exp T.card := by positivity
  refine (mul_le_mul_of_nonneg_left (collision_exponential T H B p hp hp') hn).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg ha (Nat.cast_nonneg t)) _)
  apply Real.exp_le_exp.mpr
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ hp
  exact_mod_cast (hsize.trans_eq (sq T.card).symm)

end Erdos1159
