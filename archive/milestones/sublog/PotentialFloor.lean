import StandardPlane
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The deterministic floor of the original base-four repair potential. -/
namespace Erdos1159.PotentialFloor
open Finset
open scoped BigOperators

theorem potential_floor {q : ℕ} {P : Type*} [DecidableEq P] (G : Plane q P)
    (t : ℕ) (S : Finset P) :
    (G.lines.card : ℝ) / (4:ℝ)^t ≤ G.potential t S := by
  calc
    _ = ∑ _J ∈ G.lines, (1:ℝ)/(4:ℝ)^t := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply sum_le_sum
      intro J _
      exact div_le_div_of_nonneg_right
        (one_le_pow_of_one_le (by norm_num : (1:ℝ) ≤ 4) _) (by positivity)

theorem standard_lines_card (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L] [DecidableEq P] :
    (Standard.model P L).lines.card =
      (Configuration.ProjectivePlane.order P L)^2 + Configuration.ProjectivePlane.order P L + 1 := by
  classical
  have hinj : Function.Injective (Standard.points P L) := by
    intro i j hij
    have hcard : 1 < (Standard.points P L i).card := by
      rw [Standard.points_card]
      have hq := Configuration.ProjectivePlane.one_lt_order P L
      omega
    obtain ⟨x,y,hx,hy,hne⟩ := one_lt_card_iff.mp hcard
    have hxj := hij ▸ hx
    have hyj := hij ▸ hy
    simp only [Standard.mem_points] at hx hy hxj hyj
    exact (Configuration.Nondegenerate.eq_or_eq hx hy hxj hyj).resolve_left hne
  change (univ.image (Standard.points P L)).card = _
  rw [card_image_of_injective _ hinj, card_univ, Configuration.ProjectivePlane.card_lines P L]

/-- The certificate required by the original one-step repair forces the cap
to be logarithmic, for every choice of the seed. -/
theorem projective_plane_repair_threshold (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L] [DecidableEq P]
    (t : ℕ) (S : Finset P) :
    let q : ℝ := Configuration.ProjectivePlane.order P L
    (Standard.model P L).potential t S < q/2 →
    2*(q^2+q+1)/q < (4:ℝ)^t ∧ Real.log (2*q)/Real.log 4 < (t:ℝ) := by
  intro q h
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast (Nat.zero_lt_of_lt (Configuration.ProjectivePlane.one_lt_order P L))
  have hn : ((Standard.model P L).lines.card : ℝ) = q^2+q+1 := by
    dsimp [q]
    exact_mod_cast standard_lines_card P L
  have hf := (potential_floor (Standard.model P L) t S).trans_lt h
  rw [hn] at hf
  have h4 : 0 < (4:ℝ)^t := by positivity
  have he := (div_lt_iff h4).mp hf
  have hexact : 2*(q^2+q+1)/q < (4:ℝ)^t := (div_lt_iff hq).mpr (by linarith only [he])
  refine ⟨hexact, ?_⟩
  have hn' : 2*q ≤ 2*(q^2+q+1)/q := (le_div_iff hq).mpr (by nlinarith [hq])
  have hl := Real.log_lt_log (by positivity : 0 < 2*q) (hn'.trans_lt hexact)
  rw [Real.log_pow] at hl
  exact (div_lt_iff (Real.log_pos (by norm_num : (1:ℝ) < 4))).mpr hl

end Erdos1159.PotentialFloor

#print axioms Erdos1159.PotentialFloor.potential_floor
#print axioms Erdos1159.PotentialFloor.projective_plane_repair_threshold
