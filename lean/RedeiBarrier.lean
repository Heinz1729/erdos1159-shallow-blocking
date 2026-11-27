import Mathlib.Combinatorics.Configuration
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Incidence obstruction for blockers supported on at most q+t points. -/
namespace Erdos1159.Sublog
open Finset Configuration
open scoped BigOperators
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

noncomputable def lineLoad (S : Finset P) (l : L) : ℕ := by
  classical
  exact (S.filter fun x : P => x ∈ l).card

private noncomputable def incidence (x : P) (l : L) : ℝ := by
  classical
  exact if x ∈ l then 1 else 0

private theorem load_sum (S : Finset P) (l : L) :
    (lineLoad S l : ℝ) = ∑ x ∈ S, incidence x l := by
  classical
  unfold incidence lineLoad
  rw [← sum_filter]
  simp

private theorem pencil_sum (x : P) :
    ∑ l : L, incidence x l = (ProjectivePlane.order P L : ℝ) + 1 := by
  classical
  calc
    ∑ l : L, incidence x l = ((univ.filter fun l : L => x ∈ l).card : ℝ) := by
      unfold incidence
      rw [← sum_filter]
      simp
    _ = _ := by
      have h : (univ.filter fun l : L => x ∈ l).card = ProjectivePlane.order P L + 1 := by
        calc
          _ = Fintype.card {l : L // x ∈ l} := by simp [Fintype.card_subtype]
          _ = _ := by
            rw [← Nat.card_eq_fintype_card]
            exact ProjectivePlane.lineCount_eq L x
      exact_mod_cast h

private theorem two_point_sum [DecidableEq P] (x y : P) :
    ∑ l : L, incidence x l * incidence y l =
    1 + (if x = y then (ProjectivePlane.order P L : ℝ) else 0) := by
  classical
  by_cases h : x = y
  · subst y
    have idem (l : L) : incidence x l * incidence x l = incidence x l := by
      unfold incidence
      split_ifs <;> norm_num
    simp_rw [idem]
    simpa [add_comm] using pencil_sum (L := L) x
  · obtain ⟨m,hm,hu⟩ := HasLines.existsUnique_line P L x y h
    have one (l : L) : incidence x l * incidence y l = if l = m then 1 else 0 := by
      unfold incidence
      split_ifs <;> simp_all
    simp [one,h]

theorem first_moment (S : Finset P) :
    (∑ l : L, (lineLoad S l : ℝ)) = S.card * ((ProjectivePlane.order P L : ℝ) + 1) := by
  classical
  simp_rw [load_sum]
  rw [sum_comm]
  simp [pencil_sum, nsmul_eq_mul]
  ring

theorem second_moment (S : Finset P) :
    (∑ l : L, (lineLoad S l : ℝ)^2) =
      S.card * ((S.card : ℝ) + ProjectivePlane.order P L) := by
  classical
  have expand (l : L) : (lineLoad S l : ℝ)^2 =
      ∑ x ∈ S, ∑ y ∈ S, incidence x l * incidence y l := by
    rw [load_sum, sq, sum_mul]
    simp only [mul_sum]
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S, (1 + (if x = y then (ProjectivePlane.order P L : ℝ) else 0)) := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp_rw [two_point_sum]
    _ = ∑ _x ∈ S, ((S.card : ℝ) + ProjectivePlane.order P L) := by
      apply sum_congr rfl
      intro x hx
      simp [sum_add_distrib,hx]
    _ = _ := by
      simp [nsmul_eq_mul]
      ring

/-- If every line has between one and t selected points, the first two incidence
moments bound the size s of the selected set via a quadratic inequality. -/
theorem cap_moment_constraint (S : Finset P) (t : ℕ)
    (h : ∀ l : L, 1 ≤ lineLoad S l ∧ lineLoad S l ≤ t) :
    let q : ℝ := ProjectivePlane.order P L
    let s : ℝ := S.card
    0 ≤ -s^2 + ((t:ℝ)*(q+1)+1)*s - t*(q^2+q+1) := by
  classical
  dsimp only
  have hh (l : L) : 0 ≤ ((lineLoad S l:ℝ)-1) * (t-(lineLoad S l:ℝ)) := by
    apply mul_nonneg
    · exact sub_nonneg.mpr (by exact_mod_cast (h l).1)
    · exact sub_nonneg.mpr (by exact_mod_cast (h l).2)
  have hn := sum_nonneg (s:=univ) (fun l _ => hh l)
  have algebra (l : L) : ((lineLoad S l:ℝ)-1) * (t-(lineLoad S l:ℝ)) =
      ((t:ℝ)+1)*(lineLoad S l:ℝ) - (lineLoad S l:ℝ)^2 - t := by ring
  simp_rw [algebra] at hn
  rw [sum_sub_distrib, sum_sub_distrib, ←mul_sum, first_moment, second_moment] at hn
  simp only [sum_const, card_univ, nsmul_eq_mul, ProjectivePlane.card_lines P L] at hn
  push_cast at hn
  nlinarith only [hn]

/-- A blocker with at most q+t points, including a q-point affine graph plus
at most t points at infinity, must satisfy q ≤ (t−1)^2. -/
theorem small_blocker_cap (S : Finset P) (t : ℕ) (ht : 3 ≤ t)
    (h : ∀ l : L, 1 ≤ lineLoad S l ∧ lineLoad S l ≤ t)
    (hs : S.card ≤ ProjectivePlane.order P L + t) :
    ProjectivePlane.order P L ≤ (t-1)^2 := by
  let q : ℝ := ProjectivePlane.order P L
  let s : ℝ := S.card
  let T : ℝ := t
  have h0 : 0 ≤ -s^2 + (T*(q+1)+1)*s - T*(q^2+q+1) := cap_moment_constraint S t h
  have hq : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (ProjectivePlane.one_lt_order P L)
  have hT : 3 ≤ T := by dsimp [T]; exact_mod_cast ht
  have hs' : s ≤ q + T := by dsimp [s,q,T]; exact_mod_cast hs
  have hfac : 0 ≤ T*(q+1)+1 - (s+(q+T)) := by
    nlinarith only [hs', hq, mul_nonneg (show 0 ≤ T-3 by linarith) (show 0 ≤ q-1 by linarith)]
  have prod := mul_nonneg (sub_nonneg.mpr hs') hfac
  have ref : 0 ≤ q*((T-1)^2-q) := by nlinarith only [h0,prod]
  have hz : 0 ≤ (T-1)^2-q := nonneg_of_mul_nonneg_right ref (by linarith)
  have hl : q ≤ (T-1)^2 := sub_nonneg.mp hz
  dsimp only [q,T] at hl
  zify [show 1 ≤ t by omega]
  exact_mod_cast hl

end Erdos1159.Sublog

#print axioms Erdos1159.Sublog.small_blocker_cap
