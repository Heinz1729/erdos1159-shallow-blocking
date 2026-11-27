import DirectionMoments
import HardFamily

namespace Erdos1159.Collisions
open Finset Configuration
open ProjectivePlane (order)
open Sublog (lineLoad)
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {L I : Type*} [DecidableEq L]

/-- Ordered pairs of different points on each task, divided by two.
    A line with three selected points contributes three to this count. -/
noncomputable def pairs (T : Finset L) (v : L → ℕ) : ℝ :=
  ∑ l∈T, (v l:ℝ)*((v l:ℝ)-1)/2

noncomputable def spill (T : Finset L) (v : L → ℕ) : ℝ :=
  ∑ l∈T, ((v l-1:ℕ):ℝ)

theorem accounting (T : Finset L) (v : L → ℕ) :
    (((T.filter (fun l => v l=0)).card:ℝ)) + (∑ l∈T, (v l:ℝ)) =
      (T.card:ℝ) + spill T v := by
  classical
  have e (l : L) : (if v l=0 then (1:ℝ) else 0) + v l = 1+((v l-1:ℕ):ℝ) := by
    by_cases h : v l=0
    · simp [h]
    · have h1 : 1≤v l := Nat.one_le_iff_ne_zero.mpr h
      simp [h,Nat.cast_sub h1]
  have h := sum_congr (s₁:=T) rfl (fun l _ => e l)
  simpa only [sum_add_distrib, ←sum_filter,sum_const,nsmul_eq_mul,mul_one,spill] using h

theorem spill_le_pairs (T : Finset L) (v : L → ℕ) : spill T v ≤ pairs T v := by
  apply sum_le_sum
  intro l _
  rcases v l with _|n
  · norm_num
  · simp only [Nat.succ_sub_one,Nat.cast_succ]
    rcases n with _|n
    · norm_num
    · push_cast
      nlinarith [sq_nonneg (n:ℝ),(Nat.cast_nonneg n : (0:ℝ)≤n)]

theorem pairs_le_spill (T : Finset L) (v : L → ℕ) (k : ℕ) (cap : ∀ l∈T, v l≤k) :
    2*pairs T v ≤ (k:ℝ)*spill T v := by
  unfold pairs spill
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro l hl
  have h := cap l hl
  cases e : v l with
  | zero => norm_num
  | succ n =>
    have hn : (n:ℝ)+1≤k := by exact_mod_cast (e ▸ h : n+1≤k)
    simp only [Nat.succ_sub_one,Nat.cast_succ]
    nlinarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n : (0:ℝ)≤n)]

/-- A sufficient local test with a global conclusion. The same admissible
    output must pass both incidence and pair tests on the given sample. -/
theorem transfer (H : Finset L) (F : Finset I) (load : I → L → ℕ)
    (E : Finset (Finset L)) (m t r : ℕ) (q ε δ : ℝ)
    (legal : E ⊆ H.powersetCard m)
    (tests : ∀ T∈E, ∃ b∈F,
      (T.card:ℝ) + pairs T (load b) ≤ (∑ l∈T, (load b l:ℝ)) + t)
    (someE : E.Nonempty) (hm : m≤H.card) (half : 2*r≤m) (quarter : 4*t≤m) (rpos : 0<r)
    (qp : 0<q) (hr : q^(1+ε)≤3*(r:ℝ)) (hh : (H.card:ℝ)≤2*q^(2:ℝ))
    (cost : Real.log ((H.card.choose m:ℝ)/E.card) + Real.log (F.card:ℝ) +
      t*Real.log 4 ≤ q^(1+ε-δ)/6) :
    ∃ b∈F, (((H.filter (fun l => load b l=0)).card:ℝ)) ≤ q^(2-δ) := by
  classical
  let G (b : I) := H.filter (fun l => load b l≠0)
  have holes (T : Finset L) (b : I) (sub : T⊆H) :
      T \ G b=T.filter (fun l => load b l=0) := by
    ext l
    by_cases hl : l∈T
    · simp [G,hl,sub hl]
    · simp [hl]
  have solved (T) (hT : T∈E) : ∃ b∈F, (T\G b).card≤t := by
    obtain ⟨b,hb,h⟩ := tests T hT
    refine ⟨b,hb,?_⟩
    rw [holes T b (mem_powersetCard.mp (legal hT)).1]
    exact_mod_cast (show (((T.filter (fun l => load b l=0)).card:ℝ))≤t by
      linarith only [h,accounting T (load b),spill_le_pairs T (load b)])
  obtain ⟨b,hb,h⟩ := HardFamily.fixed_saving H F G E m t r q ε δ legal (fun _ _ => filter_subset _ _)
    solved someE hm half quarter rpos qp hr hh cost
  exact ⟨b,hb,holes H b (Subset.rfl) ▸ h⟩

variable {P : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] [DecidableEq P]

/-- Exact accounting for EVERY q-point second layer, including nonlinear ones. -/
theorem hyperoval_identity (A B : Finset P) (sz : A.card=order P L+2)
    (cap : ∀ l : L, lineLoad A l≤2) (size : B.card=order P L) :
    2*spill (DirectionReuse.exterior A : Finset L) (lineLoad B) +
      (order P L:ℝ)*(A∩B).card =
    2*((((DirectionReuse.exterior A : Finset L).filter (fun l => lineLoad B l=0)).card):ℝ) + order P L := by
  have a := accounting (DirectionReuse.exterior A : Finset L) (lineLoad B)
  have c := DirectionReuse.exterior_count A sz cap
  have b := DirectionReuse.exterior_mass A B sz cap
  rw [size] at b
  nlinarith only [a,b,c]

#print axioms transfer
#print axioms hyperoval_identity
end Erdos1159.Collisions
