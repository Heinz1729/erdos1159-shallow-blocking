import RedeiBarrier
import GeometryAdaptive

namespace Erdos1159.HistoryVariance
open Finset Configuration GeometryPair GeometryAdaptive
open ProjectivePlane (order)
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

/-- Centering the projective intersection size at |B|/q gives a useful
    upper bound without a denominator or an affine-coordinate hypothesis. -/
theorem centered (B : Finset P) :
    let n : ℝ := order P L
    ∑ l : L, (n*(Sublog.lineLoad B l : ℝ)-B.card)^2 ≤ n^3*B.card := by
  classical
  let n : ℝ := order P L
  let b : ℝ := B.card
  have hn : (1:ℝ)≤n := by dsimp [n]; exact_mod_cast (ProjectivePlane.one_lt_order P L).le
  have ex (l : L) : (n*(Sublog.lineLoad B l : ℝ)-b)^2 =
      n^2*(Sublog.lineLoad B l : ℝ)^2-(2*n*b)*(Sublog.lineLoad B l : ℝ)+b^2 := by ring
  change ∑ l : L,(n*(Sublog.lineLoad B l : ℝ)-b)^2 ≤ n^3*b
  simp_rw [ex]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,Sublog.second_moment,Sublog.first_moment]
  simp only [sum_const,card_univ,nsmul_eq_mul,ProjectivePlane.card_lines P L]
  push_cast
  change n^2*(b*(b+n))-(2*n*b)*(b*(n+1))+(n^2+n+1)*b^2 ≤ n^3*b
  nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg b)]

theorem high_lines (B : Finset P) (v g : ℕ) (gv : g≤v) (mass : B.card≤order P L*g) :
    (univ.filter (fun l : L => v≤Sublog.lineLoad B l)).card*(v-g)^2 ≤ (order P L)^2*g := by
  classical
  let n : ℝ := order P L
  let H := univ.filter (fun l : L => v≤Sublog.lineLoad B l)
  have hn : (0:ℝ)<n := by dsimp [n]; exact_mod_cast (Nat.zero_lt_of_lt (ProjectivePlane.one_lt_order P L))
  have m : (B.card:ℝ)≤n*g := by dsimp [n]; exact_mod_cast mass
  have ge : (0:ℝ)≤(v:ℝ)-g := sub_nonneg.mpr (by exact_mod_cast gv)
  have total : (H.card:ℝ)*(n*((v:ℝ)-g))^2 ≤ n^3*B.card := by
    calc
      _ = ∑ _l ∈ H,(n*((v:ℝ)-g))^2 := by simp
      _ ≤ ∑ l ∈ H,(n*(Sublog.lineLoad B l : ℝ)-B.card)^2 := by
        apply sum_le_sum
        intro l hl
        have hit : (v:ℝ)≤(Sublog.lineLoad B l:ℝ) := by exact_mod_cast (mem_filter.mp hl).2
        exact pow_le_pow_left (mul_nonneg hn.le ge) (by nlinarith only [mul_le_mul_of_nonneg_left hit hn.le,m]) _
      _ ≤ ∑ l : L,(n*(Sublog.lineLoad B l : ℝ)-B.card)^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ n^3*B.card := centered B
  have clean : n^2*((H.card:ℝ)*((v:ℝ)-g)^2) ≤ n^2*(n^2*g) := by
    nlinarith only [total,mul_le_mul_of_nonneg_left m (pow_nonneg hn.le 3)]
  have final := le_of_mul_le_mul_left clean (pow_pos hn 2)
  rw [← Nat.cast_sub gv] at final
  dsimp only [n,H] at final
  exact_mod_cast final

/-- Spectral heavy-line bound in the same grid used by the fresh exchanges. -/
theorem history_tail (F : Frame P L) (T : Finset (Across F)) (bad : P → Prop) (g v : ℕ)
    (gv : g≤v) (row : ∀ x, (univ.filter (fun y => bad (pt F x y))).card≤g) :
    (T.filter (fun l => v≤(univ.filter (fun x => bad (pt F x (linePerm F l x)))).card)).card*
      (v-g)^2 ≤ (order P L)^2*g := by
  classical
  let cells := fun x => (univ.filter (fun y => bad (pt F x y))).image (pt F x)
  let B := univ.biUnion cells
  have mass : B.card≤order P L*g := by
    simpa only [B,card_univ,axis_size _ _ F.hr] using card_biUnion_le_card_mul univ cells g
      (fun x _ => card_image_le.trans (row x))
  let H := T.filter (fun l => v≤(univ.filter (fun x => bad (pt F x (linePerm F l x)))).card)
  have inc : H.image Subtype.val ⊆ univ.filter (fun l : L => v≤Sublog.lineLoad B l) := by
    intro l hl
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
    apply mem_filter.mpr
    refine ⟨mem_univ _,(mem_filter.mp ht).2.trans ?_⟩
    let R := univ.filter (fun x => bad (pt F x (linePerm F t x)))
    let f := fun x => pt F x (linePerm F t x)
    have hf : Function.Injective f := fun _ _ eq => (pt_coords F eq).1
    rw [← card_image_of_injective R hf]
    apply card_le_card
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr
      ⟨_,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,rfl⟩⟩,(pt_incidence F t _ _).mpr rfl⟩
  have bound := card_le_card inc
  rw [card_image_of_injective _ Subtype.val_injective] at bound
  exact (Nat.mul_le_mul_right _ bound).trans (high_lines B v g gv mass)

#print axioms history_tail
end Erdos1159.HistoryVariance
