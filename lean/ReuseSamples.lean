import ReuseDensity

namespace Erdos1159.Reuse
open Finset GridRepair PencilKernel
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

private theorem extensions_two (a : L → Equiv.Perm (Fin q)) (H : Finset L) (z : Cell q)
    (D : Finset L) (m : ℕ) (sub : D⊆through H (BoardLines a) z) (hm : 2≤m) :
    D.card.choose 2 * (H.card-D.card).choose (m-2) ≤
      ((H.powersetCard m).filter (fun T => z∈rich T a 2)).card := by
  classical
  let D' := H \ D
  have inside : D⊆H := sub.trans (filter_subset _ _)
  let pairs := D.powersetCard 2 ×ˢ D'.powersetCard (m-2)
  let join := fun w : Finset L × Finset L => w.1∪w.2
  have shape {x : Finset L × Finset L} (h : x∈pairs) :
      x.1⊆D ∧ x.1.card=2 ∧ x.2⊆D' ∧ x.2.card=m-2 := by
    obtain ⟨l,r⟩ := mem_product.mp h
    exact ⟨(mem_powersetCard.mp l).1,(mem_powersetCard.mp l).2,
      (mem_powersetCard.mp r).1,(mem_powersetCard.mp r).2⟩
  have injective : Set.InjOn join (↑pairs : Set (Finset L × Finset L)) := by
    intro x hx y hy eq
    obtain ⟨x1,_,x2,_⟩ := shape hx
    obtain ⟨y1,_,y2,_⟩ := shape hy
    have leftEq (v : Finset L × Finset L) (a1 : v.1 ⊆ D) (a2 : v.2⊆D') :
        join v ∩ D=v.1 := by
      ext l
      simp only [join,mem_inter,mem_union]
      exact ⟨fun h => h.1.elim id (fun b => ((mem_sdiff.mp (a2 b)).2 h.2).elim),fun h => ⟨Or.inl h,a1 h⟩⟩
    have rightEq (v : Finset L × Finset L) (a1 : v.1⊆D) (a2 : v.2⊆D') :
        join v \ D=v.2 := by
      ext l
      simp only [join,mem_sdiff,mem_union]
      exact ⟨fun h => h.1.elim (fun b => (h.2 (a1 b)).elim) id,fun h => ⟨Or.inr h,(mem_sdiff.mp (a2 h)).2⟩⟩
    exact Prod.ext ((leftEq x x1 x2).symm.trans ((congrArg (·∩D) eq).trans (leftEq y y1 y2)))
      ((rightEq x x1 x2).symm.trans ((congrArg (· \ D) eq).trans (rightEq y y1 y2)))
  have incl : pairs.image join ⊆ (H.powersetCard m).filter (fun T => z∈rich T a 2) := by
    intro T hT
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hT
    obtain ⟨x1,c1,x2,c2⟩ := shape hx
    have dis : Disjoint x.1 x.2 := disjoint_left.mpr (fun t t1 t2 => (mem_sdiff.mp (x2 t2)).2 (x1 t1))
    have xl : x.1⊆through (join x) (BoardLines a) z := by
      intro l hl
      exact mem_filter.mpr ⟨mem_union_left _ hl,(mem_filter.mp (sub (x1 hl))).2⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (x1.trans inside) (x2.trans (sdiff_subset _ _)),?_⟩,
      mem_filter.mpr ⟨mem_univ _,c1 ▸ card_le_card xl⟩⟩
    dsimp only [join]
    rw [card_union_of_disjoint dis,c1,c2]; omega
  have ct := card_le_card incl
  rwa [card_image_of_injOn injective,card_product,card_powersetCard,card_powersetCard,
      show D'.card=H.card-D.card from card_sdiff inside] at ct

/-- Lower bound for the number of successful, genuinely distinct samples.
    Each successful sample has at least k geometric cells carrying two of
    its tasks. The parent pool is arbitrary and fixed before the draw. -/
theorem sample_census (a : L → Equiv.Perm (Fin q)) (H : Finset L) (d m k : ℕ) (hm : 2≤m) :
    (rich H a d).card * d.choose 2 * (H.card-d).choose (m-2) ≤
      H.card.choose m*k+
        ((H.powersetCard m).filter (fun T => k≤(rich T a 2).card)).card*q^2 := by
  classical
  let V := rich H a d
  let E := H.powersetCard m
  let G := E.filter (fun T => k≤(rich T a 2).card)
  have one (z) (hz : z∈V) : d.choose 2*(H.card-d).choose (m-2) ≤
      (E.filter (fun T => z∈rich T a 2)).card := by
    have degree : d≤(through H (BoardLines a) z).card := (mem_filter.mp hz).2
    obtain ⟨D,sub,dc⟩ := le_card_iff_exists_subset_card.mp degree
    simpa [dc] using extensions_two a H z D m sub hm
  have swap : (∑ z∈V, (E.filter (fun T => z∈rich T a 2)).card) =
      ∑ T∈E,(V.filter (fun z => z∈rich T a 2)).card := by
    simp only [card_filter]
    exact sum_comm
  have bound (T) (ht : T∈E) : (V.filter (fun z => z∈rich T a 2)).card ≤
      k+(if T∈G then q^2 else 0) := by
    by_cases good : T∈G
    · rw [if_pos good]
      exact (card_le_univ _).trans (by simp [Fintype.card_prod,sq])
    · rw [if_neg good,add_zero]
      have notk : ¬k≤(rich T a 2).card := fun h => good (mem_filter.mpr ⟨ht,h⟩)
      exact (card_le_card (show V.filter (fun z => z∈rich T a 2) ⊆ rich T a 2 from
        fun _ h => (mem_filter.mp h).2)).trans (Nat.le_of_lt (Nat.lt_of_not_ge notk))
  have cnt (T : Finset (Finset L)) :
      ∑ X∈T, (if X∈G then q^2 else 0)=(T∩G).card*q^2 := by rw [←sum_filter]; simp [filter_mem_eq_inter]
  have lower := sum_le_sum one
  rw [sum_const,nsmul_eq_mul,swap] at lower
  have upper := sum_le_sum bound
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,cnt,inter_eq_right.mpr (filter_subset _ _)] at upper
  simpa [E,G,V,mul_assoc] using lower.trans upper

#print axioms sample_census
end Erdos1159.Reuse
