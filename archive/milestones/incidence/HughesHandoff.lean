import ConjugatePair
import GuardCore
import PairSeedFrobenius

namespace Erdos1159.HughesHandoff
open Function
variable {k K I : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype k] [Fintype K] [FiniteDimensional k K]

/-- The two conjugate incoming permutations are fresh outside the actual
    history. Every twisted affine line is met once they join the spared
    graphs. The selector is allowed to depend on the individual line. -/
theorem terminal (F : K ≃ₐ[k] K) (s : K ≃+* K) (ss : Involutive s)
    (n : ℕ) (size : Fintype.card K = Fintype.card k ^ (n+1))
    (powF : ∀ x, F x = x ^ Fintype.card k)
    (a : K) (hne : a ≠ s a) (tr : a+s a ≠ 0) (hn : Algebra.norm k a ≠ 1)
    (axis : I → K) (V B : Set K) (guard hist : Set (K × K))
    (zeroV : (0 : K) ∈ V) (zeroB : (0 : K) ∈ B)
    (realB : ∀ z ∈ B, s z=z) (shiftB : ∀ z, z ∈ B ↔ z+1 ∈ B)
    (cosets : ∀ w ∈ B, ∃ v ∈ V, ∃ u ∈ Submodule.span k (Set.range axis), w=v+u)
    (spared : ∀ z, (z ∈ V ∨ ∃ i : I, ∃ t : k, z=t • axis i) →
      ∀ x : K, (x,F x+z) ∈ guard)
    (guardConj : ∀ x y : K, (x,y) ∈ guard → (s x,s y) ∈ guard)
    (history : ∀ x y, (x,y) ∈ hist → y-F x ∈ B)
    (useRaw : K → K → K → K → Bool)
    (selector : ∀ m c x y, useRaw m c (s x) (s y) = useRaw m c x y) :
    let g := fun z x => PairSeed.patch B z 0 (z/(z-1)) (F x)
    Bijective (g a) ∧ Bijective (g (s a)) ∧ (∀ x, g a x ≠ g (s a) x) ∧
    (∀ x, (x,g a x) ∉ hist ∧ (x,g (s a) x) ∉ hist) ∧
    ∀ m c : K, ∃ x y : K,
      ((x,y) ∈ guard ∨ y=g a x ∨ y=g (s a) x) ∧
      (if useRaw m c x y then y=m*x+c else s y=m*s x+c) := by
  classical
  let g := fun z x => PairSeed.patch B z 0 (z/(z-1)) (F x)
  let S := fun x y => (x,y) ∈ guard ∨ y=g a x ∨ y=g (s a) x
  change Bijective (g a) ∧ Bijective (g (s a)) ∧ _ ∧ _ ∧
    ∀ m c : K, ∃ x y : K, S x y ∧ _
  have ok (z : K) (diff : z ≠ s z) :
      Bijective (g z) ∧ ∀ x, (x,g z x) ∉ hist := by
    have z0 : z ≠ 0 := by intro h; exact diff (by simp [h])
    have z1 : z-1 ≠ 0 := sub_ne_zero.mpr (by intro h; exact diff (by simp [h]))
    have sz1 : s z-1 ≠ 0 := sub_ne_zero.mpr (by
      intro h
      exact z1 (sub_eq_zero.mpr (s.injective (by simpa using h))))
    have nr : s (z/(z-1)) ≠ z/(z-1) := by
      intro h
      simp only [map_div₀,map_sub,map_one] at h
      field_simp [z1,sz1] at h
      exact diff (by linear_combination h)
    have away (w : K) (hw : w ∈ B) : w+z/(z-1) ∉ B := by
      intro h
      have e := realB _ h
      rw [map_add,realB _ hw] at e
      exact nr (add_left_cancel e)
    constructor
    · have bij : Bijective (PairSeed.patch B z 0 (z/(z-1))) := by
        simpa only [div_eq_mul_inv] using
          PairSeed.patch_bijective B z 0 (z-1)⁻¹ z0 (by simpa [z1] using shiftB)
      exact bij.comp F.bijective
    · intro x h
      exact PairSeed.fresh B z 0 (z/(z-1)) (F x) away (history x _ h)
  have oa := ok a hne
  have ob := ok (s a) (by simpa only [ss a] using hne.symm)
  refine ⟨oa.1,ob.1,fun x => ConjugatePair.disjoint s B a (s a) rfl (ss a) hne
    tr zeroB realB (F x),fun x => ⟨oa.2 x,ob.2 x⟩,?_⟩
  have conj (z x : K) : s (g z x)=g (s z) (s x) := by
    have h : s (F x)=F (s x) := by simp only [powF,map_pow]
    simpa only [g,h] using ConjugatePair.conjugation s ss B realB z (F x)
  have stable (x y : K) : S x y → S (s x) (s y) := by
    rintro (hg | hy | hy)
    · exact Or.inl (guardConj x y hg)
    · exact Or.inr (Or.inr (hy ▸ conj a x))
    · exact Or.inr (Or.inl (hy ▸ (by simpa only [ss a] using conj (s a) x)))
  let D : K ≃ₐ[k] K := AlgEquiv.refl
  have cov := GuardCore.guard_covers_cosets F (fun _ => D) axis V B guard
    zeroV cosets spared (fun m => PairSeedFrobenius.frobenius_image n 0 1 size
      (Nat.coprime_one_left _) F D (by simpa using powF) (by simp [D]) m)
  intro m c
  have raw : ∃ x y : K, S x y ∧ y=m*x+c := by
    by_cases hg : ∃ x : K, (x,m*x+c) ∈ guard
    · obtain ⟨x,hx⟩ := hg
      exact ⟨x,_,Or.inl hx,rfl⟩
    have miss (x : K) : m*x+c-F x ∉ B := fun h => hg (cov m c x h)
    have hm : Algebra.norm k m = 1 := by
      by_contra h
      have diff : Algebra.norm k (1 : K) ≠ Algebra.norm k m := by simpa using Ne.symm h
      obtain ⟨x,hx⟩ := (AndreHandoff.transverse F D 1 m diff).2 c
      change 1*F x-m*x=c at hx
      exact miss x (by convert zeroB using 1; linear_combination -hx)
    obtain ⟨x,hx⟩ := (AndreHandoff.transverse F D a m (hm ▸ hn)).2 c
    change a*F x-m*x=c at hx
    have hz : (a-1)*F x ∉ B := by
      rw [show (a-1)*F x=m*x+c-F x by linear_combination hx]
      exact miss x
    refine ⟨x,g a x,Or.inr (Or.inl rfl),?_⟩
    simpa [g,PairSeed.patch,hz] using (show a*F x=m*x+c by linear_combination hx)
  obtain ⟨x,y,hS,hy⟩ := raw
  cases h : useRaw m c x y
  · refine ⟨s x,s y,stable x y hS,?_⟩
    rw [selector, h]
    simpa only [Bool.false_eq_true,if_false,ss x,ss y] using hy
  · refine ⟨x,y,hS,?_⟩
    rw [h]
    exact hy

#print axioms terminal
end Erdos1159.HughesHandoff
