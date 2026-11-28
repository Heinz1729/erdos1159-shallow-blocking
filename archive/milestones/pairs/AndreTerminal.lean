import GuardCore
import PairSeedFrobenius

namespace Erdos1159.AndreTerminal
open Function
variable {k K I : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype k] [Fintype K] [FiniteDimensional k K]

/-- Finite-field terminal exchange: on the norm-one directions the two
    relative Frobenius powers have coprime gap. No intercept-image or
    remaining-line coverage hypotheses are made. -/
theorem finite_field_terminal (F : K ≃ₐ[k] K) (D : K → K ≃ₐ[k] K)
    (n j gap : ℕ) (card : Fintype.card K = Fintype.card k ^ (n+1))
    (cop : Nat.Coprime gap (n+1))
    (hF : ∀ x : K, F x = x ^ (Fintype.card k ^ (j+gap)))
    (hD : ∀ m : K, Algebra.norm k m = 1 →
      ∀ x : K, D m x = x ^ (Fintype.card k ^ j))
    (axis : I → K) (V B : Set K) (guard history : Set (K × K))
    (a b e v : K) (hV : (0 : K) ∈ V) (hB : (0 : K) ∈ B)
    (ha : a ≠ 0) (hn : Algebra.norm k a ≠ 1)
    (stable : ∀ z, z ∈ B ↔ z+(a-1)*v ∈ B) (away : ∀ z ∈ B, z+a*v ∉ B)
    (ne : b ≠ e) (up : b+a*v ≠ e) (down : e+a*v ≠ b)
    (cosets : ∀ w ∈ B, ∃ h ∈ V, ∃ u ∈ Submodule.span k (Set.range axis), w = h+u)
    (spared : ∀ z, (z ∈ V ∨ ∃ i : I, ∃ t : k, z = t • axis i) →
      ∀ x : K, (x,F x+z) ∈ guard)
    (old : ∀ x y, (x,y) ∈ history → y-F x ∈ B) :
    let g := fun z x => PairSeed.patch B a z (a*v) (F x)
    Bijective (g b) ∧ Bijective (g e) ∧ (∀ x, g b x ≠ g e x) ∧
    (∀ x, (x,g b x) ∉ history ∧ (x,g e x) ∉ history) ∧
    ∀ m c : K, (∃ y, (y, m * D m y+c) ∈ guard) ∨
      (∃ x, g b x = m * D m x + c) := by
  have images (m : K) : Surjective (fun x : K => F x-m*D m x) ∨
      ∃ l : K →ₗ[k] k, ∀ w : K, (∃ x, F x-m*D m x=w) ↔ l w=0 := by
    by_cases hm : Algebra.norm k m = 1
    · exact PairSeedFrobenius.frobenius_image n j gap card cop F (D m) hF (hD m hm) m
    · have h1 : Algebra.norm k (1 : K) ≠ Algebra.norm k m := by
        simpa only [map_one] using Ne.symm hm
      exact Or.inl (by simpa only [one_mul] using (AndreHandoff.transverse F (D m) 1 m h1).2)
  obtain ⟨hb,he,dis,fresh,complete⟩ := GuardCore.coset_handoff F D axis V B guard a b e v
    hV hB ha hn stable away ne up down cosets spared images
  exact ⟨hb, he, dis, fun x => ⟨fun h => (fresh x).1 (old x _ h),
    fun h => (fresh x).2 (old x _ h)⟩, complete⟩

#print axioms finite_field_terminal
end Erdos1159.AndreTerminal
