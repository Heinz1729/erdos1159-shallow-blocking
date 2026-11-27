import ColoredBudget
import ColoredPlane

namespace Erdos1159.Colored
open Finset Filter Configuration GeometryPair Handoff NibbleLimit
open ProjectivePlane (order)
open scoped Topology
universe u v
attribute [local instance] Classical.propDecidable

/-- An arbitrarily structured core of axis-degree two can be preserved on
    every sufficiently large physical plane. Each of the two available
    widths need only be at least q/J for a fixed J. -/
theorem plane_core_threshold (J : ℕ) (jh : 0<J) :
    ∀ᶠ q in atTop, ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
    [Fintype P] [Fintype L], order P L=q → ∀ (F : Frame P L)
    (e : Fin (order P L) ≃ Axis F.r F.horizon) (T : Finset (Across F))
    (C : Finset (GridRepair.Cell (order P L))) (bad : P → Prop) (g D n : ℕ),
    (∀ i, (C.filter (fun z => z.1=i)).card≤2 ∧ (C.filter (fun z => z.2=i)).card≤2) →
    (T.filter (fun l => ∀ z∈C, pt F (e z.1) (e z.2) ∉ l.val)).card≤n →
    (∀ z∈C, ¬bad (pt F (e z.1) (e z.2))) →
    (∀ l∈T, ∀ p : P, p∉F.horizon → p∈l.val → ¬bad p) →
    (∀ l : Across F, (C.filter (fun z => pt F (e z.1) (e z.2) ∈ l.val)).card≤D) →
    (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) → l ≠ F.horizon →
      (univ.filter (fun p : P => p ∈ l ∧ p ∉ F.horizon ∧ bad p)).card ≤ g) →
    q≤J*(q-2*(n+C.card)) → q≤J*(q-(2*(g+1)+(n+C.card))) →
    ∃ A B : Finset P, A.card=q ∧ B.card=q ∧ Disjoint A B ∧
      (∀ p∈A∪B, p∉F.horizon ∧ ¬bad p) ∧
      (∀ z∈C, pt F (e z.1) (e z.2) ∈ A∪B) ∧
      (∀ l : L, (A.filter (fun p => p∈l)).card<D+cap q ∧
        (B.filter (fun p => p∈l)).card<D+witnessCap J q+cap q ∧
        ((A∪B).filter (fun p => p∈l)).card<2*D+witnessCap J q+2*cap q) ∧
      (∀ l : L, (F.r∈l ∨ F.c∈l) → (A.filter (fun p => p∈l)).card≤1 ∧
        (B.filter (fun p => p∈l)).card≤1) ∧
      (∀ t∈T, ∃ p∈A∪B, p∈t.val) := by
  classical
  filter_upwards [uniform_budgets J jh] with q budget
  intro P L _ _ _ _ ord F e T C bad g D n axes light clean holes low history a b
  obtain ⟨bp,res,pot,hall,room,tail⟩ := budget (n+C.card) g n (q^2-q) (by omega) (Nat.sub_le _ _) a b
  have h := plane_core_pair F e T C bad g D n (base q) (q-2*(n+C.card))
    (witnessCap J q) (donors J q) (cap q) axes light clean holes low history
    (by dsimp [base]; omega) bp (by dsimp [cap]; omega) (by simpa only [ord] using res)
    (fun i hi => by simpa only [ord] using pot i hi) (by omega)
    (by omega) (by simpa only [ord] using tail)
  simpa only [ord] using h

/-- If the maximum core load itself is sublogarithmic, so is the upper
    bound on the load of the union of both layers, for fixed J. -/
theorem total_load_sublog (J : ℕ) (D : ℕ → ℕ)
    (hD : Tendsto (fun q : ℕ => (D q:ℝ)/Real.log q) atTop (𝓝 0)) :
    Tendsto (fun q : ℕ => ((2*D q+witnessCap J q+2*cap q:ℕ):ℝ)/Real.log q) atTop (𝓝 0) := by
  have h := (((hD.const_mul 2).add (completed_cap_sublog J)).add cap_sublog)
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards with q
  push_cast
  ring

#print axioms plane_core_threshold
#print axioms total_load_sublog
end Erdos1159.Colored
