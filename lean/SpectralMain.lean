import HistorySpectral
import HistorySpectralThreshold
import HistoryLimit

namespace Erdos1159.SpectralMain
open Filter Finset Real Configuration GeometryPair HistoryLimit NibbleLimit
open ProjectivePlane (order)
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable
universe u v

theorem with_threshold (g t d h : ℕ → ℕ) (ρ ε : ℝ)
    (sparse : ρ<1/2) (eps : 0<ε)
    (history : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 ρ))
    (depth : Tendsto (fun n : ℕ => (d n:ℝ)/n) atTop (𝓝 (1-ρ)))
    (threshold : ∀ᶠ n in atTop,g n<t n ∧ d n+t n≤n+1 ∧ 0<h n)
    (few : Tendsto (fun n : ℕ => ((n^2*g n/(t n-g n)^2 : ℕ):ℝ)/h n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
      [Fintype P] [Fintype L], order P L=n → ∀ (F : Frame P L) (T : Finset (Across F))
      (bad : P → Prop), h n≤T.card →
      (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) → l ≠ F.horizon →
        (univ.filter (fun p : P => p ∈ l ∧ p ∉ F.horizon ∧ bad p)).card ≤ g n) →
      ∃ A B : Finset P, A.card=n ∧ B.card=n ∧ Disjoint A B ∧
        (∀ p ∈ A ∪ B, p ∉ F.horizon ∧ ¬bad p) ∧
        (∀ l : L, (A.filter (fun p => p ∈ l)).card < cap n ∧
          (B.filter (fun p => p ∈ l)).card < cap n) ∧
        (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) →
          (A.filter (fun p => p ∈ l)).card ≤ 1 ∧ (B.filter (fun p => p ∈ l)).card ≤ 1) ∧
        ((T.filter (fun l => ∀ p ∈ A ∪ B, p ∉ l.val)).card : ℝ) ≤
          T.card*(exp (-2*(1-2*ρ)*(1-ρ))+ε) := by
  classical
  let m := fun n : ℕ => n^2-n
  have mon : ∀ᶠ n in atTop,m n≤1*n^2 := eventually_of_forall (fun n => by dsimp [m]; omega)
  have par := (parameters g m 1 ρ sparse history mon).1
  have lim := (fractional_factors g m d 1 ρ (1-ρ) sparse history mon depth).2
  have ep : 0<ε/2 := by linarith
  filter_upwards [par,lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ ep)),
    few.eventually (gt_mem_nhds ep),threshold,eventually_ge_atTop 1] with n room frac exc ht np
  intro P L _ _ _ _ ord F T bad size axis
  let b := choicesB (g n) n
  let c := choicesC (g n) n
  obtain ⟨r,s,one,two,_,bound⟩ := rounded n T.card (m n) (d n) b c (cap n) (by omega) room.2.2.2 room.2.2.1
  obtain ⟨A,B,As,Bs,dis,clean,low,ax,_,rem⟩ :=
    HistorySpectral.spectral_exchange F T bad (g n) (t n) (d n) b c (cap n) r s
      (by dsimp [cap]; omega) ht.1 (by rw [ord]; exact ht.2.1) axis
      (by rw [ord]; exact room.1) (by rw [ord]; exact room.2.1)
      (by simpa only [ord,m] using one) (by simpa only [ord,m] using two)
  rw [ord] at As Bs rem
  refine ⟨A,B,As,Bs,dis,clean,low,ax,?_⟩
  let miss := (T.filter (fun l => ∀ p ∈ A ∪ B, p ∉ l.val)).card
  have cert : (miss:ℝ) ≤ s+((n^2*g n/(t n-g n)^2 : ℕ):ℝ) := by exact_mod_cast rem
  have hp : (0:ℝ)<h n := by exact_mod_cast ht.2.2
  have szreal : (h n:ℝ) ≤ T.card := by exact_mod_cast size
  have err := ((div_lt_iff hp).mp exc).le.trans (mul_le_mul_of_nonneg_left szreal ep.le)
  have main := bound.trans (mul_le_mul_of_nonneg_left frac.le (Nat.cast_nonneg T.card))
  change (miss:ℝ) ≤ _
  linarith

#print axioms with_threshold
/-- Uniform two-layer repair for arbitrary tasks and arbitrary physical
    histories. No clean-line or auxiliary threshold premise remains. -/
theorem projective_history_exchange (g h : ℕ → ℕ) (ρ ε : ℝ)
    (below : ρ<1/2) (eps : 0<ε)
    (density : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 ρ))
    (relative : Tendsto (fun n : ℕ => (g n:ℝ)/h n) atTop (𝓝 0))
    (positive : ∀ᶠ n in atTop,0<h n) :
    ∀ᶠ n in atTop, ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
      [Fintype P] [Fintype L], order P L=n → ∀ (F : Frame P L) (T : Finset (Across F))
      (bad : P → Prop), h n≤T.card →
      (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) → l ≠ F.horizon →
        (univ.filter (fun p : P => p ∈ l ∧ p ∉ F.horizon ∧ bad p)).card ≤ g n) →
      ∃ A B : Finset P, A.card=n ∧ B.card=n ∧ Disjoint A B ∧
        (∀ p ∈ A ∪ B, p ∉ F.horizon ∧ ¬bad p) ∧
        (∀ l : L, (A.filter (fun p => p ∈ l)).card < cap n ∧
          (B.filter (fun p => p ∈ l)).card < cap n) ∧
        (∀ l : L, (F.r ∈ l ∨ F.c ∈ l) →
          (A.filter (fun p => p ∈ l)).card ≤ 1 ∧ (B.filter (fun p => p ∈ l)).card ≤ 1) ∧
        ((T.filter (fun l => ∀ p ∈ A ∪ B, p ∉ l.val)).card : ℝ) ≤
          T.card*(exp (-2*(1-2*ρ)*(1-ρ))+ε) := by
  let v := fun n => HistorySpectralThreshold.cutSize n (g n) (h n)
  let d := fun n => HistorySpectralThreshold.depth n (g n) (h n)
  obtain ⟨strict,budget,_,deep,few⟩ :=
    HistorySpectralThreshold.spectral_threshold g h ρ (by linarith) density relative
  apply with_threshold g v d h ρ ε below eps density deep _ few
  filter_upwards [budget,positive] with n z hp
  exact ⟨strict n,z.le,hp⟩

#print axioms projective_history_exchange
end Erdos1159.SpectralMain
