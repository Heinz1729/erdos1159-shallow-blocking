import IncidenceBounds
import LocalLineBounds
import EmptyNumeric
import StandardPlane

/-! The explicit logarithmic blocking theorem for mathlib's abstract finite
projective planes. The last declaration has only the standard incidence and
finiteness typeclasses as assumptions. -/
namespace Erdos1159
open Finset
open scoped BigOperators
open Parameters

theorem Plane.blocking_of_order {q : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (G : Plane q P) (hq : 2 ≤ q) (hN : G.lines.card ≤ q^2+q+1)
    (hd : ∀ x : P, (G.lines.filter fun J => x ∈ J).card ≤ q+1) :
    ∃ S : Finset P, ∀ J ∈ G.lines, 1 ≤ (J ∩ S).card ∧ (J ∩ S).card ≤ t q := by
  classical
  by_cases hlarge : 64 ≤ q
  · have hp := probability_bounds hlarge
    have hp' : p q ≤ 1 := by linarith [hp.2]
    have ht := (le_t hq).1
    have he (J : G.lines) :
        trial univ (p q) (fun A => Trim.afterCut (fun i : G.lines => i.val) A (t q)
          (Trim.emptyIndicator J.val)) ≤ 3/(2*(q:ℝ)) := by
      apply (G.empty_line_envelope J (fun x _ => hd x) (t q) (K q) (by omega)
        (p q) (A0 q) hp.1 hp' (A0_nonneg q)
        (fun _ hk _ hn hn' w => private_excess hlarge hk hn hn' w)).trans
      exact empty_numeric hlarge
    have hc := line_count_budgets hlarge hN
    obtain ⟨S,_,hcap,hholes,hpot⟩ := Trim.plane_seed G univ (p q) hp.1 hp' (t q)
      (3/(2*(q:ℝ))) (4*A0 q) (8*(q:ℝ)) (20*(q:ℝ)*Real.exp (-64))
      (by positivity) (by positivity) (fun J _ => subset_univ J) he
      (full_clipped hlarge) hc.1 hc.2
    have hholes' : (G.holes S).card ≤ 8*q := by exact_mod_cast hholes
    obtain ⟨T,_,hT⟩ := G.complete_repair S (t q) hlarge ht hcap hholes' hpot
    exact ⟨T,hT⟩
  · refine ⟨univ,fun J hJ => ?_⟩
    simp only [inter_univ,G.line_card J hJ]
    exact ⟨by omega,small_order_cap hq (by omega)⟩

/-- Every finite projective plane of order q admits a blocking set whose
largest line intersection is at most ceil(e log q - log(log q)/2 + 64).
The intersection size is expressed using only the original incidence relation. -/
theorem projectivePlane_logarithmic_blocking (P L : Type*) [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] :
    let q := Configuration.ProjectivePlane.order P L
    ∃ S : Finset P, ∀ l : L,
      let m := Nat.card {x : P // x ∈ S ∧ x ∈ l}
      1 ≤ m ∧ m ≤ ⌈Real.exp 1 * Real.log (q : ℝ) -
        Real.log (Real.log (q : ℝ))/2 + 64⌉₊ := by
  classical
  letI := Fintype.ofFinite P
  letI := Fintype.ofFinite L
  let G := Standard.model P L
  obtain ⟨S,hS⟩ := G.blocking_of_order
    (Configuration.ProjectivePlane.one_lt_order P L) (Standard.lines_bound P L)
    (Standard.degree_bound P L)
  refine ⟨S,fun l => ?_⟩
  have h := hS _ (Standard.line_member P L l)
  have hcard : Nat.card {x : P // x ∈ S ∧ x ∈ l} = ((Standard.points P L l) ∩ S).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [and_comm]
  simpa only [hcard,Parameters.t,Parameters.L] using h

end Erdos1159

#print axioms Erdos1159.projectivePlane_logarithmic_blocking
