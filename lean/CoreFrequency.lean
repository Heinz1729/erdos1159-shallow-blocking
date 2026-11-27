import HardFamily
import GeometryPair

namespace Erdos1159.CoreFrequency
open Finset Configuration
open ProjectivePlane (order)
attribute [local instance] Classical.propDecidable
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

noncomputable def traceLines (H : Finset L) (W : Finset P) : Finset L :=
  H.filter (fun l => ∃ p ∈ W, p ∈ l)

theorem trace_size (H : Finset L) (W : Finset P) :
    (traceLines H W).card ≤ W.card*(order P L+1) := by
  classical
  let pencil (p : P) := univ.filter (fun l : L => p ∈ l)
  have incl : traceLines H W ⊆ W.biUnion pencil := by
    intro l hl
    obtain ⟨p,hp,pl⟩ := (mem_filter.mp hl).2
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,pl⟩⟩
  exact (card_le_card incl).trans ((card_biUnion_le).trans_eq (by
    simp [pencil,GeometryPair.pencil_size,Nat.mul_comm]))

noncomputable def compressible (H : Finset L) (s m : ℕ) : Finset (Finset L) := by
  classical
  exact (H.powersetCard m).filter fun T => ∃ W ∈ (univ : Finset P).powersetCard s,
    T ⊆ traceLines H W

/-- The success rate of an exact small-pencil-cover argument on any actual pool
    of lines, including the true empty lines of a fixed removable seed. -/
theorem frequency (H : Finset L) (s m : ℕ) (room : s*(order P L+1)≤H.card) :
    (compressible (P:=P) H s m).card * H.card^m ≤
      (Fintype.card P).choose s * (H.card.choose m) * (s*(order P L+1))^m := by
  classical
  let Wset := (univ : Finset P).powersetCard s
  have incl : compressible (P:=P) H s m ⊆ Wset.biUnion (fun W => (traceLines H W).powersetCard m) := by
    intro T hT
    obtain ⟨legal,W,hW,hw⟩ := mem_filter.mp hT
    exact mem_biUnion.mpr ⟨W,hW,mem_powersetCard.mpr ⟨hw,(mem_powersetCard.mp legal).2⟩⟩
  have raw : (compressible (P:=P) H s m).card ≤ (Fintype.card P).choose s * (s*(order P L+1)).choose m := by
    calc
      _ ≤ _ := (card_le_card incl).trans card_biUnion_le
      _ ≤ ∑ _W ∈ Wset, (s*(order P L+1)).choose m := by
        apply sum_le_sum
        intro W hw
        rw [card_powersetCard]
        have bound := trace_size H W
        rw [(mem_powersetCard.mp hw).2] at bound
        exact Nat.choose_le_choose m bound
      _ = _ := by simp [Wset]
  have frac := HardFamily.choose_fraction H.card (s*(order P L+1)) m room
  calc
    _ ≤ _ := Nat.mul_le_mul_right (H.card^m) raw
    _ = (Fintype.card P).choose s * (H.card^m * (s*(order P L+1)).choose m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left ((Fintype.card P).choose s) frac
    _ = _ := by ring

#print axioms frequency

/-- Even an allowance of t arbitrary outliers has a controlled cost.
    The family counts distinct tasks and the core may depend on the input. -/
theorem approximate_frequency (H : Finset L) (s m t r : ℕ)
    (hm : m≤H.card) (half : 2*r≤m) (quarter : 4*t≤m) (room : s*(order P L+1)≤H.card) :
    let E := (H.powersetCard m).filter (fun T => ∃ W∈(univ : Finset P).powersetCard s,
      (T \ traceLines H W).card≤t)
    E.card*H.card^r ≤ H.card.choose m*(Fintype.card P).choose s*4^t*(s*(order P L+1))^r := by
  classical
  dsimp only
  let pool := (univ : Finset P).powersetCard s
  let E := (H.powersetCard m).filter (fun T => ∃ W∈pool, (T \ traceLines H W).card≤t)
  have up (W) (hW : W∈pool) : (traceLines H W).card≤s*(order P L+1) := by
    have z := trace_size H W
    rwa [(mem_powersetCard.mp hW).2] at z
  have h := HardFamily.robust_power H pool (traceLines H) E m t r (s*(order P L+1))
    (filter_subset _ _) (fun _ _ => filter_subset _ _) up
    (fun _ h => (mem_filter.mp h).2) hm half quarter room
  simpa only [E,pool,card_powersetCard,card_univ] using h

#print axioms approximate_frequency
end Erdos1159.CoreFrequency
