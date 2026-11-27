import HardFamily
import NibbleAdaptive

namespace Erdos1159.PrefixBarrier
open Finset NibbleAdaptive
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [DecidableEq L]

/-- If the second layer is asked to take over at most t observed task lines
    on many samples, the first-layer class already contains a near-global
    solution. The first layer may be reselected separately on every sample. -/
theorem first_alone (H : Finset L) (a : L → Equiv.Perm (Fin q))
    (F : Finset (Equiv.Perm (Fin q))) (E : Finset (Finset L)) (m t r : ℕ)
    (legal : E⊆H.powersetCard m) (nonempty : E.Nonempty)
    (success : ∀ T∈E, ∃ f∈F, (missed T a f).card≤t)
    (hm : m≤H.card) (half : 2*r≤m) (quarter : 4*t≤m) (hr : 0<r) :
    ∃ f∈F, (r:ℝ)*((missed H a f).card:ℝ)/H.card ≤
      Real.log ((H.card.choose m:ℝ)/E.card) + Real.log (q.factorial:ℝ) + t*Real.log 4 := by
  classical
  let G := fun (f : Equiv.Perm (Fin q)) => H \ missed H a f
  have relation (T : Finset L) (sub : T⊆H) (f) : T \ G f = missed T a f := by
    ext l
    simp only [G,missed,mem_sdiff,mem_filter]
    by_cases h : l∈T <;> simp [h,show l∈T → l∈H from fun hl => sub hl]
  have solve (T) (h : T∈E) : ∃ f∈F, (T \ G f).card≤t := by
    simpa only [relation T (mem_powersetCard.mp (legal h)).1] using success T h
  obtain ⟨f,hf,z⟩ := HardFamily.robust_log H F G E m t r legal
    (fun _ _ => sdiff_subset _ _) solve nonempty hm half quarter hr
  rw [relation H Subset.rfl] at z
  have size : F.card≤q.factorial := by
    simpa [Fintype.card_perm] using (card_le_univ F)
  have pos : 0<(F.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨f,hf⟩
  have lg := Real.log_le_log pos (show (F.card:ℝ)≤q.factorial by exact_mod_cast size)
  exact ⟨f,hf,by linarith only [z,lg]⟩

#print axioms first_alone
end Erdos1159.PrefixBarrier
