import ReuseFrequency

namespace Erdos1159.Reuse
open Finset GridRepair PencilKernel Colored NibbleAdaptive NibbleLimit Handoff Filter Real
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- After an arbitrary fixed first matching, a positive proportion of
    samples of size floor(q/2)+floor(q/100000) of its true misses can
    be completely covered by a history-fresh shallow second matching. -/
theorem linear_sample_reuse :
    ∃ B : ℕ → ℕ, Tendsto (fun q : ℕ => (B q:ℝ)/log q) atTop (𝓝 0) ∧
    ∀ᶠ q : ℕ in atTop, ∀ {L : Type*} [Fintype L] [DecidableEq L]
      (a : L → Equiv.Perm (Fin q)) (H : Finset L) (bad : Fin q → Fin q → Prop) (g : ℕ),
      Fintype.card L≤q^2 → 12*q≤H.card → 8*g≤q →
      (∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) →
      (∀ l∈H, ∀ x, ¬bad x (a l x)) →
      (∀ x, (univ.filter (bad x)).card ≤ g) →
      (∀ y, (univ.filter (fun x => bad x y)).card ≤ g) →
      let m := q/2+q/100000
      H.card.choose m ≤ 5000*((H.powersetCard m).filter
        (fun T => ∃ j : Equiv.Perm (Fin q), (∀ x, ¬bad x (j x)) ∧
          (∀ l, (hits j (a l)).card<B q) ∧ (∀ l∈T, ∃ x, j x=a l x))).card := by
  classical
  obtain ⟨B,sublog,lim⟩ := reuse_limit 200000 (by decide)
  refine ⟨B,sublog,?_⟩
  filter_upwards [lim,eventually_ge_atTop 1000000] with q use hq
  intro L _ _ a H bad g mon size hist uniq clean row col
  let m := q/2+q/100000
  have freq := double_frequency a H m (by omega) size (by dsimp [m]; omega) (by dsimp [m]; omega) uniq
  apply freq.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro T ht
  obtain ⟨sample,richT⟩ := mem_filter.mp ht
  have ⟨sub,cardT⟩ := mem_powersetCard.mp sample
  let s := q/50000
  let b := q/100000
  let n := m-2*s
  have lower : (b+4*s)*q≤q^2/10000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<10000)).mpr
    have thin : 10000*(b+4*s)≤q := by dsimp [b,s]; omega
    nlinarith only [Nat.mul_le_mul_right q thin]
  have need : b*q+2*s*q+(s*2*q)/(0+1)≤(rich T a (2+0)).card := by
    norm_num
    apply le_trans _ (lower.trans richT)
    ring_nf
    rfl
  have cap : q≤200000*(q-2*(s+n)) := by dsimp [n,m,s]; omega
  have space : q≤200000*(q-(2*(g+1)+(s+n))) := by dsimp [n,m,s]; omega
  obtain ⟨j,fr,pk,cov,_⟩ := use a T bad s 2 0 b n g (by decide) (by dsimp [b]; omega)
    (by dsimp [b,s]; omega) mon need (by dsimp [n,s,m] at *; omega) cap space uniq
    (fun l h => clean l (sub h)) row col
  exact mem_filter.mpr ⟨sample,j,fr,pk,cov⟩

#print axioms linear_sample_reuse
end Erdos1159.Reuse
