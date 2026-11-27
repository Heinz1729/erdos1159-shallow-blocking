import ReuseDensity

namespace Erdos1159.Reuse
open Finset GridRepair PencilKernel Colored NibbleAdaptive NibbleLimit Handoff Filter Real
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Every actual residual of size at least 4q admits a fresh full second
    layer with floor(q/64) witnesses. Each witness is responsible for
    floor(|T|/(4q)) tasks, with disjoint ownership between witnesses. -/
theorem bulk_reuse :
    ∃ B : ℕ → ℕ, Tendsto (fun q : ℕ => (B q:ℝ)/log q) atTop (𝓝 0) ∧
    ∀ᶠ q : ℕ in atTop, ∀ {L : Type*} [Fintype L] [DecidableEq L]
      (a : L → Equiv.Perm (Fin q)) (T : Finset L) (bad : Fin q → Fin q → Prop) (g : ℕ),
      Fintype.card L≤q^2 → 4*q≤T.card → 8*g≤q →
      (∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) →
      (∀ l∈T, ∀ x, ¬bad x (a l x)) →
      (∀ x, (univ.filter (bad x)).card ≤ g) →
      (∀ y, (univ.filter (fun x => bad x y)).card ≤ g) →
      ∃ j : Equiv.Perm (Fin q), (∀ x, ¬bad x (j x)) ∧ (∀ l, (hits j (a l)).card<B q) ∧
        ∃ S : Finset (Cell q), ∃ U⊆T, S.card=q/64 ∧ U.card=(q/64)*(T.card/(4*q)) ∧
          (∀ z∈S, j z.1=z.2) ∧ (∀ l∈U, ∃ z∈S, z∈graph (a l)) ∧ Registered a S U (T.card/(4*q)) := by
  classical
  refine ⟨fun q => witnessCap 4 q+cap q,completed_cap_sublog 4,?_⟩
  filter_upwards [uniform_budgets 4 (by decide),eventually_ge_atTop 64] with q limits hq
  intro L _ _ a T bad g mon size hist unique clean row col
  let s := q/64
  let d := T.card/(4*q)
  have sp : 0<s := Nat.div_pos (by omega) (by decide)
  have dp : 0<d := Nat.div_pos size (by omega)
  have s64 : s*64≤q := Nat.div_mul_le_self _ _
  have d4 : d*(4*q)≤T.card := Nat.div_mul_le_self _ _
  have centers := many_centers a T (d+d) (by omega) (by omega) (by nlinarith only [d4]) unique
  have late : (s*d*q)/(d+1)≤s*q := by
    apply Nat.div_le_of_le_mul
    nlinarith
  have sq8 : 8*(4*s*q)≤q^2 := by nlinarith only [Nat.mul_le_mul_right q s64]
  have many : s*q+2*s*q+(s*d*q)/(d+1)≤(rich T a (d+d)).card := by
    nlinarith only [centers,late,sq8]
  obtain ⟨S,U,inside,sz,num,mat,supp,hit,capS,reg⟩ := pack a T s d d s (base q) (witnessCap 4 q)
    (by omega) dp sp (by dsimp [base]; omega) many
    (witness_budget q s s 4 _ (by omega) sp (by omega) mon)
  obtain ⟨_,_,_,hall,space,tail⟩ := limits s g 0 (Fintype.card L) (by omega) mon (by omega) (by omega)
  obtain ⟨j,fresh,fixed,peak⟩ := fill a S bad g (witnessCap 4 q) (donors 4 q) (cap q) mat
    (fun z hz => by
      obtain ⟨l,hl,onLine⟩ := mem_biUnion.mp (supp hz)
      exact (mem_graph _ _).mp onLine ▸ clean l hl z.1) (fun l => (capS l).le) row col
    (by omega) (by omega) tail
  exact ⟨j,fresh,peak,S,U,inside,sz,num,fixed,hit,reg⟩

#print axioms bulk_reuse
end Erdos1159.Reuse
