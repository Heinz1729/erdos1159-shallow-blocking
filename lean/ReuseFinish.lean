import ReusePack
import ColoredBudget

namespace Erdos1159.Reuse
open Finset GridRepair PencilKernel Colored NibbleAdaptive NibbleLimit Handoff Filter Real
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

/-- The forbidden board can include the already fixed first matching;
    a genuinely missed task avoids that matching automatically. -/
theorem reuse_finish (a : L → Equiv.Perm (Fin q)) (T : Finset L) (bad : Fin q → Fin q → Prop)
    (s d u b w K n v w' K' g c k : ℕ)
    (hq : 0<q) (hd : 0<d) (hb : 0<b) (hw : 1≤w) (hv : 0<v) (hw' : 1≤w')
    (richness : b*q+2*s*q+(s*d*q)/(u+1) ≤ (rich T a (d+u)).card)
    (budget : (b+(w-1))^s * Fintype.card L < b^s*w^K)
    (tailTasks : T.card≤s*d+n)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (clean : ∀ l∈T, ∀ x, ¬bad x (a l x))
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room : v+2*(n+s)≤q)
    (reservePot : ∀ i≤n, (v+(w'-1))^i*Fintype.card L < v^i*w'^K')
    (hall : 2*g+(s+n)≤q) (space : c+k+2*g+(s+n)≤q+1)
    (tail : Fintype.card L*q.choose k<c^k) :
    ∃ j : Equiv.Perm (Fin q), (∀ x, ¬bad x (j x)) ∧
      (∀ l, (hits j (a l)).card<K+K'+k) ∧
      (∀ l∈T, ∃ x, j x=a l x) ∧
      ∃ S : Finset (Cell q), ∃ U⊆T, S.card=s ∧ U.card=s*d ∧
        (∀ z∈S, j z.1=z.2) ∧ (∀ l∈U, ∃ z∈S, z∈graph (a l)) ∧ Registered a S U d := by
  classical
  obtain ⟨S,U,hUT,sz,num,mat,supp,hit,cap,reg⟩ := pack a T s d u b w K hq hd hb hw richness budget
  let R := T \ U
  have rn : R.card≤n := by dsimp [R]; rw [card_sdiff hUT,num]; omega
  obtain ⟨V,vn,matching,support,covered,low⟩ := reserve a R S w' v K' mat unique hw' hv
    (by omega) (reservePot _ rn)
  have safe (z : Cell q) (hz : z∈T.biUnion (BoardLines a)) : ¬bad z.1 z.2 := by
    obtain ⟨l,hl,pt⟩ := mem_biUnion.mp hz
    exact (mem_graph _ _).mp pt ▸ clean l hl z.1
  have safeV (z) (hz : z∈V) : ¬bad z.1 z.2 := by
    obtain ⟨l,hl,pt⟩ := mem_biUnion.mp (support hz)
    exact safe z (mem_biUnion.mpr ⟨l,(mem_sdiff.mp hl).1,pt⟩)
  have cap2 (l) : ((S∪V).filter (fun z => a l z.1=z.2)).card≤K+K' := by
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add (cap l).le (low l))
  have total := card_union_le S V
  obtain ⟨j,fresh,fixed,peak⟩ := fill a (S∪V) bad g (K+K') c k matching
    (fun z hz => (mem_union.mp hz).elim (fun h => safe z (supp h)) (safeV z)) cap2
    row col (by omega) (by omega) tail
  refine ⟨j,fresh,peak,?_,S,U,hUT,sz,num,fun z hz => fixed z (mem_union_left _ hz),hit,reg⟩
  intro l hl
  by_cases uL : l∈U
  · obtain ⟨z,hz,pt⟩ := hit l uL
    exact ⟨z.1,(fixed z (mem_union_left _ hz)).trans ((mem_graph _ _).mp pt).symm⟩
  · obtain ⟨z,hz,pt⟩ := covered l (mem_sdiff.mpr ⟨hl,uL⟩)
    exact ⟨z.1,(fixed z (mem_union_right _ hz)).trans ((mem_graph _ _).mp pt).symm⟩

/-- All numerical switching and weight thresholds disappear at large order.
    The rich cells are measured on the *actual* first-layer residual. -/
theorem reuse_limit (J : ℕ) (jp : 0<J) :
    ∃ B : ℕ → ℕ, Tendsto (fun q : ℕ => (B q:ℝ)/log q) atTop (𝓝 0) ∧
    ∀ᶠ q : ℕ in atTop, ∀ {L : Type*} [Fintype L] [DecidableEq L]
      (a : L → Equiv.Perm (Fin q)) (T : Finset L) (bad : Fin q → Fin q → Prop)
      (s d u b n g : ℕ), 0<d → 0<b → s≤J*b → Fintype.card L≤q^2 →
      b*q+2*s*q+(s*d*q)/(u+1) ≤ (rich T a (d+u)).card →
      T.card≤s*d+n → q≤J*(q-2*(s+n)) → q≤J*(q-(2*(g+1)+(s+n))) →
      (∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) →
      (∀ l∈T, ∀ x, ¬bad x (a l x)) →
      (∀ x, (univ.filter (bad x)).card ≤ g) →
      (∀ y, (univ.filter (fun x => bad x y)).card ≤ g) →
      ∃ j : Equiv.Perm (Fin q), (∀ x, ¬bad x (j x)) ∧
        (∀ l, (hits j (a l)).card<B q) ∧ (∀ l∈T, ∃ x, j x=a l x) ∧
        ∃ S : Finset (Cell q), ∃ U⊆T, S.card=s ∧ U.card=s*d ∧
          (∀ z∈S, j z.1=z.2) ∧ (∀ l∈U, ∃ z∈S, z∈graph (a l)) ∧ Registered a S U d := by
  classical
  let B := fun q => witnessCap J q+witnessCap J q+cap q
  have one := completed_cap_sublog J
  have part : Tendsto (fun q : ℕ => (witnessCap J q:ℝ)/log q) atTop (𝓝 0) := by
    have zz := one.sub cap_sublog
    simpa [add_div] using zz
  refine ⟨B,?_,?_⟩
  · have z := part.add one
    simpa [B,add_div,add_assoc] using z
  filter_upwards [uniform_budgets J jp,eventually_ge_atTop 2] with q limits hq
  intro L _ _ a T bad s d u b n g hd hb sb mon many rem rroom hroom uniq clean row col
  obtain ⟨vpos,width,pot,hall,space,peak⟩ := limits (s+n) g n (Fintype.card L)
    (by omega) mon rroom hroom
  exact reuse_finish a T bad s d u b (base q) (witnessCap J q) n (q-2*(s+n))
    (base q) (witnessCap J q) g (donors J q) (cap q) (by omega) hd hb (by dsimp [base]; omega)
    vpos (by dsimp [base]; omega) many (witness_budget q s b J _ hq hb sb mon) rem uniq
    clean row col (by omega) pot (by omega) (by omega) peak

#print axioms reuse_finish
#print axioms reuse_limit
end Erdos1159.Reuse
