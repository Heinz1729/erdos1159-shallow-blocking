import SampleProductive
import HandoffLimit

namespace Erdos1159.SampleReuse
open Finset GridRepair PencilKernel Colored NibbleAdaptive
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

/-- Freeze a productive core and complete it to a fresh, shallow full
    permutation. The forbidden board may contain the already fixed first layer. -/
theorem completed (a : L → Equiv.Perm (Fin q)) (H : Finset L) (bad : Fin q→Fin q→Prop)
    (η : ℝ) (s b e w K g c k : ℕ) (hq : 1<q) (he : 0<η) (h1 : η<1)
    (hb : 0<b) (hw : 1<w)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (space : b*q+e+q*g≤(q-s)^2)
    (mass : (q:ℝ)^3≤(e:ℝ)*η^2*((1-(1+η)/q)^s*H.card))
    (peak : (b+(w-1))^s*Fintype.card L < b^s*w^K)
    (row : ∀ x, (univ.filter (bad x)).card≤g) (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (hall : 2*g+s≤q) (fillRoom : c+k+2*g+s≤q+1) (tail : Fintype.card L*q.choose k<c^k) :
    ∃ S : Finset (Cell q), ∃ R : Finset L, ∃ f : Equiv.Perm (Fin q), ∃ W : Cell q → Finset L,
      S.card=s ∧ Trace a H η S R ∧ Matching S ∧
      (∀ x, ¬bad x (f x)) ∧ (∀ z∈S, f z.1=z.2) ∧
      (∀ l, (hits f (a l)).card<K+k) ∧
      (∀ z∈S, W z⊆H \ R ∧ (∀ l∈W z, z∈graph (a l)) ∧ (1-η)*(R.card:ℝ)≤(q:ℝ)*(W z).card) ∧
      (∀ z∈S, ∀ v∈S, z≠v → Disjoint (W z) (W v)) ∧
      (1-(1+η)/q)^s*(H.card:ℝ)≤R.card ∧ (R.card:ℝ)≤(1-(1-η)/q)^s*H.card ∧
      missed H a f⊆R := by
  classical
  let Z : Finset (Cell q) := univ.filter (fun z => bad z.1 z.2)
  have cardZ : Z.card≤q*g := by
    calc
      Z.card = ∑ z : Cell q, if bad z.1 z.2 then 1 else 0 := by rw [←sum_filter]; simp [Z]
      _ = ∑ x : Fin q, (univ.filter (bad x)).card := by rw [Fintype.sum_prod_type];congr 1;funext x;rw [←sum_filter];simp
      _ ≤ ∑ _x : Fin q, g := sum_le_sum (fun x _ => row x)
      _ = q*g := by simp
  obtain ⟨S,R,sz,mat,run,lower,upper,avoid,cap⟩ := productive Z a H η s b e w K hq he h1 hb hw unique
    ((Nat.add_le_add_left cardZ _).trans space) mass peak
  obtain ⟨W,contained,inc,gain,apart⟩ := assignments a H η h1.le run
  have clean (z) (hz : z∈S) : ¬bad z.1 z.2 := by simpa [Z] using avoid z hz
  have marks (l) : (S.filter (fun z => a l z.1=z.2)).card≤K := by
    simpa only [load,GridRepair.mem_graph] using (cap l).le
  obtain ⟨f,good,fix,shallow⟩ := fill a S bad g K c k mat clean marks row col (sz.symm ▸ hall) (sz.symm ▸ fillRoom) tail
  refine ⟨S,R,f,W,sz,run,mat,good,fix,shallow,fun z hz => ⟨contained z hz,inc z hz,gain z hz⟩,
    apart,lower,upper,?_⟩
  intro l hl
  obtain ⟨lh,miss⟩ := mem_filter.mp hl
  apply ((true_residual a H η run).2 l).mpr
  exact ⟨lh,fun z hz onL => miss z.1 ((fix z hz).trans ((GridRepair.mem_graph _ _).mp onL).symm)⟩

#print axioms completed
end Erdos1159.SampleReuse
