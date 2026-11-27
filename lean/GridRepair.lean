import Repair
import Mathlib.Data.Fintype.Card

namespace Erdos1159.GridRepair
open Finset

abbrev Cell (q : ℕ) := Fin q × Fin q

/-- A non-axis line, written as its column in each row. -/
def graph {q : ℕ} (p : Equiv.Perm (Fin q)) : Finset (Cell q) :=
  univ.image (fun i => (i,p i))

@[simp] theorem mem_graph {q : ℕ} (p : Equiv.Perm (Fin q)) (x : Cell q) :
    x ∈ graph p ↔ p x.1 = x.2 := by
  rcases x with ⟨i,j⟩
  simp [graph]

theorem graph_card {q : ℕ} (p : Equiv.Perm (Fin q)) : (graph p).card = q := by
  have inj : Function.Injective (fun i : Fin q => (i,p i)) :=
    fun _ _ h => congrArg Prod.fst h
  simp [graph,card_image_of_injective _ inj]

abbrev sharesAxis {q : ℕ} (x y : Cell q) : Prop := x.1 = y.1 ∨ x.2 = y.2

/-- Each old cell excludes at most its unique row neighbour and its unique
    column neighbour from a candidate line. -/
theorem two_clashes {q : ℕ} (p : Equiv.Perm (Fin q)) (x : Cell q) :
    ((graph p).filter (sharesAxis x)).card ≤ 2 := by
  rcases x with ⟨r,c⟩
  let pair : Finset (Cell q) := {(r,p r),(p.symm c,c)}
  have sub : (graph p).filter (sharesAxis (r,c)) ⊆ pair := by
    rintro ⟨i,j⟩ h
    obtain ⟨onLine,axes⟩ := mem_filter.mp h
    have hij : p i = j := (mem_graph p _).mp onLine
    change r = i ∨ c = j at axes
    rcases axes with h | h
    · subst i
      simp [pair,hij]
    · have hi : p.symm c = i := by rw [h,← hij,p.symm_apply_apply]
      apply mem_insert_of_mem
      exact mem_singleton.mpr (Prod.ext hi.symm h.symm)
  exact (card_le_card sub).trans card_le_two

/-- Geometry-facing finite repair theorem. In a finite affine plane, two
    axes give row and column coordinates, so a non-axis line is a bijection.
    The only additional incidence hypothesis needed below is uniqueness of
    the row in which two different non-axis lines can meet. -/
theorem shallow_partial_matching {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (p : L → Equiv.Perm (Fin q)) (tasks : Finset L) (a b K : ℕ)
    (unique : ∀ t l, t ≠ l → ∀ i j,
      p t i = p l i → p t j = p l j → i = j)
    (ha : 1 ≤ a) (hb : 0 < b) (hK : 0 < K) (room : b + 2*tasks.card ≤ q)
    (budget : (b+(a-1))^tasks.card * Fintype.card L < b^tasks.card * a^K) :
    ∃ S : Finset (Cell q), S.card ≤ tasks.card ∧
      S ⊆ tasks.biUnion (fun l => graph (p l)) ∧
      (∀ t ∈ tasks, ∃ i, (i,p t i) ∈ S) ∧
      (∀ i, (S.filter (fun x => x.1 = i)).card ≤ min 1 K ∧
            (S.filter (fun x => x.2 = i)).card ≤ min 1 K) ∧
      (∀ l, (S.filter (fun x => p l x.1 = x.2)).card ≤ K) := by
  classical
  have inter (t : L) (_ : t ∈ tasks) (l : L) (_ : l ∈ (univ : Finset L))
      (hlt : l ≠ t) : ((graph (p t)).filter (· ∈ graph (p l))).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨tx,lx⟩ := mem_filter.mp hx
    obtain ⟨ty,ly⟩ := mem_filter.mp hy
    simp only [mem_graph] at tx lx ty ly
    have hi := unique t l (Ne.symm hlt) x.1 y.1 (tx.trans lx.symm) (ty.trans ly.symm)
    exact Prod.ext hi (tx.symm.trans ((congrArg (p t) hi).trans ty))
  obtain ⟨S,cnt,support,hit,comp,cap⟩ :=
    SparseRepair.capped tasks univ (fun l => graph (p l)) sharesAxis a b K ha hb
      (fun _ _ h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm))
      (fun t _ => (graph_card (p t)).symm ▸ room)
      (fun t _ x => two_clashes (p t) x) inter (by simpa using budget)
  refine ⟨S,cnt,support,?_,?_,?_⟩
  · intro t ht
    obtain ⟨⟨i,j⟩,chosen,onLine⟩ := hit t ht
    have eq : p t i = j := (mem_graph _ _).mp onLine
    exact ⟨i,eq.symm ▸ chosen⟩
  · intro i
    have bound (coord : Cell q → Fin q)
        (clash : ∀ x y, coord x = coord y → sharesAxis x y) :
        (S.filter (fun x => coord x = i)).card ≤ min 1 K := by
      have one : (S.filter (fun x => coord x = i)).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨hxS,xi⟩ := mem_filter.mp hx
        obtain ⟨hyS,yi⟩ := mem_filter.mp hy
        by_contra ne
        exact comp x hxS y hyS ne (clash x y (xi.trans yi.symm))
      exact le_min one (one.trans hK)
    exact ⟨bound Prod.fst (fun _ _ => Or.inl),bound Prod.snd (fun _ _ => Or.inr)⟩
  · intro l
    simpa only [mem_graph] using cap l (mem_univ l)

#print axioms graph_card
#print axioms two_clashes
#print axioms shallow_partial_matching
end Erdos1159.GridRepair
