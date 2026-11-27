import HandoffBatch

namespace Erdos1159.Handoff
open Finset GridRepair NibbleAdaptive NibbleCompletion HistoryWindows
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [DecidableEq L]

/-- The first full matching is fixed before the user names the new tasks. -/
theorem finish_prefix (T M : Finset L) (a : L → Equiv.Perm (Fin q))
    (bad : Fin q → Fin q → Prop) (f : Equiv.Perm (Fin q)) (g r w b₂ K c₂ k₂ : ℕ)
    (hw : 1≤w) (hb : 0<b₂)
    (linear : ∀ t∈T, ∀ l∈M, t≠l → ∀ x y, a t x=a l x → a t y=a l y → x=y)
    (reserve : ∀ t∈T, b₂+2*r ≤ ((graph (a t)).filter (fun z => ¬bad z.1 z.2)).card)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (rem : (missed T a f).card≤r)
    (potential : ∀ i≤r, (b₂+(w-1))^i * M.card < b₂^i * w^K)
    (hall : 2*(g+1)+r≤q) (capacity : c₂+k₂+2*(g+1)+r≤q+1)
    (peak : M.card*q.choose k₂ < c₂^k₂) :
    ∃ j : Equiv.Perm (Fin q), (∀ x, ¬bad x (j x) ∧ f x≠j x) ∧
      (∀ l∈M, (hits j (a l)).card < K+k₂) ∧ (∀ t∈T, ∃ x, f x=a t x ∨ j x=a t x) := by
  classical
  let R := missed T a f
  let next := fun x y => bad x y ∨ y=f x
  have available (t) (ht : t∈R) : b₂+2*R.card≤((graph (a t)).filter (fun z => ¬next z.1 z.2)).card := by
    obtain ⟨old,skip⟩ := mem_filter.mp ht
    have diff : b₂+2*R.card≤b₂+2*r := Nat.add_le_add_left (Nat.mul_le_mul_left 2 rem) _
    apply (diff.trans (reserve t old)).trans
    apply card_le_card
    intro z hz
    obtain ⟨zline,hz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨zline,fun v => v.elim hz (fun e => skip z.1 (e.symm.trans ((mem_graph _ _).mp zline).symm))⟩
  have rows (x : Fin q) : (univ.filter (next x)).card≤g+1 := by
    have sub : univ.filter (next x) ⊆ univ.filter (bad x) ∪ {f x} := by
      intro y hy
      exact (mem_filter.mp hy).2.elim (fun v => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,v⟩))
        (fun v => mem_union_right _ (mem_singleton.mpr v))
    simpa using ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right (row x) _)
  have cols (y : Fin q) : (univ.filter (fun x => next x y)).card≤g+1 := by
    have sub : univ.filter (fun x => next x y) ⊆ univ.filter (fun x => bad x y) ∪ {f.symm y} := by
      intro x hx
      exact (mem_filter.mp hx).2.elim (fun v => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,v⟩))
        (fun v => mem_union_right _ (mem_singleton.mpr (f.injective (v.symm.trans (f.apply_symm_apply y).symm))))
    simpa using ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right (col y) _)
  have rem' : R.card≤r := rem
  obtain ⟨j,clean,hitsR,capJ⟩ := batch_full R M a next (g+1) w b₂ K c₂ k₂ hw hb
    (fun t ht => linear t (mem_filter.mp ht).1) (fun t ht => by convert available t ht using 1; congr)
    (potential _ rem') (fun x => by convert rows x using 1; congr)
    (fun y => by convert cols y using 1; congr) (by omega) (by omega) peak
  refine ⟨j,fun x => ⟨fun v => clean x (Or.inl v),fun e => clean x (Or.inr e.symm)⟩,capJ,?_⟩
  intro t ht
  by_cases h : ∃ x, f x=a t x
  · obtain ⟨x,h⟩ := h
    exact ⟨x,Or.inl h⟩
  · obtain ⟨x,h⟩ := hitsR t (mem_filter.mpr ⟨ht,fun x e => h ⟨x,e⟩⟩)
    exact ⟨x,Or.inr h⟩

/-- Commit to the first layer without knowing the second-stage input. All
    later task lists with a small *actual* residual are covered in full. -/
theorem universal_prefix (H M : Finset L) (a : L → Equiv.Perm (Fin q))
    (bad : Fin q → Fin q → Prop) (g d b c k u r w b₂ K c₂ k₂ : ℕ)
    (hw : 1≤w) (hb : 0<b₂)
    (linear : ∀ t∈H, ∀ l∈M, t≠l → ∀ x y, a t x=a l x → a t y=a l y → x=y)
    (usable : ∀ t∈H, d≤(univ.filter (fun x => ¬bad x (a t x))).card)
    (reserve : ∀ t∈H, b₂+2*r ≤ ((graph (a t)).filter (fun z => ¬bad z.1 z.2)).card)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room : b+2*(g+1)+2≤q) (cap : c+k+2*g≤q+1)
    (budget : H.card*(q^2)^d*c^k < (u+1)*(q^2+b)^d*(c^k-M.card*q.choose k))
    (potential : ∀ i≤r, (b₂+(w-1))^i * M.card < b₂^i * w^K)
    (hall : 2*(g+1)+r≤q) (capacity : c₂+k₂+2*(g+1)+r≤q+1)
    (peak : M.card*q.choose k₂ < c₂^k₂) :
    ∃ f : Equiv.Perm (Fin q), (∀ x, ¬bad x (f x)) ∧
      (∀ l∈M, (hits f (a l)).card<k) ∧ (missed H a f).card≤u ∧
      ∀ T⊆H, (missed T a f).card≤r →
        ∃ j : Equiv.Perm (Fin q), (∀ x, ¬bad x (j x) ∧ f x≠j x) ∧
          (∀ l∈M, (hits j (a l)).card<K+k₂) ∧ (∀ t∈T, ∃ x, f x=a t x ∨ j x=a t x) := by
  obtain ⟨f,hf,low,miss⟩ := window_gain H a bad d usable M (fun l x => a l x) g b c k u
    row col (by simpa using room) (by simpa using cap) (by simpa using budget)
  exact ⟨f,hf,low,miss,fun T h rem => finish_prefix T M a bad f g r w b₂ K c₂ k₂ hw hb
    (fun t ht => linear t (h ht)) (fun t ht => reserve t (h ht)) row col rem potential hall capacity peak⟩

#print axioms universal_prefix
end Erdos1159.Handoff
