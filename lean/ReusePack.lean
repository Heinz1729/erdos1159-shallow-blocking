import ReuseCount

namespace Erdos1159.Reuse
open Finset GridRepair PencilKernel Colored
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

/-- Disjoint owners for the registered tasks, with exactly d per witness. -/
def Registered (a : L → Equiv.Perm (Fin q)) (S : Finset (Cell q)) (U : Finset L) (d : ℕ) : Prop :=
  ∃ batch : Cell q → Finset L,
    (∀ z∈S, batch z ⊆ through U (BoardLines a) z ∧ (batch z).card=d) ∧
    (∀ x∈S, ∀ y∈S, x≠y → Disjoint (batch x) (batch y))

/-- Each of s shallow witnesses takes responsibility for d different
    tasks which were not assigned to earlier witnesses. Unassigned extra
    hits are welcome. The same point may lie on up to u already assigned
    tasks without being excluded from the next choice. -/
theorem pack (a : L → Equiv.Perm (Fin q)) (T : Finset L) (s d u b w K : ℕ)
    (hq : 0<q) (hd : 0<d) (hb : 0<b) (hw : 1≤w)
    (richness : b*q+2*s*q+(s*d*q)/(u+1) ≤ (rich T a (d+u)).card)
    (budget : (b+(w-1))^s * Fintype.card L < b^s*w^K) :
    ∃ S : Finset (Cell q), ∃ U ⊆ T,
      S.card=s ∧ U.card=s*d ∧ Matching S ∧
      S⊆T.biUnion (BoardLines a) ∧ (∀ l∈U, ∃ z∈S, z∈graph (a l)) ∧
      (∀ l, loads a S l<K) ∧ Registered a S U d := by
  classical
  have go : ∀ i≤s, ∃ S : Finset (Cell q), ∃ U ⊆ T,
      S.card=i ∧ U.card=i*d ∧ Matching S ∧
      S⊆T.biUnion (BoardLines a) ∧ (∀ l∈U, ∃ z∈S, z∈graph (a l)) ∧
      b^i*potential a S w ≤ (b+(w-1))^i*Fintype.card L ∧ Registered a S U d := by
    intro i
    induction i with
    | zero => intro _; exact ⟨∅,∅,by simp,by simp,by simp,by simp [Matching],by simp,by simp,by simp [potential,loads],fun _ => ∅,by simp,by simp⟩
    | succ i ih =>
      intro lim
      have is : i≤s := by omega
      obtain ⟨S,U,inside,sz,num,axes,supp,covered,pot,batch,own,exclusive⟩ := ih is
      let banned := S.biUnion cross ∪ rich U a (u+1)
      let B := rich T a (d+u) \ banned
      have axisN : (S.biUnion cross).card≤2*s*q := by
        have h := card_biUnion_le_card_mul S cross (2*q) (fun x _ => cross_size x)
        rw [sz] at h
        exact h.trans ((Nat.mul_le_mul_right _ is).trans_eq (by ring))
      have oldN : (rich U a (u+1)).card ≤ (s*d*q)/(u+1) := by
        have z := too_many_old a U u
        rw [num] at z
        exact z.trans (Nat.div_le_div_right (Nat.mul_le_mul_right q (Nat.mul_le_mul_right d is)))
      have badN := (card_union_le (S.biUnion cross) (rich U a (u+1))).trans (Nat.add_le_add axisN oldN)
      have hsplit := card_sdiff_add_card_inter (rich T a (d+u)) banned
      have intN := card_le_card (inter_subset_right (rich T a (d+u)) banned)
      have room : b*q≤B.card := by
        dsimp only [B,banned]
        dsimp only [banned] at intN hsplit
        omega
      have allowed (z) (hz : z∈B) (x) (hx : x∈S) : x.1≠z.1 ∧ x.2≠z.2 := by
        have no := (mem_sdiff.mp hz).2
        constructor <;> intro eq <;> apply no <;> apply mem_union_left <;> apply mem_biUnion.mpr <;>
          exact ⟨x,hx,by simp [cross,eq]⟩
      have apart : Disjoint S B := disjoint_left.mpr (fun x hx z => (allowed x z x hx).1 rfl)
      obtain ⟨z,hz,step⟩ := choose_light a S B w b hq hb hw room apart
      have newZ : z∉S := fun h => disjoint_left.mp apart h hz
      let C := through T (BoardLines a) z
      have low : (through U (BoardLines a) z).card≤u := by
        have no := (mem_sdiff.mp hz).2
        by_contra! more
        exact no (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,more⟩))
      have cap : d+u≤C.card := (mem_filter.mp (mem_sdiff.mp hz).1).2
      have hCU : C∩U = through U (BoardLines a) z := by
        ext l
        by_cases h : l∈U
        · simp [C,through,h,inside h]
        · simp [C,through,h]
      have cut := card_sdiff_add_card_inter C U
      rw [hCU] at cut
      obtain ⟨W,sub,size⟩ := le_card_iff_exists_subset_card.mp (show d≤(C \ U).card by omega)
      have lw {l} (hl : l∈W) : l∈T ∧ z∈graph (a l) := mem_filter.mp (mem_sdiff.mp (sub hl)).1
      have dw : Disjoint U W := disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (sub k)).2 h)
      have matched (p : Cell q → Fin q) (no : ∀ x∈S, p x≠p z)
          (old : ∀ x, (S.filter (fun v => p v=x)).card≤1) (x : Fin q) :
          ((insert z S).filter (fun v => p v=x)).card≤1 := by
        by_cases eq : p z=x
        · have empty : S.filter (fun v => p v=x)=∅ := by
            apply filter_eq_empty_iff.mpr
            intro v hv e
            exact no v hv (e.trans eq.symm)
          simp [filter_insert,eq,empty]
        · simpa [filter_insert,eq] using old x
      refine ⟨insert z S,U∪W,union_subset inside (fun l hl => (lw hl).1),by simp [newZ,sz],
        by rw [card_union_of_disjoint dw,num,size]; ring,?_,?_,?_,?_,?_⟩
      · intro x
        exact ⟨matched Prod.fst (fun v hv => (allowed z hz v hv).1) (fun j => (axes j).1) x,
          matched Prod.snd (fun v hv => (allowed z hz v hv).2) (fun j => (axes j).2) x⟩
      · apply insert_subset_iff.mpr
        obtain ⟨l,hl⟩ := card_pos.mp (by omega : 0<W.card)
        exact ⟨mem_biUnion.mpr ⟨l,(lw hl).1,(lw hl).2⟩,supp⟩
      · intro l hl
        rcases mem_union.mp hl with hu|hw'
        · obtain ⟨x,hx,h⟩ := covered l hu
          exact ⟨x,mem_insert_of_mem hx,h⟩
        · exact ⟨z,mem_insert_self _ _,(lw hw').2⟩
      · have one := Nat.mul_le_mul_left (b^i) step
        have two := Nat.mul_le_mul_left (b+(w-1)) pot
        rw [pow_succ,pow_succ]
        nlinarith only [one,two]
      · let batch' := fun x => if x=z then W else batch x
        have old (x) (hx : x∈S) : batch' x=batch x := if_neg (show x≠z from fun e => newZ (e ▸ hx))
        have fresh : batch' z=W := if_pos rfl
        have smaller (x) (hx : x∈S) : batch x ⊆ U := (own x hx).1.trans (filter_subset _ _)
        refine ⟨batch',?_,?_⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl|h
          · rw [fresh]
            exact ⟨fun l hl => mem_filter.mpr ⟨mem_union_right _ hl,(lw hl).2⟩,size⟩
          · rw [old _ h]
            exact ⟨fun l hl => mem_filter.mpr ⟨mem_union_left _ (smaller x h hl),
              (mem_filter.mp ((own _ h).1 hl)).2⟩,(own _ h).2⟩
        · intro x hx y hy ne
          rcases mem_insert.mp hx with rfl|h <;> rcases mem_insert.mp hy with rfl|k
          · exact (ne rfl).elim
          · rw [fresh,old _ k]
            exact dw.symm.mono_right (smaller _ k)
          · rw [old _ h,fresh]
            exact dw.mono_left (smaller _ h)
          · rw [old _ h,old _ k]
            exact exclusive _ h _ k ne
  obtain ⟨S,U,inside,sz,num,axes,supp,covered,pot,registered⟩ := go s le_rfl
  refine ⟨S,U,inside,sz,num,axes,supp,covered,?_,registered⟩
  intro l
  have one : w^(loads a S l)≤potential a S w :=
    single_le_sum (f:=fun m => w^(loads a S m)) (fun _ _ => Nat.zero_le _) (mem_univ l)
  by_contra! high
  have top := (Nat.pow_le_pow_right hw high).trans one
  exact (not_lt_of_ge ((Nat.mul_le_mul_left (b^s) top).trans pot)) budget

#print axioms pack
end Erdos1159.Reuse
