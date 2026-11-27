import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Deletion and repair in a finite incidence system

The witness lemmas use only the incidence property that two different lines
have at most one common point. The repair lemma takes an explicit point on
each uncovered line and a bound on the choices from other uncovered lines.
-/

namespace Erdos1159

open Finset

variable {P : Type*} [DecidableEq P]

/-- Selected base points choose distinct witness lines whenever each such line
intersects the base at most once. -/
theorem distinct_witness_count (base A : Finset P) (witness : P → Finset P)
    (hA : A ⊆ base) (hon : ∀ x ∈ A, x ∈ witness x)
    (hsingle : ∀ x ∈ A, (witness x ∩ base).card ≤ 1) :
    (A.image witness).card = A.card := by
  apply card_image_iff.mpr
  intro x hx y hy hxy
  apply card_le_one_iff.mp (hsingle x hx)
  · exact mem_inter.mpr ⟨hon x hx, hA hx⟩
  · exact mem_inter.mpr ⟨hxy.symm ▸ hon y hy, hA hy⟩

/-- Points shared with the base line or with a different witness line. -/
def sharedPoints (base M : Finset P) (witnesses : Finset (Finset P)) : Finset P :=
  (M ∩ base) ∪ (witnesses.erase M).biUnion (fun N => M ∩ N)

/-- The part of one witness line reserved exclusively for that witness. -/
def privatePoints (base M : Finset P) (witnesses : Finset (Finset P)) : Finset P :=
  M \ sharedPoints base M witnesses

theorem private_disjoint_base (base M : Finset P) (W : Finset (Finset P)) :
    Disjoint (privatePoints base M W) base := by
  refine disjoint_left.mpr fun x hx hbase => ?_
  obtain ⟨hM, hn⟩ := mem_sdiff.mp hx
  exact hn (mem_union_left _ (mem_inter.mpr ⟨hM, hbase⟩))

theorem private_disjoint_other (base M N : Finset P) (W : Finset (Finset P))
    (hne : N ≠ M) (hN : N ∈ W) : Disjoint (privatePoints base M W) N := by
  refine disjoint_left.mpr fun x hx hxn => ?_
  obtain ⟨hM, hn⟩ := mem_sdiff.mp hx
  apply hn
  exact mem_union_right _ (mem_biUnion.mpr ⟨N, mem_erase.mpr ⟨hne,hN⟩,
    mem_inter.mpr ⟨hM,hxn⟩⟩)

theorem private_pairwise_disjoint (base M N : Finset P) (W : Finset (Finset P))
    (hne : N ≠ M) (hN : N ∈ W) :
    Disjoint (privatePoints base M W) (privatePoints base N W) :=
  (private_disjoint_other base M N W hne hN).mono_right (sdiff_subset N _)

/-- At most one point is lost per other witness and one more on the base. -/
theorem shared_card_le (base M : Finset P) (W : Finset (Finset P))
    (hM : M ∈ W) (hbase : (M ∩ base).card ≤ 1)
    (hinter : ∀ N ∈ W, N ≠ M → (M ∩ N).card ≤ 1) :
    (sharedPoints base M W).card ≤ W.card := by
  have h := card_biUnion_le_card_mul (W.erase M) (fun N => M ∩ N) 1
    (fun N hN => hinter N (mem_erase.mp hN).2 (mem_erase.mp hN).1)
  simp only [Nat.mul_one] at h
  have hcard := card_erase_add_one hM
  have hu := card_union_le (M ∩ base) ((W.erase M).biUnion fun N => M ∩ N)
  unfold sharedPoints
  omega

/-- The same loss bound applies to the selected points on a heavy line. -/
theorem selected_private_loss (base M S : Finset P) (W : Finset (Finset P))
    (hM : M ∈ W) (hbase : (M ∩ base).card ≤ 1)
    (hinter : ∀ N ∈ W, N ≠ M → (M ∩ N).card ≤ 1) :
    (S ∩ M).card ≤ (S ∩ privatePoints base M W).card + W.card := by
  have incl : S ∩ M ⊆ (S ∩ privatePoints base M W) ∪ sharedPoints base M W := by
    intro x hx
    obtain ⟨hs,hm⟩ := mem_inter.mp hx
    by_cases h : x ∈ sharedPoints base M W
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_inter.mpr ⟨hs, mem_sdiff.mpr ⟨hm,h⟩⟩)
  exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (shared_card_le base M W hM hbase hinter) _))

/-- Upper and lower line-intersection bounds after adding one chosen point per hole.
The parameter `k` includes room for a line's own choice. Collisions are allowed. -/
theorem repair_lines (lines holes : Finset (Finset P)) (T : Finset P)
    (choosePoint : Finset P → P) (t k : ℕ)
    (hcap : ∀ L ∈ lines, (L ∩ T).card ≤ t)
    (hcovered : ∀ L ∈ lines, L ∉ holes → (L ∩ T).Nonempty)
    (hchoose : ∀ M ∈ holes, choosePoint M ∈ M)
    (hload : ∀ L ∈ lines, ((holes.erase L).filter (fun M => choosePoint M ∈ L)).card < k) :
    ∀ L ∈ lines, 1 ≤ (L ∩ (T ∪ holes.image choosePoint)).card ∧
      (L ∩ (T ∪ holes.image choosePoint)).card ≤ t + k := by
  intro L hL
  constructor
  · apply card_pos.mpr
    by_cases hl : L ∈ holes
    · exact ⟨choosePoint L, mem_inter.mpr ⟨hchoose L hl,
        mem_union_right _ (mem_image_of_mem _ hl)⟩⟩
    · obtain ⟨x,hx⟩ := hcovered L hL hl
      exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_union_left _ (mem_inter.mp hx).2⟩⟩
  · let other := (holes.erase L).filter (fun M => choosePoint M ∈ L)
    have hincl : L ∩ holes.image choosePoint ⊆ insert (choosePoint L) (other.image choosePoint) := by
      intro x hx
      obtain ⟨hxL,himg⟩ := mem_inter.mp hx
      obtain ⟨M,hM,rfl⟩ := mem_image.mp himg
      by_cases eq : M = L
      · simp [eq]
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr
          ⟨mem_erase.mpr ⟨eq,hM⟩,hxL⟩))
    have hother : other.card < k := hload L hL
    have hnew : (L ∩ holes.image choosePoint).card ≤ k := by
      have h1 := (card_le_card hincl).trans (card_insert_le _ _)
      have h2 : (other.image choosePoint).card ≤ other.card := card_image_le
      omega
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans (Nat.add_le_add (hcap L hL) hnew)

#print axioms distinct_witness_count
#print axioms private_pairwise_disjoint
#print axioms selected_private_loss
#print axioms repair_lines

end Erdos1159
