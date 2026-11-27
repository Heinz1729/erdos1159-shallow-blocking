import SampleVariance
import ColoredPair

namespace Erdos1159.SampleReuse
open Finset GridRepair PencilKernel Colored
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

def load (a : L → Equiv.Perm (Fin q)) (S : Finset (Cell q)) (l : L) :=
  (S.filter (fun z => z∈graph (a l))).card

def potential (a : L → Equiv.Perm (Fin q)) (w : ℕ) (S : Finset (Cell q)) :=
  ∑ l, w^(load a S l)

def board (S : Finset (Cell q)) : Finset (Cell q) :=
  (S.image Prod.fst)ᶜ ×ˢ (S.image Prod.snd)ᶜ

theorem board_size (S : Finset (Cell q)) :
    (q-S.card)^2 ≤ (board S).card := by
  have h₁ : (S.image Prod.fst).card≤S.card := card_image_le
  have h₂ : (S.image Prod.snd).card≤S.card := card_image_le
  simp only [board,card_product,card_compl,Fintype.card_fin,sq]
  exact Nat.mul_le_mul (Nat.sub_le_sub_left h₁ _) (Nat.sub_le_sub_left h₂ _)

theorem fresh_at {S : Finset (Cell q)} {z : Cell q} (h : z∈board S) :
    z∉S ∧ ∀ u∈S, z.1≠u.1 ∧ z.2≠u.2 := by
  obtain ⟨x,y⟩ := mem_product.mp h
  have row : ∀ u∈S, z.1≠u.1 := fun u hu e => (mem_compl.mp x) (e ▸ mem_image_of_mem _ hu)
  have col : ∀ u∈S, z.2≠u.2 := fun u hu e => (mem_compl.mp y) (e ▸ mem_image_of_mem _ hu)
  exact ⟨fun hz => row z hz rfl,fun u hu => ⟨row u hu,col u hu⟩⟩

theorem insert_matching {S : Finset (Cell q)} {z : Cell q} (old : Matching S) (fz : z∈board S) :
    Matching (insert z S) := by
  have free := (fresh_at fz).2
  have one (h : Cell q → Fin q) (prev : ∀ i, (S.filter (fun v => h v=i)).card≤1)
      (no : ∀ u∈S, h z≠h u) (i) : ((insert z S).filter (fun v => h v=i)).card≤1 := by
    rw [filter_insert]
    split_ifs with p
    · have e : S.filter (fun v => h v=i)=∅ :=
        filter_eq_empty_iff.mpr fun x hx eq => no x hx (p.trans eq.symm)
      simp [e]
    · exact prev i
  intro i
  exact ⟨one Prod.fst (fun v => (old v).1) (fun _ h => (free _ h).1) i,
    one Prod.snd (fun v => (old v).2) (fun _ h => (free _ h).2) i⟩

/-- Enough unused, nearly typical cells remain even for an adversarial line pool. -/
theorem room_for_typical (a : L → Equiv.Perm (Fin q)) (R : Finset L) (S : Finset (Cell q))
    (η : ℝ) (b e : ℕ) (hp : 0<η) (hR : 0<R.card)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (mass : (q:ℝ)^3≤(e:ℝ)*η^2*R.card)
    (space : b*q+e ≤ (q-S.card)^2) :
    b*q ≤ (board S \ irregular R a η).card := by
  have bound := (crowd R a η hp.le unique hR).trans mass
  have rpos : (0:ℝ)<R.card := by exact_mod_cast hR
  have bp := (mul_le_mul_right rpos).mp bound
  have small : (irregular R a η).card ≤ e := by
    exact_mod_cast (mul_le_mul_right (pow_pos hp 2)).mp bp
  have cap := space.trans (board_size S)
  have cut := card_sdiff_add_card_inter (board S) (irregular R a η)
  have bounded := (card_le_card (inter_subset_right (board S) (irregular R a η))).trans small
  omega

theorem potential_step (a : L → Equiv.Perm (Fin q)) (S U : Finset (Cell q)) (b w : ℕ)
    (hq : 0<q) (hb : 0<b) (hw : 1≤w) (room : b*q≤U.card)
    (free : U⊆board S) :
    ∃ z∈U, b*potential a w (insert z S) ≤ (b+(w-1))*potential a w S := by
  classical
  let seen (z : Cell q) := ∑ l : L, if z∈graph (a l) then w^(load a S l) else 0
  have account : (∑ z∈U, seen z) ≤ q*potential a w S := by
    dsimp only [seen,potential]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro l _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have cap : (U.filter (fun z => z∈graph (a l))).card≤q := by
      exact (card_le_card (fun x hx => (mem_filter.mp hx).2)).trans_eq (graph_card (a l))
    exact Nat.mul_le_mul_right _ cap
  have someU := Finset.card_pos.mp ((Nat.mul_pos hb hq).trans_le room)
  obtain ⟨z,hz,cheap⟩ : ∃ z∈U, b*seen z≤potential a w S := by
    by_contra! none
    have strict := sum_lt_sum_of_nonempty someU none
    rw [sum_const,nsmul_eq_mul,← mul_sum] at strict
    have border := (Nat.mul_le_mul_left b account).trans_eq (Nat.mul_assoc _ _ _).symm
    exact strict.not_le (border.trans (Nat.mul_le_mul_right _ room))
  have newZ := (fresh_at (free hz)).1
  have form (l) : w^(load a (insert z S) l)=w^(load a S l)+(w-1)*(if z∈graph (a l) then w^(load a S l) else 0) := by
    unfold load
    rw [filter_insert]
    by_cases inL : z∈graph (a l)
    · have notin : z ∉ S.filter (fun v => v∈graph (a l)) := fun h => newZ (mem_filter.mp h).1
      simp only [inL,if_true,card_insert_of_not_mem notin,pow_succ]
      have ident : w-1+1=w := by omega
      calc
        _ = ((w-1)+1)*(w^(S.filter (fun v => v∈graph (a l))).card) := by rw [ident]; ring
        _ = _ := by ring
    · simp [inL]
  have change : potential a w (insert z S)=potential a w S+(w-1)*seen z := by
    simp only [potential,seen,form,sum_add_distrib,mul_sum]
  refine ⟨z,hz,?_⟩
  rw [change]
  nlinarith only [Nat.mul_le_mul_left (w-1) cheap]

#print axioms room_for_typical
#print axioms potential_step
end Erdos1159.SampleReuse
