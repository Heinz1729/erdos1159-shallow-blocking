import SparseGainExamples
import ColoredPair

namespace Erdos1159.Reuse
open Finset GridRepair PencilKernel Colored
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

def cross (x : Cell q) :=
  (({x.1} : Finset (Fin q)) ×ˢ univ) ∪ (univ ×ˢ ({x.2} : Finset (Fin q)))

theorem cross_size (x : Cell q) : (cross x).card≤2*q := by
  simpa [cross,two_mul] using card_union_le
    (({x.1} : Finset (Fin q)) ×ˢ (univ : Finset (Fin q)))
    ((univ : Finset (Fin q)) ×ˢ ({x.2} : Finset (Fin q)))

/-- Intersections with registered tasks are charged with a multiplicity
    threshold, permitting a new witness to reuse a point on old tasks. -/
theorem too_many_old (a : L → Equiv.Perm (Fin q)) (U : Finset L) (u : ℕ) :
    (rich U a (u+1)).card ≤ U.card*q/(u+1) := by
  classical
  let P := rich U a (u+1)
  have high (x) (hx : x∈P) : u+1≤(through U (BoardLines a) x).card := (mem_filter.mp hx).2
  have count : (∑ z∈P, (through U (BoardLines a) z).card) ≤ U.card*q := by
    calc
      _ = ∑ z∈P, ∑ l∈U, if z∈graph (a l) then 1 else 0 := by simp [through,BoardLines,Finset.sum_boole]
      _ = ∑ l∈U, ∑ z∈P, if z∈graph (a l) then 1 else 0 := sum_comm
      _ ≤ ∑ _l∈U, q := by
        apply sum_le_sum
        intro l _
        simp only [Finset.sum_boole,filter_mem_eq_inter,Nat.cast_id]
        exact (card_le_card (inter_subset_right _ _)).trans_eq (graph_card _)
      _ = _ := by simp
  have bound : P.card*(u+1) ≤ ∑ z∈P, (through U (BoardLines a) z).card := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum high
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (bound.trans count)

def loads (a : L → Equiv.Perm (Fin q)) (S : Finset (Cell q)) (l : L) :=
  (S.filter (fun z => a l z.1=z.2)).card

def potential (a : L → Equiv.Perm (Fin q)) (S : Finset (Cell q)) (w : ℕ) :=
  ∑ l : L, w^(loads a S l)

/-- Even on an arbitrary rich-cell pool, no monitoring line occupies more
    than q cells. This is enough for the exponential load potential. -/
theorem choose_light (a : L → Equiv.Perm (Fin q)) (S B : Finset (Cell q)) (w b : ℕ)
    (hq : 0<q) (hb : 0<b) (hw : 1≤w) (space : b*q≤B.card) (apart : Disjoint S B) :
    ∃ z∈B, b*potential a (insert z S) w ≤ (b+(w-1))*potential a S w := by
  classical
  let cost (z : Cell q) := ∑ l : L, if a l z.1=z.2 then w^(loads a S l) else 0
  have total : ∑ z∈B, cost z ≤ q*potential a S w := by
    dsimp [cost,potential]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro l _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply Nat.mul_le_mul_right
    apply (card_le_card (show B.filter (fun z => a l z.1=z.2) ⊆ graph (a l) from
      fun z hz => (mem_graph _ _).mpr (mem_filter.mp hz).2)).trans_eq (graph_card _)
  have bn := card_pos.mp (lt_of_lt_of_le (Nat.mul_pos hb hq) space)
  obtain ⟨z,hz,sz⟩ : ∃ z∈B, b*cost z≤potential a S w := by
    by_contra! no
    have H := sum_lt_sum_of_nonempty bn no
    rw [sum_const,nsmul_eq_mul,←mul_sum] at H
    have u := Nat.mul_le_mul_left b total
    have v := Nat.mul_le_mul_right (potential a S w) space
    nlinarith only [H,u,v]
  have fresh : z∉S := fun h => disjoint_left.mp apart h hz
  have update : potential a (insert z S) w = potential a S w + (w-1)*cost z := by
    unfold potential
    dsimp [cost]
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro l _
    by_cases hit : a l z.1=z.2
    · have h : z∉S.filter (fun y => a l y.1=y.2) := fun p => fresh (mem_filter.mp p).1
      simp only [loads,filter_insert,hit,if_true,card_insert_of_not_mem h,pow_succ]
      have one : w-1+1=w := by omega
      nlinarith only [congrArg (fun u => u*w^(S.filter (fun y => a l y.1=y.2)).card) one]
    · simp [loads,filter_insert,hit]
  refine ⟨z,hz,?_⟩
  rw [update]
  exact (show b*(potential a S w+(w-1)*cost z)=b*potential a S w+(w-1)*(b*cost z) by ring).le.trans
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ sz) _).trans_eq (by ring))

end Erdos1159.Reuse
