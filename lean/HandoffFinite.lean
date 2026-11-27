import HandoffPlane

namespace Erdos1159.Handoff
open Finset Configuration GeometryPair
open ProjectivePlane (order)
attribute [local instance] Classical.propDecidable

/-- A single worst-case check certifies the potential at every residual size. -/
theorem potential_down (b w K m i r : ℕ) (hi : i≤r)
    (z : (b+(w-1))^r*m < b^r*w^K) : (b+(w-1))^i*m < b^i*w^K := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  apply Nat.lt_of_mul_lt_mul_left (a:=b^j)
  calc
    b^j*((b+(w-1))^i*m) ≤ (b+(w-1))^j*((b+(w-1))^i*m) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (b+(w-1))^(i+j)*m := by rw [pow_add]; ring
    _ < b^(i+j)*w^K := z
    _ = b^j*(b^i*w^K) := by rw [pow_add]; ring

private theorem choose16 : Nat.choose 4096 16=291339937586349069006561576229371654777732864 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos 16)
  rw [←Nat.descFactorial_eq_factorial_mul_choose]
  decide

private theorem choose20 : Nat.choose 4096 20=693261050732587070301839658269856922260865184520784896 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos 20)
  rw [←Nat.descFactorial_eq_factorial_mul_choose]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem numerator :
    ((30001*1800+1601*40000)*(4096^2)^4096)*4075^16 <
    (1601*30001)*(4096^2+4086)^4096*(4075^16-(4096^2-4096)*Nat.choose 4096 16) := by rw [choose16]; decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem sparse_numerator :
    (5000*(4096^2)^4096)*4075^16 <
    1901*(4096^2+4086)^4096*(4075^16-(4096^2-4096)*Nat.choose 4096 16) := by rw [choose16]; decide

/-- A second, surplus-capacity check with no optional tasks. -/
theorem numerical_5000 :
    (5000*(4096^2)^4096)*4075^16 <
      1901*(4096^2+4086)^4096*(4075^16-(4096^2-4096)*Nat.choose 4096 16) ∧
    (∀ i≤1900, (296+(4-1))^i*(4096^2-4096) < 296^i*4^32) ∧
    (4096^2-4096)*Nat.choose 4096 20 < 2169^20 :=
  ⟨sparse_numerator,fun i hi => potential_down 296 4 32 _ i 1900 hi (by decide),by rw [choose20]; decide⟩

variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
set_option maxRecDepth 32768

/-- Two fresh full layers in any plane of order 4096. Every one of up to 1800
    compulsory tasks is witnessed; at most 30000 of up to 40000 optional
    tasks stay empty, with every line having at most 15+37 new points. -/
theorem plane_4096 (F : Frame P L) (size : order P L=4096)
    (T O : Finset (Across F)) (bad : P → Prop) (t : T.card≤1800) (o : O.card≤40000)
    (untouched : ∀ l∈T∪O, ∀ p : P, p∉F.horizon → p∈l.val → ¬bad p)
    (history : ∀ l : L, (F.r∈l ∨ F.c∈l) → l≠F.horizon →
      (univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad p)).card ≤ 3) :
    ∃ A B : Finset P, A.card=4096 ∧ B.card=4096 ∧ Disjoint A B ∧
      (∀ p∈A∪B, p∉F.horizon ∧ ¬bad p) ∧
      (∀ l : L, (A.filter (fun p => p∈l)).card<16 ∧ (B.filter (fun p => p∈l)).card<38) ∧
      (∀ l : L, (F.r∈l ∨ F.c∈l) → (A.filter (fun p => p∈l)).card≤1 ∧
        (B.filter (fun p => p∈l)).card≤1) ∧
      (∀ t∈T, ∃ p∈A∪B, p∈t.val) ∧
      (O.filter (fun l => ∀ p∈A∪B, p∉l.val)).card≤30000 := by
  classical
  have budget :
      (((30000+1)*T.card+(1600+1)*O.card)*(4096^2)^4096)*4075^16 <
      ((1600+1)*(30000+1))*(4096^2+4086)^4096*(4075^16-(4096^2-4096)*Nat.choose 4096 16) :=
    lt_of_le_of_lt (b:=((30001*1800+1601*40000)*(4096^2)^4096)*4075^16)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.add_le_add (Nat.mul_le_mul_left _ t) (Nat.mul_le_mul_left _ o)))) numerator
  simpa only [size] using plane_handoff F T O bad 3 4086 4075 16 1600 30000 4 896 18 2469 20
    (by decide) (by decide) (by decide) (by decide) untouched history
    (by rw [size]) (by rw [size]) (by rw [size])
    (by simpa only [size] using budget)
    (fun i hi => by rw [size]; exact potential_down 896 4 18 _ _ 1600 hi (by decide))
    (by rw [size]; decide) (by rw [size]) (by rw [size,choose20]; decide)

#print axioms numerical_5000
#print axioms plane_4096
end Erdos1159.Handoff
