import Mathlib.Combinatorics.Configuration
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact quadratic variation of pencil weights in a projective plane and a
safe joint-repair criterion for an arbitrary line-load potential. -/
namespace Erdos1159.JointRepair
open Finset Configuration
open scoped BigOperators
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

noncomputable def flag (x : P) (l : L) : ℝ := by
  classical
  exact if x ∈ l then 1 else 0

noncomputable def gain (w : L → ℝ) (x : P) : ℝ := ∑ l : L, w l * flag x l

private theorem col_sum (l : L) :
    ∑ x : P, flag x l = (ProjectivePlane.order P L : ℝ)+1 := by
  classical
  have h : (univ.filter fun x : P => x ∈ l).card = ProjectivePlane.order P L + 1 := by
    calc
      _ = Fintype.card {x : P // x ∈ l} := by simp [Fintype.card_subtype]
      _ = _ := by rw [← Nat.card_eq_fintype_card]; exact ProjectivePlane.pointCount_eq P l
  calc
    _ = ((univ.filter fun x : P => x ∈ l).card : ℝ) := by
      unfold flag
      rw [← sum_filter]
      simp
    _ = _ := by exact_mod_cast h

private theorem col_inner [DecidableEq L] (i j : L) :
    ∑ x : P, flag x i * flag x j = 1+(if i=j then (ProjectivePlane.order P L : ℝ) else 0) := by
  classical
  by_cases e : i=j
  · subst j
    have h (x : P) : flag x i * flag x i = flag x i := by
      unfold flag
      split_ifs <;> norm_num
    simp_rw [h]
    simp [col_sum,add_comm]
  · obtain ⟨p,hp,hunique⟩ := HasPoints.existsUnique_point P L i j e
    have h (x : P) : flag x i * flag x j = if x = p then 1 else 0 := by
      unfold flag
      split_ifs <;> simp_all
    simp [h,e]

theorem gain_sum (w : L → ℝ) :
    ∑ x : P, gain w x = ((ProjectivePlane.order P L : ℝ)+1)*(∑ l, w l) := by
  unfold gain
  rw [sum_comm]
  simp_rw [← mul_sum, col_sum]
  rw [← sum_mul, mul_comm]

theorem gain_squares (w : L → ℝ) :
    ∑ x : P, (gain w x)^2 =
      (∑ l : L, w l)^2 + (ProjectivePlane.order P L : ℝ)*(∑ l : L, (w l)^2) := by
  classical
  let q : ℝ := ProjectivePlane.order P L
  have exp (x : P) : (gain w x)^2 =
      ∑ i : L, ∑ j : L, (w i * w j)*(flag x i * flag x j) := by
    unfold gain
    simp only [sq, sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have tog (i j : L) :
      ∑ x : P, (w i*w j)*(flag x i*flag x j) =
        w i*w j + (if j=i then q*(w i)^2 else 0) := by
    rw [← mul_sum,col_inner]
    dsimp [q]
    by_cases h : i=j
    · subst j; simp; ring
    · simp [h,Ne.symm h]
  simp_rw [exp]
  rw [sum_comm]
  calc
    _ = ∑ i : L, ∑ j : L, (w i*w j + (if j=i then q*(w i)^2 else 0)) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [tog]
    _ = _ := by
      simp [sum_add_distrib,←mul_sum,←sum_mul,q,sq]

noncomputable def avg (w : L → ℝ) : ℝ :=
  ((ProjectivePlane.order P L : ℝ)+1)*(∑ i, w i)/(Fintype.card P : ℝ)

noncomputable def scatter (w : L → ℝ) : ℝ :=
  (ProjectivePlane.order P L : ℝ)*((∑ i, (w i)^2)-(∑ i, w i)^2/(Fintype.card P : ℝ))

theorem pencil_variance (w : L → ℝ) :
    ∑ x : P, (gain w x - avg (P:=P) w)^2 = scatter (P:=P) w := by
  classical
  let N : ℝ := Fintype.card P
  let q : ℝ := ProjectivePlane.order P L
  let W : ℝ := ∑ i, w i
  let U : ℝ := ∑ i, (w i)^2
  let m : ℝ := avg (P:=P) w
  have hcard : N = q^2+q+1 := by
    dsimp [N,q]
    exact_mod_cast ProjectivePlane.card_points P L
  have hN : 0 < N := by
    have hq : 0 ≤ q := Nat.cast_nonneg _
    nlinarith [sq_nonneg q]
  have ex (x : P) : (gain w x-m)^2 = (gain w x)^2 - (2*m)*gain w x + m^2 := by ring
  change (∑ x : P, (gain w x-m)^2) = q*(U-W^2/N)
  simp_rw [ex]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,gain_sum,gain_squares]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  change W^2+q*U-2*m*((q+1)*W)+N*m^2 = _
  have hm : m = (q+1)*W/N := rfl
  rw [hm]
  field_simp [ne_of_gt hN]
  rw [hcard]
  ring

private theorem total_centered (w : L → ℝ) :
    ∑ x : P, (gain w x - avg (P:=P) w) = 0 := by
  classical
  rw [sum_sub_distrib,gain_sum]
  have hp : 0 < Fintype.card P := by rw [ProjectivePlane.card_points P L]; omega
  simp [avg, nsmul_eq_mul]
  field_simp [show (Fintype.card P : ℝ) ≠ 0 by exact_mod_cast ne_of_gt hp]

/-- Spectral mixing for any real line weights and any eligible subset of
points. The finite-population factor (1 - |T|/N) is retained. -/
theorem gain_discrepancy (w : L → ℝ) (T : Finset P) :
    (∑ x ∈ T, (gain w x - avg (P:=P) w))^2 ≤
      ((T.card : ℝ)*(1-(T.card:ℝ)/(Fintype.card P : ℝ)))*scatter (P:=P) w := by
  classical
  let n : ℝ := Fintype.card P
  let k : ℝ := T.card
  let b : ℝ := k/n
  let f := fun x : P => if x ∈ T then (1:ℝ) else 0
  let z := fun x : P => gain w x - avg (P:=P) w
  have hn' : 0 < Fintype.card P := by rw [ProjectivePlane.card_points P L]; omega
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hn'
  have hf : ∑ x : P, f x = k := by
    dsimp [f,k]; rw [←sum_filter]; simp
  have hprod : ∑ x : P, (f x-b)*z x = ∑ x ∈ T, z x := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ←mul_sum, show ∑ x : P, z x = 0 from total_centered w]
    simp only [mul_zero,sub_zero]
    dsimp [f]
    simp_rw [ite_mul,one_mul,zero_mul]
    rw [←sum_filter]
    simp
  have hx (x : P) : (f x-b)^2 = (1-2*b)*f x+b^2 := by
    dsimp [f]; split_ifs <;> ring
  have hnorm : ∑ x : P, (f x-b)^2 = k*(1-b) := by
    simp_rw [hx]
    rw [sum_add_distrib,←mul_sum,hf]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change (1-2*b)*k+n*b^2=_
    dsimp [b]
    field_simp [ne_of_gt hn]
    ring
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset P) (fun x => f x-b) z
  rw [hprod,hnorm,show ∑ x : P, (z x)^2 = scatter (P:=P) w from pencil_variance w] at h
  exact h

theorem exists_high_gain (w : L → ℝ) (T : Finset P) (d : ℝ)
    (hmean : d < avg (P:=P) w)
    (hsize : (1-(T.card:ℝ)/(Fintype.card P : ℝ))*scatter (P:=P) w
              < (T.card : ℝ)*(avg (P:=P) w-d)^2) :
    ∃ x ∈ T, d < gain w x := by
  classical
  by_contra! h
  let m := avg (P:=P) w
  let u : ℝ := ∑ x ∈ T, (gain w x-m)
  let k : ℝ := T.card
  have uk : u ≤ k*(d-m) := by
    calc
      u ≤ ∑ _x ∈ T, (d-m) := sum_le_sum fun i hi => sub_le_sub_right (h i hi) _
      _ = _ := by simp [k,nsmul_eq_mul]
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hkpos : 0 < k := by
    by_contra! hk'
    have he : k=0 := le_antisymm hk' hk
    have hs : 0 ≤ scatter (P:=P) w := by
      rw [←pencil_variance]; exact sum_nonneg fun _ _ => sq_nonneg _
    change (1-k/_)*scatter (P:=P) w < k*(m-d)^2 at hsize
    simp [he] at hsize
    linarith
  have ha : 0 ≤ k*(m-d) := mul_nonneg hk (sub_nonneg.mpr hmean.le)
  have hb : k*(m-d) ≤ -u := by linarith [mul_sub k d m,mul_sub k m d]
  have sqle := mul_self_le_mul_self ha hb
  have disc := gain_discrepancy w T
  change u^2 ≤ (k*(1-k/(Fintype.card P : ℝ)))*scatter (P:=P) w at disc
  have bounds := mul_lt_mul_of_pos_left hsize hkpos
  change k*((1-k/(Fintype.card P : ℝ))*scatter (P:=P) w) < k*(k*(m-d)^2) at bounds
  nlinarith only [sqle,disc,bounds]

noncomputable def load (S : Finset P) (l : L) : ℕ := by
  classical
  exact (S.filter fun x => x ∈ l).card

noncomputable def energy (φ : ℕ → ℝ) (S : Finset P) : ℝ :=
  ∑ l : L, φ (load S l)

noncomputable def weights (φ : ℕ → ℝ) (S : Finset P) (l : L) : ℝ :=
  φ (load S l)-φ (load S l+1)

noncomputable def legal (t : ℕ) (S : Finset P) : Finset P := by
  classical
  exact univ.filter fun x => x ∉ S ∧ ∀ l : L, x ∈ l → load S l < t

@[simp] theorem mem_legal (t : ℕ) (S : Finset P) (x : P) :
    x ∈ legal (L:=L) t S ↔ x ∉ S ∧ ∀ l : L, x ∈ l → load S l < t := by
  classical
  simp [legal]

private theorem load_insert [DecidableEq P] {x : P} (S : Finset P) (hx : x ∉ S) (l : L)
    [Decidable (x ∈ l)] :
    load (insert x S) l = if x ∈ l then load S l+1 else load S l := by
  classical
  unfold load
  by_cases h : x ∈ l
  · simp [filter_insert,h,card_insert_of_not_mem, hx]
  · simp [filter_insert,h]

theorem energy_insert [DecidableEq P] (φ : ℕ → ℝ) (S : Finset P) (x : P) (hx : x ∉ S) :
    energy (L:=L) φ S - energy (L:=L) φ (insert x S) = gain (weights (L:=L) φ S) x := by
  classical
  unfold energy gain
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  by_cases h : x ∈ l <;> simp [load_insert S hx l,weights,flag,h]

/-- A finite, simultaneous cap-preserving repair step for any line-load
potential. Taking phi(h)=1[h=0]+lambda*1[t≤h] values holes and saturated lines. -/
theorem safe_joint_repair [DecidableEq P] (t : ℕ) (φ : ℕ → ℝ) (S : Finset P) (d : ℝ)
    (hc : ∀ l : L, load S l ≤ t) :
    let T := legal (L:=L) t S
    let w := weights (L:=L) φ S
    d < avg (P:=P) w →
    (1-(T.card:ℝ)/(Fintype.card P : ℝ))*scatter (P:=P) w <
      (T.card : ℝ)*(avg (P:=P) w-d)^2 →
    ∃ x ∉ S, (∀ l : L, load (insert x S) l ≤ t) ∧
      d < energy (L:=L) φ S - energy (L:=L) φ (insert x S) := by
  classical
  intro T w hm hv
  obtain ⟨x,hx,hs⟩ := exists_high_gain w T d hm hv
  obtain ⟨hxS,hsafe⟩ := (mem_legal (L:=L) t S x).mp hx
  refine ⟨x,hxS,?_,?_⟩
  · intro l
    rw [load_insert S hxS l]
    split_ifs with h
    · exact hsafe l h
    · exact hc l
  · rwa [energy_insert φ S x hxS]

noncomputable def countWhere (S : Finset P) (pred : ℕ → Prop) : ℕ := by
  classical
  exact (univ.filter fun l : L => pred (load S l)).card

private theorem sum_ind (S : Finset P) (pred : ℕ → Prop) [DecidablePred pred] :
    (∑ l : L, if pred (load S l) then (1:ℝ) else 0) = countWhere (L:=L) S pred := by
  classical
  rw [←sum_filter]
  simp [countWhere]
  congr 1
  ext l
  simp

def holeFull (t : ℕ) (fee : ℝ) (h : ℕ) : ℝ :=
  (if h=0 then 1 else 0)+fee*(if t ≤ h then 1 else 0)

theorem holeFull_energy (t : ℕ) (fee : ℝ) (S : Finset P) :
    energy (L:=L) (holeFull t fee) S =
      countWhere (L:=L) S (·=0) + fee*countWhere (L:=L) S (t ≤ ·) := by
  unfold energy holeFull
  rw [sum_add_distrib,←mul_sum,sum_ind S (·=0),sum_ind S (t ≤ ·)]

private theorem holeFull_weight (t : ℕ) (ht : 2 ≤ t) (fee : ℝ) (S : Finset P) (l : L) :
    weights (holeFull t fee) S l =
      (if load S l=0 then 1 else 0) - fee*(if load S l+1=t then 1 else 0) := by
  dsimp [weights,holeFull]
  split_ifs <;> first | contradiction | (exfalso; omega) | ring

private theorem sum_holeFull_weights (t : ℕ) (ht : 2 ≤ t) (fee : ℝ) (S : Finset P) :
    ∑ l : L, weights (holeFull t fee) S l =
      countWhere (L:=L) S (·=0) - fee*countWhere (L:=L) S (fun h => h+1=t) := by
  simp_rw [holeFull_weight t ht]
  rw [sum_sub_distrib, ←mul_sum,sum_ind S (·=0),sum_ind S (fun h => h+1=t)]

private theorem sum_holeFull_sq (t : ℕ) (ht : 2 ≤ t) (fee : ℝ) (S : Finset P) :
    ∑ l : L, (weights (holeFull t fee) S l)^2 =
      countWhere (L:=L) S (·=0) + fee^2*countWhere (L:=L) S (fun h => h+1=t) := by
  have point (l : L) : (weights (holeFull t fee) S l)^2 =
      (if load S l=0 then 1 else 0) + fee^2*(if load S l+1=t then 1 else 0) := by
    rw [holeFull_weight t ht]
    split_ifs <;> first | omega | ring
  simp_rw [point]
  rw [sum_add_distrib, ←mul_sum,sum_ind S (·=0),sum_ind S (fun h => h+1=t)]

/-- Joint repair specialized to the numbers of empty and saturated lines.
The total cost of newly saturated lines is charged at rate lambda. The
quantities in the hypothesis are determined solely by H,C,|T|,q. -/
theorem hole_full_joint_repair [DecidableEq P] (t : ℕ) (ht : 2 ≤ t) (fee d : ℝ)
    (S : Finset P) (hcap : ∀ l : L, load S l ≤ t) :
    let q : ℝ := ProjectivePlane.order P L
    let N : ℝ := Fintype.card P
    let H : ℝ := countWhere (L:=L) S (·=0)
    let C : ℝ := countWhere (L:=L) S (fun h => h+1=t)
    let K : ℝ := (legal (L:=L) t S).card
    let W := H-fee*C
    let m := (q+1)*W/N
    let V := q*(H+fee^2*C-W^2/N)
    d < m → (1-K/N)*V < K*(m-d)^2 →
    ∃ x ∉ S, (∀ l : L, load (insert x S) l ≤ t) ∧
      d + fee*((countWhere (L:=L) (insert x S) (t ≤ ·):ℝ) -
                  countWhere (L:=L) S (t ≤ ·)) <
        H - countWhere (L:=L) (insert x S) (·=0) := by
  intro q N H C K W m V hm hv
  have em : avg (P:=P) (weights (L:=L) (holeFull t fee) S)=m := by
    unfold avg
    rw [sum_holeFull_weights t ht]
  have ev : scatter (P:=P) (weights (L:=L) (holeFull t fee) S)=V := by
    unfold scatter
    rw [sum_holeFull_weights t ht,sum_holeFull_sq t ht]
  have h := safe_joint_repair t (holeFull t fee) S d hcap
  dsimp only at h
  rw [em,ev] at h
  obtain ⟨x,hx,hc,hw⟩ := h hm hv
  simp only [holeFull_energy] at hw
  refine ⟨x,hx,hc,?_⟩
  dsimp [H]
  linarith only [hw]

end Erdos1159.JointRepair

#print axioms Erdos1159.JointRepair.pencil_variance
#print axioms Erdos1159.JointRepair.gain_discrepancy
#print axioms Erdos1159.JointRepair.safe_joint_repair
#print axioms Erdos1159.JointRepair.hole_full_joint_repair
