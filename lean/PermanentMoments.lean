import PermanentTask
import SampleVariance

namespace Erdos1159.PermanentTask
open NibbleGain NibbleCompletion Finset GridRepair SampleReuse
open scoped BigOperators
variable {q : ℕ} {L : Type*} [DecidableEq L]
attribute [local instance] Classical.propDecidable
abbrev Perm (q : ℕ) := Equiv.Perm (Fin q)

theorem mem_private {bad : Fin q → Fin q → Prop} {a f : Perm q} {x : Fin q} :
    f ∈ privateAt bad a x ↔ f∈legal bad ∧ f x=a x ∧ ∀ y, y≠x → f y≠a y := by
  classical
  simp only [privateAt,mem_filter,mem_legal,masked,mem_erase,mem_univ,and_true]
  constructor
  · rintro ⟨h,fx⟩
    exact ⟨fun y hy => h y (Or.inl hy), fx, fun y hy he => h y (Or.inr ⟨hy,he⟩)⟩
  · rintro ⟨h,fx,un⟩
    exact ⟨fun y v => v.elim (h y) (fun t => un y t.1 t.2),fx⟩

noncomputable def owned (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop)
    (f : Perm q) (x : Fin q) : ℕ :=
  (T.filter fun l => f∈privateAt bad (a l) x).card

theorem total_owned_le (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop) (f : Perm q) :
    ∑ x, owned T a bad f x ≤ T.card := by
  classical
  have one (l : L) : (univ.filter fun x : Fin q => f∈privateAt bad (a l) x).card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra e
    exact (mem_private.mp (mem_filter.mp hx).2).2.2 y (Ne.symm e) (mem_private.mp (mem_filter.mp hy).2).2.1
  unfold owned
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  simp_rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simpa using sum_le_sum (s:=T) (fun l _ => one l)

theorem mass_identity (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop) :
    (∑ f∈legal bad, ∑ x, owned T a bad f x) =
      ∑ l∈T, ∑ x, (privateAt bad (a l) x).card := by
  classical
  have inside (l : L) (x : Fin q) : (legal bad).filter (fun f => f∈privateAt bad (a l) x) =
      privateAt bad (a l) x := by
    ext f
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_private.mp h).1,h⟩⟩
  unfold owned
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  simp_rw [sum_comm (s:=legal bad) (t:=T)]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro x _
  simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one,inside]

/-- Second moment aggregated over legal permutations, with one application
    of the row switching bound for each possible cell. -/
theorem square_mass (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop) (g b : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room : b+2*g≤q)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) :
    (b:ℝ)*(∑ f∈legal bad, ∑ x, (owned T a bad f x:ℝ)^2) ≤
      ((legal bad).card:ℝ)*T.card*(T.card+q) := by
  classical
  let d (x y : Fin q) := (deg T a (x,y):ℝ)^2
  have degBound (f : Perm q) (x : Fin q) : (owned T a bad f x:ℝ)^2 ≤ d x (f x) := by
    apply pow_le_pow_left (Nat.cast_nonneg _) _ 2
    exact_mod_cast (card_le_card (show T.filter (fun l => f∈privateAt bad (a l) x) ⊆
      PencilKernel.through T (PencilKernel.BoardLines a) (x,f x) from by
      intro l hl
      obtain ⟨lt,pr⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨lt,(GridRepair.mem_graph _ _).mpr (mem_private.mp pr).2.1.symm⟩))
  have cell (x y : Fin q) : b*((legal bad).filter (fun f => f x=y)).card≤(legal bad).card := by
    let target := fun _ : Fin q => y
    have h := switch_count univ (Equiv.refl (Fin q)) bad g b row col target ∅ x (mem_univ _) (not_mem_empty x)
      (by simpa using room)
    have e₀ : family univ (Equiv.refl _) bad target ∅=legal bad := by ext f; simp [family,legal]
    have e₁ : family univ (Equiv.refl _) bad target (insert x ∅)=(legal bad).filter (fun f => f x=y) := by
      ext f; simp [family,legal,target]
    rwa [e₀,e₁] at h
  have fiber (f : Perm q) (x : Fin q) : d x (f x)=∑ y, if f x=y then d x y else 0 := by simp
  have per (x : Fin q) : (b:ℝ)*(∑ f∈legal bad, d x (f x)) ≤
      ((legal bad).card:ℝ)*(∑ y, d x y) := by
    simp_rw [fiber (x:=x)]
    rw [sum_comm,mul_sum,mul_sum]
    apply sum_le_sum
    intro y _
    rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_assoc]
    have h : (b:ℝ)*(((legal bad).filter (fun f => f x=y)).card:ℝ)≤((legal bad).card:ℝ) := by
      exact_mod_cast cell x y
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have bound := sum_le_sum (s:=legal bad) (fun f _ => sum_le_sum (s:=univ) (fun x _ => degBound f x))
  apply (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans
  rw [sum_comm,mul_sum]
  have total := sum_le_sum (s:=univ) (fun x _ => per x)
  apply total.trans
  rw [←mul_sum]
  have second := SampleReuse.second T a unique
  rw [Fintype.sum_prod_type] at second
  simpa only [mul_assoc,d] using mul_le_mul_of_nonneg_left second (Nat.cast_nonneg (legal bad).card : (0:ℝ)≤_)

#print axioms mem_private
#print axioms total_owned_le
#print axioms mass_identity
#print axioms square_mass
end Erdos1159.PermanentTask
