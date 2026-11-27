import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic

namespace Erdos1159.DirectionReuse
open Finset
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- The intercepts in a direction of an affine additive graph in a linear
    spread are the fibers of the translated difference homomorphism. -/
theorem additive_fibers (f a : V →+ V) (b : V) :
    (∀ t : V, (univ.filter (fun x => f x + b = a x + t)).card=1) ∨
    (∀ t : V, (univ.filter (fun x => f x + b = a x + t)).card≠1) := by
  classical
  let d := f-a
  have eq (x t : V) : f x + b = a x + t ↔ d x=t-b := by
    change _ ↔ f x - a x=t-b
    constructor
    · intro h
      calc
        f x-a x = (f x+b)-(a x+b) := by abel
        _ = (a x+t)-(a x+b) := by rw [h]
        _ = t-b := by abel
    · intro h
      calc
        f x+b = (f x-a x)+(a x+b) := by abel
        _ = (t-b)+(a x+b) := by rw [h]
        _ = a x+t := by abel
  by_cases inj : Function.Injective d
  · left
    intro t
    obtain ⟨u,hu⟩ := (Finite.injective_iff_bijective.mp inj).2 (t-b)
    have singleton : univ.filter (fun x => f x + b=a x+t)={u} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_singleton,eq]
      exact ⟨fun h => inj (h.trans hu.symm),fun h => h ▸ hu⟩
    rw [singleton,card_singleton]
  · right
    intro t h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(univ.filter (fun x => f x+b=a x+t)).card by omega)
    obtain ⟨y,z,hyz,ne⟩ := Function.not_injective_iff.mp inj
    have dx := (eq x t).mp (mem_filter.mp hx).2
    have also : x+(y-z) ∈ univ.filter (fun u => f u+b=a u+t) := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,(eq _ _).mpr ?_⟩
      simp [map_add,map_sub,hyz,dx]
    have same := card_le_one_iff.mp h.le also hx
    have z0 : y-z=0 := add_left_cancel (by simpa using same : x+(y-z)=x+0)
    exact ne (sub_eq_zero.mp z0)

#print axioms additive_fibers
end Erdos1159.DirectionReuse
