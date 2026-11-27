import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Erdos1159.HardFamily
open Finset Function Real
open scoped BigOperators

variable {L B : Type*} [DecidableEq L]

private theorem extensions (H R : Finset L) (E : Finset (Finset L)) (m r : ℕ)
    (legal : E ⊆ H.powersetCard m) (rsub : R ⊆ H) (rsize : R.card=r) :
    (E.filter (R ⊆ ·)).card ≤ (H.card-r).choose (m-r) := by
  classical
  let X := E.filter (R ⊆ ·)
  let strip := fun T : Finset L => T \ R
  have incl : X.image strip ⊆ (H \ R).powersetCard (m-r) := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
    obtain ⟨ht,rt⟩ := mem_filter.mp hT
    obtain ⟨th,sz⟩ := mem_powersetCard.mp (legal ht)
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff th (Subset.rfl),by simp [strip,card_sdiff rt,sz,rsize]⟩
  have inj : Set.InjOn strip (↑X : Set (Finset L)) := by
    intro T ht S hs eq
    have t := sdiff_union_of_subset (mem_filter.mp ht).2
    have s := sdiff_union_of_subset (mem_filter.mp hs).2
    exact t.symm.trans ((congrArg (· ∪ R) eq).trans s)
  have bound := card_le_card incl
  rwa [card_image_of_injOn inj,card_powersetCard,card_sdiff rsub,rsize] at bound

/-- Binomial (without replacement) robust local-to-global bound. E can be
    any family of successful inputs; each input chooses its own repair
    and up to t of its named lines may remain unhit. -/
theorem thinning (H : Finset L) (F : Finset B) (hit : B → Finset L)
    (E : Finset (Finset L)) (m t r c : ℕ) (legal : E ⊆ H.powersetCard m)
    (within : ∀ b∈F, hit b ⊆ H) (upper : ∀ b∈F, (hit b).card≤c)
    (solve : ∀ S∈E, ∃ b∈F, (S \ hit b).card≤t) :
    E.card*(m-t).choose r ≤ F.card*c.choose r*(H.card-r).choose (m-r) := by
  classical
  let C := F.biUnion (fun b => (hit b).powersetCard r)
  have countC : C.card ≤ F.card*c.choose r := by
    apply card_biUnion_le_card_mul
    intro b hb
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ (upper b hb)
  have low (S : Finset L) (hS : S∈E) : (m-t).choose r ≤ (C.filter (· ⊆ S)).card := by
    obtain ⟨b,hb,lose⟩ := solve S hS
    have sz := (mem_powersetCard.mp (legal hS)).2
    have part := card_sdiff_add_card_inter S (hit b)
    have l : m-t ≤ (S ∩ hit b).card := by omega
    refine (Nat.choose_le_choose r l).trans ?_
    rw [← card_powersetCard]
    apply card_le_card
    intro R hR
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hR
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨b,hb,mem_powersetCard.mpr
      ⟨sub.trans (inter_subset_right _ _),eq⟩⟩,sub.trans (inter_subset_left _ _)⟩
  have hi (R : Finset L) (hR : R∈C) : (E.filter (R ⊆ ·)).card ≤ (H.card-r).choose (m-r) := by
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp hR
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp h
    exact extensions H R E m r legal (sub.trans (within b hb)) eq
  have pair :
      (∑ S ∈ E,(C.filter (· ⊆ S)).card) = ∑ R ∈ C,(E.filter (R ⊆ ·)).card := by
    simp only [card_filter]
    exact sum_comm
  calc
    E.card*(m-t).choose r = ∑ _S ∈ E,(m-t).choose r := by simp
    _ ≤ ∑ S ∈ E,(C.filter (· ⊆ S)).card := sum_le_sum low
    _ = ∑ R ∈ C,(E.filter (R ⊆ ·)).card := pair
    _ ≤ ∑ _R ∈ C,(H.card-r).choose (m-r) := sum_le_sum hi
    _ = C.card*((H.card-r).choose (m-r)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ countC

#print axioms thinning

theorem choose_fraction (h c r : ℕ) (sub : c≤h) :
    h^r*c.choose r ≤ c^r*h.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases rc : r<c
    · have hc : h*(c-r) ≤ c*(h-r) := by
        rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.mul_comm h c]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ sub) _
      have cont := Nat.mul_le_mul ih hc
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos r)
      calc
        _ = (h^r*c.choose r)*(h*(c-r)) := by
          rw [pow_succ, Nat.mul_assoc (h^r*h) (c.choose (r+1)),
            Nat.choose_succ_right_eq]
          ring
        _ ≤ _ := cont
        _ = _ := by
          rw [pow_succ, Nat.mul_assoc (c^r*c) (h.choose (r+1)), Nat.choose_succ_right_eq]
          ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : c<r+1),Nat.mul_zero]
      exact Nat.zero_le _

theorem deletion_cost (m r t : ℕ) (half : 2*r≤m) (quarter : 4*t≤m) :
    m.choose r ≤ 4^t*(m-t).choose r := by
  induction t with
  | zero => simp
  | succ t ih =>
    have y := ih (by omega)
    let n := m-(t+1)
    have en : m-t=n+1 := by dsimp [n]; omega
    have pos : 0<n+1-r := by dsimp [n]; omega
    have room : n+1≤4*(n+1-r) := by dsimp [n]; omega
    have step : (n+1).choose r≤4*n.choose r := by
      refine Nat.le_of_mul_le_mul_right ?_ pos
      calc
        _ = n.choose r*(n+1) := (Nat.choose_mul_succ_eq _ _).symm
        _ ≤ n.choose r*(4*(n+1-r)) := Nat.mul_le_mul_left _ room
        _ = _ := by ring
    rw [en] at y
    exact y.trans ((Nat.mul_le_mul_left _ step).trans_eq (by change 4^t*(4*n.choose r)=4^(t+1)*n.choose r; ring))

theorem robust_power (H : Finset L) (F : Finset B) (hit : B → Finset L)
    (E : Finset (Finset L)) (m t r c : ℕ) (legal : E ⊆ H.powersetCard m)
    (within : ∀ b∈F, hit b ⊆ H) (upper : ∀ b∈F, (hit b).card≤c)
    (solve : ∀ S∈E, ∃ b∈F, (S \ hit b).card≤t)
    (hm : m≤H.card) (half : 2*r≤m) (quarter : 4*t≤m) (ch : c≤H.card) :
    E.card*H.card^r ≤ (H.card.choose m)*F.card*4^t*c^r := by
  have hr : r≤m := by omega
  have cut := thinning H F hit E m t r c legal within upper solve
  have del := deletion_cost m r t half quarter
  have rel := choose_fraction H.card c r ch
  have flag := Nat.choose_mul hm hr
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos hr)
  calc
    _ ≤ E.card*H.card^r*(4^t*(m-t).choose r) := Nat.mul_le_mul_left _ del
    _ = (4^t*H.card^r)*(E.card*(m-t).choose r) := by ring
    _ ≤ (4^t*H.card^r)*(F.card*c.choose r*(H.card-r).choose (m-r)) :=
      Nat.mul_le_mul_left _ cut
    _ = (4^t*F.card*(H.card-r).choose (m-r))*(H.card^r*c.choose r) := by ring
    _ ≤ (4^t*F.card*(H.card-r).choose (m-r))*(c^r*H.card.choose r) :=
      Nat.mul_le_mul_left _ rel
    _ = (F.card*4^t*c^r)*(H.card.choose r*(H.card-r).choose (m-r)) := by ring
    _ = _ := by rw [← flag]; ring

/-- A single hard named input simultaneously defeats *every* adaptive
    repair in the finite class as soon as the display is strict. -/
theorem hard_sample (H : Finset L) (F : Finset B) (hit : B → Finset L)
    (m t r c : ℕ) (within : ∀ b∈F, hit b ⊆ H)
    (upper : ∀ b∈F, (hit b).card≤c)
    (gap : F.card*c.choose r*(H.card-r).choose (m-r) <
      H.card.choose m*(m-t).choose r) :
    ∃ S∈H.powersetCard m, ∀ b∈F, t<(S \ hit b).card := by
  classical
  by_contra! h
  have imp := thinning H F hit (H.powersetCard m) m t r c Subset.rfl within upper h
  rw [card_powersetCard] at imp
  omega

#print axioms robust_power
#print axioms hard_sample

/-- The optimizer is an actual admissible repair. The number of misses
    is controlled even when successful named inputs are rare and an
    input-specific positive number of misses is allowed. -/
theorem robust_log (H : Finset L) (F : Finset B) (hit : B → Finset L)
    (E : Finset (Finset L)) (m t r : ℕ) (legal : E ⊆ H.powersetCard m)
    (within : ∀ b∈F, hit b ⊆ H)
    (solve : ∀ S∈E, ∃ b∈F, (S \ hit b).card≤t) (someE : E.Nonempty)
    (hm : m≤H.card) (half : 2*r≤m) (quarter : 4*t≤m) (rpos : 0<r) :
    ∃ b∈F, (r:ℝ)*((H \ hit b).card:ℝ)/H.card ≤
       Real.log ((H.card.choose m:ℝ)/E.card) + Real.log (F.card:ℝ) + t*Real.log 4 := by
  classical
  obtain ⟨S,hS⟩ := someE
  obtain ⟨b0,hb0,_⟩ := solve S hS
  obtain ⟨b,hb,upper⟩ := F.exists_max_image (fun x => (hit x).card) ⟨b0,hb0⟩
  have hsub := within b hb
  have ch := card_le_card hsub
  have bound := robust_power H F hit E m t r (hit b).card legal within upper solve
    hm half quarter ch
  have ep : 0<E.card := Finset.card_pos.mpr ⟨S,hS⟩
  have fp : 0<F.card := Finset.card_pos.mpr ⟨b,hb⟩
  have hp : 0<H.card := by omega
  have cp : 0<(hit b).card := by
    by_contra! z
    rw [show (hit b).card=0 by omega,zero_pow (by omega : r≠0),Nat.mul_zero] at bound
    exact (Nat.not_le_of_lt (Nat.mul_pos ep (Nat.pow_pos hp))) bound
  have ep' : (0:ℝ)<E.card := by exact_mod_cast ep
  have fp' : (0:ℝ)<F.card := by exact_mod_cast fp
  have hp' : (0:ℝ)<H.card := by exact_mod_cast hp
  have cp' : (0:ℝ)<(hit b).card := by exact_mod_cast cp
  have dp' : (0:ℝ)<(H.card.choose m:ℝ) := by exact_mod_cast Nat.choose_pos hm
  have rb : (E.card:ℝ)*(H.card:ℝ)^r ≤ (H.card.choose m:ℝ)*F.card*(4:ℝ)^t*((hit b).card:ℝ)^r :=
    by exact_mod_cast bound
  have logs := Real.log_le_log (mul_pos ep' (pow_pos hp' _)) rb
  rw [Real.log_mul ep'.ne' (pow_ne_zero _ hp'.ne'),
    Real.log_mul (by positivity) (pow_ne_zero _ cp'.ne'),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul dp'.ne' fp'.ne', Real.log_pow, Real.log_pow, Real.log_pow] at logs
  have tangent := Real.log_le_sub_one_of_pos (div_pos cp' hp')
  rw [Real.log_div cp'.ne' hp'.ne'] at tangent
  have rt := mul_le_mul_of_nonneg_left tangent (Nat.cast_nonneg r : (0:ℝ)≤r)
  refine ⟨b,hb,?_⟩
  rw [card_sdiff hsub,Nat.cast_sub ch,Real.log_div dp'.ne' ep'.ne']
  have reshape : (r:ℝ)*((H.card:ℝ)-(hit b).card)/H.card =
      (r:ℝ)*(1-(hit b).card/(H.card:ℝ)) := by field_simp
  rw [reshape]
  linarith only [logs,rt]

#print axioms robust_log

/-- Finite parameter transfer. Both the budget and the lower bound on
    the number of retained test lines are explicit inputs. -/
theorem fixed_saving (H : Finset L) (F : Finset B) (hit : B → Finset L)
    (E : Finset (Finset L)) (m t r : ℕ) (q ε δ : ℝ)
    (legal : E ⊆ H.powersetCard m) (within : ∀ b∈F, hit b ⊆ H)
    (solve : ∀ S∈E, ∃ b∈F, (S \ hit b).card≤t) (someE : E.Nonempty)
    (hm : m≤H.card) (half : 2*r≤m) (quarter : 4*t≤m) (rpos : 0<r)
    (qp : 0<q) (hr : q^(1+ε)≤3*(r:ℝ)) (hh : (H.card:ℝ)≤2*q^(2:ℝ))
    (cost : Real.log ((H.card.choose m:ℝ)/E.card) + Real.log (F.card:ℝ) +
       t*Real.log 4 ≤ q^(1+ε-δ)/6) :
    ∃ b∈F, ((H \ hit b).card:ℝ) ≤ q^(2-δ) := by
  obtain ⟨b,hb,good⟩ := robust_log H F hit E m t r legal within solve someE hm half quarter rpos
  have hp : 0 < H.card := by omega
  have hp' : (0:ℝ)<H.card := by exact_mod_cast hp
  have grow := (div_le_iff hp').mp (good.trans cost)
  have gt := mul_le_mul_of_nonneg_left hh (show 0 ≤ q^(1+ε-δ)/6 by positivity)
  have cmp := mul_le_mul_of_nonneg_right hr (show 0≤((H \ hit b).card:ℝ) by positivity)
  have ex : q^(1+ε-δ)*q^(2:ℝ) = q^(1+ε)*q^(2-δ) := by
    rw [← Real.rpow_add qp,← Real.rpow_add qp]
    congr 1
    ring
  refine ⟨b,hb,(le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos qp (1+ε)))⟩
  nlinarith only [cmp,grow,gt,ex]

#print axioms fixed_saving

/-- Converse by a first-moment count. One fixed repair missing u actual
    lines has few named inputs on which it misses more than t. -/
theorem reverse_count (H G : Finset L) (m t : ℕ) :
    ((H.powersetCard m).filter (fun S => t<(S \ G).card)).card*(t+1)
      ≤ (H \ G).card*(H.card-1).choose (m-1) := by
  classical
  let A := (H.powersetCard m).filter (fun S => t<(S \ G).card)
  let U := H \ G
  have legal : A ⊆ H.powersetCard m := filter_subset _ _
  have lower (S : Finset L) (hs : S∈A) : t+1≤(U.filter (· ∈ S)).card := by
    obtain ⟨sz,lt⟩ := mem_filter.mp hs
    have incl := (mem_powersetCard.mp sz).1
    have eq : U.filter (· ∈ S) = S \ G := by
      ext x
      simp only [U,mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨incl h.1,h.2⟩,h.1⟩⟩
    rw [eq]
    exact lt
  have upper (x : L) (hx : x∈U) : (A.filter (fun S => x∈S)).card ≤
      (H.card-1).choose (m-1) := by
    simpa using extensions H {x} A m 1 legal (singleton_subset_iff.mpr (mem_sdiff.mp hx).1)
      (card_singleton _)
  have swap : (∑ S∈A,(U.filter (· ∈ S)).card) = ∑ x∈U,(A.filter (fun S => x∈S)).card := by
    simp only [card_filter]
    exact sum_comm
  calc
    _ = ∑ _S∈A,(t+1) := by simp [A]
    _ ≤ ∑ S∈A,(U.filter (· ∈ S)).card := sum_le_sum lower
    _ = _ := swap
    _ ≤ ∑ _x∈U,(H.card-1).choose (m-1) := sum_le_sum upper
    _ = _ := by simp [U]

#print axioms reverse_count
end Erdos1159.HardFamily
