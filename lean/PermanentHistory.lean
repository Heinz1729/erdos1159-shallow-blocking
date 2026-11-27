import PermanentExtract

namespace Erdos1159.PermanentTask
open NibbleGain NibbleCompletion Finset GridRepair PencilKernel SampleReuse
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [DecidableEq L]

noncomputable def cleanRows (bad : Fin q → Fin q → Prop) (a : Perm q) :=
  univ.filter (fun x => ¬bad x (a x))

private theorem cells_sum (T : Finset L) (a : L → Perm q) (v : Fin q → Fin q → Prop) :
    ∑ z∈(univ.filter (fun z : Cell q => v z.1 z.2)), deg T a z =
      ∑ l∈T, (univ.filter (fun x => v x (a l x))).card := by
  classical
  let F := univ.filter (fun z : Cell q => v z.1 z.2)
  have each (l : L) : ∑ z∈F, (if z∈graph (a l) then 1 else 0) =
      (univ.filter (fun x => v x (a l x))).card := by
    rw [sum_boole,show F.filter (fun z => z∈graph (a l)) =
      (univ.filter (fun x => v x (a l x))).image (fun x => (x,a l x)) by
      ext z
      simp only [F,mem_filter,mem_univ,true_and,GridRepair.mem_graph,mem_image]
      constructor
      · rintro ⟨vv,eq⟩
        exact ⟨z.1,by simpa [eq] using vv,Prod.ext rfl eq⟩
      · rintro ⟨x,vx,eq⟩
        subst z
        exact ⟨vx,rfl⟩]
    exact card_image_of_injective _ (fun x y h => congrArg Prod.fst h)
  calc
    _ = ∑ z∈F, ∑ l∈T, (if z∈graph (a l) then 1 else 0) := by
      simp [deg,through,BoardLines,sum_boole]
    _ = ∑ l∈T, ∑ z∈F, (if z∈graph (a l) then 1 else 0) := sum_comm
    _ = _ := sum_congr rfl (fun l _ => each l)

private theorem card_cells (bad : Fin q → Fin q → Prop) (g : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card≤g) :
    (univ.filter (fun z : Cell q => bad z.1 z.2)).card≤q*g := by
  classical
  have bound := sum_le_sum (s:=univ) (fun x _ => row x)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at bound
  simpa only [card_filter,Fintype.sum_prod_type] using bound

/-- At most gm + q sqrt(gm) incidences lie on prohibited cells. -/
theorem clean_incidence (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop) (g : ℕ)
    (qp : 0<q) (row : ∀ x, (univ.filter (bad x)).card≤g)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) :
    (q:ℝ)*T.card - g*T.card - q*Real.sqrt ((g:ℝ)*T.card) ≤
      (∑ l∈T, (cleanRows bad (a l)).card : ℕ) := by
  classical
  let F := univ.filter (fun z : Cell q => bad z.1 z.2)
  let E := fun z : Cell q => (q:ℝ)*deg T a z - T.card
  have cF : (F.card:ℝ)≤(q:ℝ)*g := by exact_mod_cast card_cells bad g row
  have var := variance T a unique
  have sub : ∑ z∈F,(E z)^2 ≤ (q:ℝ)^3*T.card :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun _ _ _ => sq_nonneg _)).trans var
  have cs : (∑ z∈F,E z)^2 ≤ (F.card:ℝ)*∑ z∈F,(E z)^2 := by
    simpa using (sum_mul_sq_le_sq_mul_sq (R:=ℝ) F (fun _ => 1) E)
  have both := cs.trans (mul_le_mul cF sub (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg g)))
  have sqr := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg g) (Nat.cast_nonneg T.card))
  have eBound : ∑ z∈F, E z ≤ (q:ℝ)^2*Real.sqrt ((g:ℝ)*T.card) := by
    apply (abs_le_of_sq_le_sq' _ (by positivity)).2
    nlinarith only [both,congrArg (fun x : ℝ => (q:ℝ)^4*x) sqr]
  have sumE : (∑ z∈F,E z) = (q:ℝ)*(∑ z∈F,deg T a z : ℕ) - F.card*T.card := by
    simp [E,sum_sub_distrib,←mul_sum]
  have badN := cells_sum T a bad
  have part (l : L) : (univ.filter (fun x => bad x (a l x))).card + (cleanRows bad (a l)).card=q := by
    simpa [cleanRows] using filter_card_add_filter_neg_card_eq_card (fun x => bad x (a l x)) (s:=univ)
  have split : (∑ l∈T,(univ.filter (fun x => bad x (a l x))).card) +
      (∑ l∈T,(cleanRows bad (a l)).card)=T.card*q := by rw [←sum_add_distrib];simp [part]
  change (∑ z∈F, deg T a z) = _ at badN
  rw [sumE,badN] at eBound
  have realSplit := congrArg (fun n : ℕ => (n:ℝ)) split
  push_cast at realSplit
  have posQ : 0<(q:ℝ) := by exact_mod_cast qp
  apply le_of_mul_le_mul_left _ posQ
  push_cast at *
  nlinarith only [eBound,mul_le_mul_of_nonneg_right cF (Nat.cast_nonneg T.card),
    congrArg (fun x : ℝ => (q:ℝ)*x) realSplit]

/-- If m >= q and g <= q/8, at least half the task incidences are
    usable even when every individual task passes through some history. -/
theorem half_clean (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop) (g : ℕ)
    (qp : 0<q) (many : q≤T.card) (thin : 8*g≤q)
    (row : ∀ x, (univ.filter (bad x)).card≤g)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) :
    (q:ℝ)*T.card/2 ≤ (∑ l∈T, (cleanRows bad (a l)).card : ℕ) := by
  have c := clean_incidence T a bad g qp row unique
  have qm : (q:ℝ)≤T.card := by exact_mod_cast many
  have gq : 8*(g:ℝ)≤q := by exact_mod_cast thin
  have le : Real.sqrt ((g:ℝ)*T.card)≤3*(T.card:ℝ)/8 := by
    apply (abs_le_of_sq_le_sq' _ (by positivity)).2
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (gq.trans qm) (Nat.cast_nonneg T.card),sq_nonneg (T.card:ℝ)]
  nlinarith only [c,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right gq (Nat.cast_nonneg T.card)]

#print axioms clean_incidence
#print axioms half_clean

private theorem partial_mass (bad : Fin q → Fin q → Prop) (a : Perm q) (g b : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card≤g) (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (pos : 1≤b) (room : b+2*(g+1)+2≤q) :
    (cleanRows bad a).card*(b*(b-1)^q*(legal bad).card) ≤
      b^q*q^2*∑ x, (privateAt bad a x).card := by
  classical
  let emptyHits := legal (masked bad a univ)
  have each (x : Fin q) (hx : x∈cleanRows bad a) :
      b*emptyHits.card≤q^2*(privateAt bad a x).card := by
    let S := (univ : Finset (Fin q)).erase x
    have rr (z) : (univ.filter (masked bad a S z)).card≤g+1 := by
      have incl : univ.filter (masked bad a S z) ⊆ univ.filter (bad z) ∪ {a z} :=
        fun _ h => (mem_filter.mp h).2.elim (fun e => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩))
          (fun e => mem_union_right _ (mem_singleton.mpr e.2))
      simpa using (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_right (row z) _))
    have cc (y) : (univ.filter (fun z => masked bad a S z y)).card≤g+1 := by
      have incl : univ.filter (fun z => masked bad a S z y) ⊆ univ.filter (fun z => bad z y) ∪ {a.symm y} :=
        fun _ h => (mem_filter.mp h).2.elim (fun e => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩))
          (fun e => mem_union_right _ (mem_singleton.mpr (a.injective (e.2.symm.trans (a.apply_symm_apply _).symm))))
      simpa using (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_right (col y) _))
    have fr : ¬masked bad a S x (a x) := fun h =>
      h.elim (mem_filter.mp hx).2 (fun k => (not_mem_erase _ _) k.1)
    have sw := three_switch (masked bad a S) x (a x) fr (g+1) b rr cc (by simpa using room)
    have sets : (legal (masked bad a S)).filter (fun f => f x≠a x) = emptyHits := by
      ext f
      simp only [emptyHits,mem_filter,mem_legal,masked,S,mem_univ,mem_erase,true_and,and_true]
      constructor
      · intro w z h
        by_cases e : z=x
        · subst z
          exact h.elim (fun h0 => w.1 x (Or.inl h0)) w.2
        · exact h.elim (fun h0 => w.1 z (Or.inl h0)) (fun h0 => w.1 z (Or.inr ⟨e,h0⟩))
      · intro w
        exact ⟨fun z h => w z (h.imp_right And.right),fun h => w x (Or.inr h)⟩
    rw [sets] at sw
    simpa [privateAt,S] using sw
  have aggregate := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,←mul_sum] at aggregate
  have sub := sum_le_sum_of_subset_of_nonneg (subset_univ (cleanRows bad a))
    (f:=fun x => (privateAt bad a x).card) (fun _ _ _ => Nat.zero_le _)
  have avoid := avoid_lower bad a univ g b row col pos (by simpa using (show b+2*(g+1)≤q by omega))
  simp only [card_univ,Fintype.card_fin] at avoid
  change _≤b^q*emptyHits.card at avoid
  nlinarith only [Nat.mul_le_mul_left ((cleanRows bad a).card*b) avoid,
    Nat.mul_le_mul_left (b^q) (aggregate.trans (Nat.mul_le_mul_left (q^2) sub))]

/-- The first-moment lower bound for completed private witnesses, without
    any requirement that an entire task line avoid the history. -/
theorem first_mass_history (T : Finset L) (a : L → Perm q) (bad : Fin q → Fin q → Prop) (g b : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card≤g) (col : ∀ y, (univ.filter (fun x => bad x y)).card≤g)
    (pos : 1≤b) (room : b+2*(g+1)+2≤q) (many : q≤T.card) (thin : 8*g≤q)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) :
    privateFloor q b*T.card*(legal bad).card/2 ≤ ∑ f∈legal bad, ∑ x, (owned T a bad f x:ℝ) := by
  classical
  have low := half_clean T a bad g (by omega) many thin row unique
  have all := sum_le_sum (s:=T) (fun l _ => partial_mass bad (a l) g b row col pos room)
  rw [←sum_mul,←mul_sum,←mass_identity] at all
  have h : ((∑ l∈T, (cleanRows bad (a l)).card:ℕ):ℝ)*((b:ℝ)*((b:ℝ)-1)^q*(legal bad).card) ≤
      (b:ℝ)^q*(q:ℝ)^2*(∑ f∈legal bad, ∑ x, (owned T a bad f x:ℝ)) := by
    rw [←Nat.cast_one,←Nat.cast_sub pos]
    exact_mod_cast all
  have qb : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have bp : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have ge : (0:ℝ)≤(b:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast pos)
  have lo := mul_le_mul_of_nonneg_right low (mul_nonneg (mul_nonneg bp.le (pow_nonneg ge q)) (Nat.cast_nonneg (legal bad).card))
  unfold privateFloor
  rw [div_le_iff (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff (mul_pos qb (pow_pos bp _))]
  apply le_of_mul_le_mul_left _ qb
  nlinarith only [lo,h]

#print axioms first_mass_history
end Erdos1159.PermanentTask

