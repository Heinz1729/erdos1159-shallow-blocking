import NibbleGain

namespace Erdos1159.NibbleAdaptive
open Finset Function
open scoped BigOperators
open Erdos1159.NibbleCompletion Erdos1159.NibbleGain
variable {P I L Ω : Type*} [Fintype P] [DecidableEq P]
attribute [local instance] Classical.propDecidable

/-- Joint extraction from an integer bound on an exceptional set and a bound
    on total residual cost. The exceptional set may correlate with the cost. -/
theorem extract (A : Finset Ω) (peakFail : Ω → Prop) (cost : Ω → ℕ)
    (d u c v r : ℕ) (nonempty : A.Nonempty)
    (tail : d*(A.filter peakFail).card ≤ u*A.card)
    (mean : c*(∑ w ∈ A, cost w) ≤ v*A.card)
    (budget : v*d < (r+1)*c*(d-u)) :
    ∃ w ∈ A, ¬peakFail w ∧ cost w ≤ r := by
  classical
  by_contra! fail
  let good := A.filter (fun w => ¬peakFail w)
  have partition := (filter_card_add_filter_neg_card_eq_card (s:=A) peakFail)
  have du : u ≤ d := by
    by_contra h
    have z : d-u=0 := Nat.sub_eq_zero_of_le (by omega)
    simp [z] at budget
  have es : d-u+u=d := Nat.sub_add_cancel du
  have volume : (d-u)*A.card ≤ d*good.card := by
    have factor := congrArg (· * A.card) es
    have parts := congrArg (d * ·) partition
    change d*((A.filter peakFail).card+good.card)=d*A.card at parts
    nlinarith only [tail,factor,parts]
  have lower : (r+1)*good.card ≤ ∑ w ∈ A, cost w := by
    calc
      _ = ∑ _w ∈ good,(r+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ w ∈ good,cost w := by
        apply sum_le_sum
        intro w hw
        obtain ⟨ha,hf⟩ := mem_filter.mp hw
        exact fail w ha hf
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have z₁ := Nat.mul_le_mul_left ((r+1)*c) volume
  have z₂ := Nat.mul_le_mul_left (c*d) lower
  have z₃ := Nat.mul_le_mul_right d mean
  have strict := Nat.mul_lt_mul_of_pos_right budget (card_pos.mpr nonempty)
  nlinarith only [z₁,z₂,z₃,strict]

noncomputable def missed (T : Finset L) (a : L → Equiv.Perm P) (f : Equiv.Perm P) : Finset L := by
  classical exact T.filter fun l => ∀ x, f x ≠ a l x

noncomputable def hits (f : Equiv.Perm P) (m : P → P) : Finset P := by
  classical exact univ.filter fun x => f x=m x

theorem misses_total (T : Finset L) (a : L → Equiv.Perm P) (bad : P → P → Prop)
    (usable : ∀ l ∈ T, ∀ x, ¬bad x (a l x)) (g b : ℕ)
    (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room : b+2*(g+1)+2 ≤ Fintype.card P) :
    ((Fintype.card P)^2+b)^(Fintype.card P) * (∑ f ∈ legal bad,(missed T a f).card) ≤
      (T.card*((Fintype.card P)^2)^(Fintype.card P))*(legal bad).card := by
  classical
  let A := legal bad
  let U (l : L) := A.filter (fun f => ∀ x, f x≠a l x)
  have same (l : L) : legal (masked bad (a l) univ) = U l := by
    ext f
    constructor
    · intro h
      have ok := mem_legal.mp h
      exact mem_filter.mpr ⟨mem_legal.mpr (fun x hx => ok x (Or.inl hx)),
        fun x hx => ok x (Or.inr ⟨mem_univ _,hx⟩)⟩
    · intro h
      obtain ⟨ok,skip⟩ := mem_filter.mp h
      exact mem_legal.mpr (fun x hc => hc.elim (mem_legal.mp ok x) (fun v => skip x v.2))
  have one (l : L) (hl : l ∈ T) := miss_line bad (a l) univ (fun x _ => usable l hl x) g b row col room
  have double : (∑ f ∈ A,(missed T a f).card) = ∑ l ∈ T,(U l).card := by
    classical
    simp only [missed,U,Finset.card_filter]
    exact sum_comm
  change _*(∑ f ∈ A,(missed T a f).card) ≤ _
  rw [double,mul_sum]
  calc
    _ ≤ ∑ _l ∈ T, ((Fintype.card P)^2)^(Fintype.card P)*(legal bad).card := by
      apply sum_le_sum
      intro l hl
      simpa only [card_univ,same] using one l hl
    _ = _ := by simp [Nat.mul_assoc]

theorem peaks_total (M : Finset I) (m : I → P → P) (bad : P → P → Prop)
    (g b k : ℕ) (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room : b+k+2*g ≤ Fintype.card P+1) :
    b^k * ((legal bad).filter (fun f => ∃ i ∈ M, k ≤ (hits f (m i)).card)).card ≤
      (M.card*(Fintype.card P).choose k)*(legal bad).card := by
  classical
  let T := (univ : Finset P).powersetCard k
  let fam (i : I) (S : Finset P) := family univ (Equiv.refl P) bad (m i) S
  have same (i : I) : fam i ∅ = legal bad := by ext f; simp [fam,family,legal]
  let Q := (legal bad).filter (fun f => ∃ i ∈ M, k ≤ (hits f (m i)).card)
  have sub : Q ⊆ M.biUnion (fun i => T.biUnion (fam i)) := by
    intro f hf
    obtain ⟨hf,⟨i,hi,sz⟩⟩ := mem_filter.mp hf
    obtain ⟨S,Ssub,hk⟩ := le_card_iff_exists_subset_card.mp sz
    refine mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hk⟩,?_⟩⟩
    simp only [fam,family,mem_filter,mem_univ,true_and,not_true_eq_false,IsEmpty.forall_iff,implies_true]
    exact ⟨mem_legal.mp hf,fun x hx => (mem_filter.mp (Ssub hx)).2⟩
  have total : Q.card ≤ ∑ i ∈ M,∑ S ∈ T,(fam i S).card :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_biUnion_le)))
  have one (i : I) (S : Finset P) (hs : S ∈ T) : b^k * (fam i S).card ≤ (legal bad).card := by
    obtain ⟨su,e⟩ := mem_powersetCard.mp hs
    have h := joint_count univ (Equiv.refl P) bad g b row col (m i) S su (by simpa [e] using room)
    change _ ≤ (fam i ∅).card at h
    simpa only [e,same] using h
  apply (Nat.mul_le_mul_left _ total).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ M,∑ _S ∈ T,(legal bad).card := by
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      exact sum_le_sum (one i)
    _ = _ := by simp [T,card_powersetCard,Nat.mul_assoc]

/-- A genuinely uniform permutation, sampled from the historical complement,
    yields a simultaneously shallow and productive fresh layer. -/
theorem shallow_gain (T : Finset L) (a : L → Equiv.Perm P) (bad : P → P → Prop)
    (usable : ∀ l ∈ T, ∀ x, ¬bad x (a l x)) (M : Finset I) (m : I → P → P)
    (g b c k r : ℕ) (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room₁ : b+2*(g+1)+2 ≤ Fintype.card P)
    (room₂ : c+k+2*g ≤ Fintype.card P+1)
    (budget : let n := Fintype.card P
      (T.card*(n^2)^n)*c^k < (r+1)*(n^2+b)^n*(c^k-M.card*n.choose k)) :
    ∃ f : Equiv.Perm P, (∀ x, ¬bad x (f x)) ∧ (∀ i ∈ M,(hits f (m i)).card<k) ∧
      (missed T a f).card ≤ r := by
  classical
  have hnon : (legal bad).Nonempty := by
    let good := fun x : P => univ.filter fun y => ¬bad x y
    have rows (x : P) : Fintype.card P ≤ (good x).card+g := by
      have eq := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset P)) (bad x)
      rw [card_univ] at eq
      dsimp [good]
      have hr := row x
      omega
    have cols (y : P) : (univ.filter (fun x => y ∉ good x)).card ≤ g := by
      simpa [good] using col y
    obtain ⟨f,hf⟩ := PatchCover.dense_completion good g (by omega) rows cols
    exact ⟨f,mem_legal.mpr (fun x => (mem_filter.mp (hf x)).2)⟩
  obtain ⟨f,hf,no,cost⟩ := extract (legal bad) (fun f => ∃ i ∈ M,k ≤ (hits f (m i)).card)
    (fun f => (missed T a f).card) _ _ _ _ r hnon
    (by convert peaks_total M m bad g c k row col room₂ using 1 <;> congr)
    (misses_total T a bad usable g b row col room₁) budget
  exact ⟨f,mem_legal.mp hf,fun i hi => Nat.lt_of_not_ge (fun v => no ⟨i,hi,v⟩),cost⟩

#print axioms extract
#print axioms misses_total
#print axioms peaks_total
#print axioms shallow_gain

/-- Two fully fresh sets of row and column representatives. The second sample
    is chosen against the actual family missed by the first. The bounds are
    integer inequalities, valid for arbitrary finite incidence tables. -/
theorem adaptive_pair (T : Finset L) (a : L → Equiv.Perm P) (bad : P → P → Prop)
    (usable : ∀ l ∈ T, ∀ x, ¬bad x (a l x)) (M : Finset I) (m : I → P → P)
    (g b c k r s : ℕ) (row : ∀ x, (univ.filter (bad x)).card ≤ g)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ g)
    (room₁ : b+2*(g+2)+2 ≤ Fintype.card P)
    (room₂ : c+k+2*(g+1) ≤ Fintype.card P+1)
    (first : let n := Fintype.card P
      (T.card*(n^2)^n)*c^k < (r+1)*(n^2+b)^n*(c^k-M.card*n.choose k))
    (second : let n := Fintype.card P
      (r*(n^2)^n)*c^k < (s+1)*(n^2+b)^n*(c^k-M.card*n.choose k)) :
    ∃ f j : Equiv.Perm P, (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
      (∀ i ∈ M,(hits f (m i)).card < k ∧ (hits j (m i)).card < k) ∧
      (missed T a f).card ≤ r ∧
      (T.filter (fun l => ∀ x, f x≠a l x ∧ j x≠a l x)).card ≤ s := by
  classical
  obtain ⟨f,fresh,low,rem⟩ := shallow_gain T a bad usable M m g b c k r row col
    (by omega) (by omega) first
  let U := missed T a f
  let next := masked bad f univ
  have ok (l) (hl : l ∈ U) (x : P) : ¬next x (a l x) :=
    fun v => v.elim (usable l (mem_filter.mp hl).1 x)
      (fun v => (mem_filter.mp hl).2 x v.2.symm)
  have rows (x : P) : (univ.filter (next x)).card ≤ g+1 := by
    have inc : univ.filter (next x) ⊆ univ.filter (bad x) ∪ {f x} := by
      intro y hy
      exact (mem_filter.mp hy).2.elim
        (fun h => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
        (fun v => mem_union_right _ (mem_singleton.mpr v.2))
    simpa using ((card_le_card inc).trans (card_union_le _ _)).trans (Nat.add_le_add_right (row x) _)
  have cols (y : P) : (univ.filter (fun x => next x y)).card ≤ g+1 := by
    have inc : univ.filter (fun x => next x y) ⊆ univ.filter (fun x => bad x y) ∪ {f.symm y} := by
      intro x hx
      exact (mem_filter.mp hx).2.elim
        (fun h => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
        (fun v => mem_union_right _ (mem_singleton.mpr (f.injective (v.2.symm.trans (f.apply_symm_apply y).symm))))
    simpa using ((card_le_card inc).trans (card_union_le _ _)).trans (Nat.add_le_add_right (col y) _)
  have budget : let n := Fintype.card P
      (U.card*(n^2)^n)*c^k < (s+1)*(n^2+b)^n*(c^k-M.card*n.choose k) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rem)) second
  obtain ⟨j,clean,lowJ,left⟩ := shallow_gain U a next ok M m (g+1) b c k s rows cols
    (by omega) room₂ budget
  refine ⟨f,j,fun x => ⟨fresh x,fun v => clean x (Or.inl v),
      fun e => clean x (Or.inr ⟨mem_univ _,e.symm⟩)⟩,fun i hi => ⟨low i hi,lowJ i hi⟩,rem,?_⟩
  apply le_trans _ left
  apply card_le_card
  intro l hl
  obtain ⟨lt,fj⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨lt,fun x => (fj x).1⟩,fun x => (fj x).2⟩

#print axioms adaptive_pair

/-- The numerical certificate does not depend on the number of designated tasks. -/
theorem fraction_budget (X Y u v h : ℕ) (vpos : 0<v) (Ypos : 0<Y)
    (bound : v*X ≤ u*Y) : h*X < (h*u/v+1)*Y := by
  have lin := Nat.mul_le_mul_left h bound
  have div := Nat.lt_mul_div_succ (h*u) vpos
  have strict := Nat.mul_lt_mul_of_pos_right div Ypos
  apply Nat.lt_of_mul_lt_mul_left (a:=v)
  nlinarith only [lin,strict]

private theorem choose101 : (101:ℕ).choose 11 = 158940114100040 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide
private theorem positive101 :
    0 < (101^2+91)^101*(85^11-10100*(101:ℕ).choose 11) := by rw [choose101]; decide
private theorem ratio101 :
    5000*((101^2)^101*85^11) ≤ 2041*((101^2+91)^101*(85^11-10100*(101:ℕ).choose 11)) := by
  rw [choose101]
  decide

set_option maxRecDepth 100000
/-- Order 101. In every history of row/column degree at most two, two fresh
    disjoint permutations jointly leave at most one sixth of the named empty
    lines, while each permutation hits each monitor in at most ten rows. -/
theorem order101 (size : Fintype.card P=101)
    (T : Finset L) (a : L → Equiv.Perm P) (bad : P → P → Prop)
    (usable : ∀ l ∈ T, ∀ x, ¬bad x (a l x)) (M : Finset I) (m : I → P → P)
    (monitors : M.card ≤ 10100)
    (row : ∀ x, (univ.filter (bad x)).card ≤ 2)
    (col : ∀ y, (univ.filter (fun x => bad x y)).card ≤ 2) :
    ∃ f j : Equiv.Perm P, (∀ x, ¬bad x (f x) ∧ ¬bad x (j x) ∧ f x≠j x) ∧
      (∀ i ∈ M,(hits f (m i)).card ≤ 10 ∧ (hits j (m i)).card ≤ 10) ∧
      6*(T.filter (fun l => ∀ x, f x≠a l x ∧ j x≠a l x)).card ≤ T.card := by
  classical
  let X := (101^2)^101*85^11
  let Y := (101^2+91)^101*(85^11-10100*(101:ℕ).choose 11)
  have Ypos : 0<Y := positive101
  have rat : 5000*X ≤ 2041*Y := ratio101
  let r := T.card*2041/5000
  let s := r*2041/5000
  let Y' := (101^2+91)^101*(85^11-M.card*(101:ℕ).choose 11)
  have larger : Y ≤ Y' :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
      (Nat.mul_le_mul_right _ monitors) _)
  have step (h : ℕ) : (h*(101^2)^101)*85^11 < (h*2041/5000+1)*(101^2+91)^101*
      (85^11-M.card*(101:ℕ).choose 11) := by
    have v := (fraction_budget X Y 2041 5000 h (by decide) Ypos rat).trans_le
      (Nat.mul_le_mul_left _ larger)
    simpa only [X,Y',Nat.mul_assoc] using v
  obtain ⟨f,j,clean,low,_,remainder⟩ := adaptive_pair T a bad usable M m 2 91 85 11 r s row col
    (by rw [size]) (by rw [size])
    (by simpa only [size,r] using step T.card) (by simpa only [size,s] using step r)
  refine ⟨f,j,clean,fun i hi => ⟨Nat.le_of_lt_succ (low i hi).1,Nat.le_of_lt_succ (low i hi).2⟩,?_⟩
  have first := Nat.div_mul_le_self (T.card*2041) 5000
  have second := Nat.div_mul_le_self (r*2041) 5000
  change r*5000 ≤ T.card*2041 at first
  change s*5000 ≤ r*2041 at second
  omega

#print axioms order101
end Erdos1159.NibbleAdaptive
