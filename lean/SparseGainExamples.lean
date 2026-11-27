import SparseGainFull
import HistoryHeavy
import Mathlib.Tactic.Ring

namespace Erdos1159.PencilKernel
open Finset GridRepair
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

def rich (T : Finset L) (a : L → Equiv.Perm (Fin q)) (d : ℕ) : Finset (Cell q) :=
  univ.filter (fun z => d ≤ (through T (BoardLines a) z).card)

private theorem meet {a : L → Equiv.Perm (Fin q)}
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    {l m : L} (ne : l≠m) {x y : Cell q}
    (xl : x∈graph (a l)) (yl : y∈graph (a l))
    (xm : x∈graph (a m)) (ym : y∈graph (a m)) : x=y := by
  simp only [mem_graph] at xl yl xm ym
  have e := unique l m ne _ _ (xl.trans xm.symm) (yl.trans ym.symm)
  exact Prod.ext e (xl.symm.trans ((congrArg (a l) e).trans yl))

/-- A large pool of true holes always contains many rich cells. -/
theorem rich_count (T : Finset L) (a : L → Equiv.Perm (Fin q)) (d : ℕ)
    (hq : 1<q)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j) :
    T.card ≤ (rich T a d).card + q*d := by
  classical
  let deg := fun z => (through T (BoardLines a) z).card
  have upper (x : Cell q) : deg x ≤ q := by
    obtain ⟨i,_,ne⟩ := exists_ne_of_one_lt_card (s:=(univ : Finset (Fin q))) (by simpa using hq) x.1
    have inj : (through T (BoardLines a) x).card≤(univ : Finset (Fin q)).card := by
      apply card_le_card_of_inj_on (fun l => a l i) (fun _ _ => mem_univ _)
      intro l hl m hm e
      by_contra lc
      have p := (mem_graph _ _).mp (mem_filter.mp hl).2
      have r := (mem_graph _ _).mp (mem_filter.mp hm).2
      exact ne (unique l m lc i x.1 e (p.trans r.symm))
    simpa [deg] using inj
  have sumDeg : (∑ z, deg z) = T.card*q := by
    calc
      _ = ∑ z : Cell q, ∑ l∈T, if z∈graph (a l) then 1 else 0 := by
        apply sum_congr rfl
        intro z _
        simp [deg,through,BoardLines,Finset.sum_boole]
      _ = ∑ l∈T, ∑ z : Cell q, if z∈graph (a l) then 1 else 0 := sum_comm
      _ = _ := by simp only [Finset.sum_boole,filter_mem_eq_inter,univ_inter,graph_card,
            Nat.cast_id,sum_const,nsmul_eq_mul]
  have compare : (∑ z, deg z) ≤ ∑ z : Cell q, ((if z∈rich T a d then q else 0)+d) := by
    apply sum_le_sum
    intro z _
    by_cases hz : z∈rich T a d
    · simpa only [hz,if_true] using (upper z).trans (Nat.le_add_right _ d)
    · have small : deg z<d := by simpa [rich,deg] using hz
      simpa [hz] using small.le
  rw [sumDeg] at compare
  have count : (∑ z : Cell q, if z∈rich T a d then q else 0)=(rich T a d).card*q := by
    rw [← sum_filter]; simp
  rw [sum_add_distrib,count] at compare
  have out : T.card*q≤((rich T a d).card+q*d)*q := by
    simpa [Fintype.card_prod,Nat.add_mul,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using compare
  exact Nat.le_of_mul_le_mul_right out (by omega)

/-- Select s centers of cap two and distinct rows and columns, and lower
    bound the number of distinct true holes in their pencils. The only
    restriction on the input holes is their total density. -/
theorem rich_arc (T : Finset L) (a : L → Equiv.Perm (Fin q)) (s d : ℕ)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (many : (s*s+2*s)*q < (rich T a d).card) :
    ∃ W : Finset (Cell q), W.card=s ∧ W ⊆ rich T a d ∧
      (∀ i, (W.filter (fun z => z.1=i)).card≤1 ∧ (W.filter (fun z => z.2=i)).card≤1) ∧
      (∀ l, (W.filter (fun z => z∈graph (a l))).card≤2) ∧
      s*(d-s) ≤ (W.biUnion (through T (BoardLines a))).card ∧
      s*d ≤ (W.biUnion (through T (BoardLines a))).card + s.choose 2 := by
  classical
  let pencil := through T (BoardLines a)
  suffices go : ∀ n≤s, ∃ W : Finset (Cell q), W.card=n ∧ W⊆rich T a d ∧
      (∀ i, (W.filter (fun z => z.1=i)).card≤1 ∧ (W.filter (fun z => z.2=i)).card≤1) ∧
      (∀ l, (W.filter (fun z => z∈graph (a l))).card≤2) ∧
      n*(d-s)≤(W.biUnion pencil).card ∧ n*d ≤ (W.biUnion pencil).card + n.choose 2 from go s le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨∅,by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨W,ncard,oldRich,axes,cap,hits,hitsSharp⟩ := ih (by omega)
    let mark := fun l => W.filter (fun z => z∈graph (a l))
    let H := univ.filter (fun l => 2≤(mark l).card)
    have pack := HistoryHeavy.pair_packing H W mark 2
      (fun _ _ => filter_subset _ _) (fun _ hl => (mem_filter.mp hl).2)
      (fun _ _ _ _ ne _ xl _ yl xm ym => meet unique ne (mem_filter.mp xl).2
        (mem_filter.mp yl).2 (mem_filter.mp xm).2 (mem_filter.mp ym).2)
    have hBound : H.card≤s*s := by
      have h := (Nat.mul_le_mul (show W.card≤s by omega) (show W.card-1≤s by omega))
      simp at pack
      omega
    let cross := fun (z : Cell q) =>
      (({z.1} : Finset (Fin q)) ×ˢ univ) ∪ (univ ×ˢ ({z.2} : Finset (Fin q)))
    have crossBound (z) : (cross z).card≤2*q := by
      simpa [cross, two_mul] using card_union_le
        (({z.1} : Finset (Fin q)) ×ˢ (univ : Finset (Fin q)))
        ((univ : Finset (Fin q)) ×ˢ ({z.2} : Finset (Fin q)))
    let blocked := H.biUnion (BoardLines a) ∪ W.biUnion cross
    have sizeBad : blocked.card≤(s*s+2*s)*q := by
      have sec := card_biUnion_le_card_mul H (BoardLines a) q (fun l _ => (graph_card (a l)).le)
      have xAx := card_biUnion_le_card_mul W cross (2*q) (fun z _ => crossBound z)
      have h := (card_union_le (H.biUnion (BoardLines a)) (W.biUnion cross)).trans (Nat.add_le_add sec xAx)
      have h' := Nat.add_le_add (Nat.mul_le_mul_right q hBound)
        (Nat.mul_le_mul_right (2*q) (show W.card≤s by omega))
      exact (h.trans h').trans_eq (by ring)
    have existsFree : ¬ rich T a d ⊆ blocked := fun it => (not_lt_of_ge (card_le_card it)) (lt_of_le_of_lt sizeBad many)
    obtain ⟨x,high,available⟩ := not_subset.mp existsFree
    have noAxis (z) (hz : z∈W) : z.1≠x.1 ∧ z.2≠x.2 := by
      constructor <;> intro same <;> apply available <;> apply mem_union_right <;>
        apply mem_biUnion.mpr <;> refine ⟨z,hz,?_⟩ <;> simp [cross,same]
    have new : x∉W := fun old => (noAxis x old).1 rfl
    have low (l) (xl : x∈graph (a l)) : (mark l).card<2 := by
      by_contra! h
      exact available (mem_union_left _ (mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,h⟩,xl⟩))
    have noCommon (z) (hz : z∈W) : ((pencil x).filter (fun l => z∈graph (a l))).card≤1 := by
      apply card_le_one.mpr
      intro l hl m hm
      by_contra ne
      obtain ⟨xl,zl⟩ := mem_filter.mp hl
      obtain ⟨xm,zm⟩ := mem_filter.mp hm
      exact new ((meet unique ne (mem_filter.mp xl).2 zl (mem_filter.mp xm).2 zm).symm ▸ hz)
    have sub : pencil x ∩ W.biUnion pencil ⊆ W.biUnion (fun z => (pencil x).filter (fun l => z∈graph (a l))) := by
      intro l hl
      obtain ⟨xl,old⟩ := mem_inter.mp hl
      obtain ⟨z,hz,zl⟩ := mem_biUnion.mp old
      exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨xl,(mem_filter.mp zl).2⟩⟩
    have joint : (pencil x ∩ W.biUnion pencil).card ≤ n := by
      simpa [ncard] using (card_le_card sub).trans (card_biUnion_le_card_mul W _ 1 noCommon)
    refine ⟨insert x W,by simp [new,ncard],insert_subset_iff.mpr ⟨high,oldRich⟩,?_,?_,?_,?_⟩
    · intro i
      have bound (f : Cell q → Fin q) (no : ∀ z∈W, f z≠f x) (old : (W.filter (fun z => f z=i)).card≤1) :
          ((insert x W).filter (fun z => f z=i)).card≤1 := by
        by_cases eq : f x=i
        · have vanish : W.filter (fun z => f z=i)=∅ := by
            apply eq_empty_iff_forall_not_mem.mpr
            intro z hz
            exact no z (mem_filter.mp hz).1 ((mem_filter.mp hz).2.trans eq.symm)
          simp [filter_insert,eq,vanish]
        · simpa [filter_insert,eq] using old
      exact ⟨bound Prod.fst (fun z hz => (noAxis z hz).1) (axes i).1,
        bound Prod.snd (fun z hz => (noAxis z hz).2) (axes i).2⟩
    · intro l
      by_cases xl : x∈graph (a l)
      · have inc := card_insert_le x (mark l)
        have lim := low l xl
        simpa only [filter_insert,xl,if_true,mark] using (show (insert x (mark l)).card≤2 by omega)
      · simpa only [filter_insert,xl,if_false] using cap l
    · rw [biUnion_insert,Nat.succ_mul]
      have add := card_union_add_card_inter (pencil x) (W.biUnion pencil)
      have highDeg : d≤(pencil x).card := (mem_filter.mp high).2
      have old : n*(d-s)≤(W.biUnion pencil).card := hits
      by_cases ds : d≤s
      · simp [Nat.sub_eq_zero_of_le ds]
      · have inc : d-s ≤ (pencil x).card - (pencil x ∩ W.biUnion pencil).card := by omega
        have gain := Nat.add_le_add old inc
        exact gain.trans (by omega)
    · rw [biUnion_insert,Nat.succ_mul,show 2=1+1 by rfl,Nat.choose_succ_succ,Nat.choose_one_right]
      change n*d+d ≤ (pencil x ∪ W.biUnion pencil).card + (n+n.choose 2)
      have add := card_union_add_card_inter (pencil x) (W.biUnion pencil)
      have highDeg : d≤(pencil x).card := (mem_filter.mp high).2
      have old : n*d≤(W.biUnion pencil).card+n.choose 2 := hitsSharp
      exact (Nat.add_le_add old highDeg).trans (by omega)

/-- Extract from the original hole pool a task family U with the sharp
    quadratic overlap correction. Every subfamily of U inherits the
    matching and cap-two certificate for its canonically forced centers. -/
theorem dense_instance (H : Finset L) (a : L → Equiv.Perm (Fin q)) (s d : ℕ)
    (hq : 1<q)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (density : (s*s+2*s)*q+q*d < H.card) :
    ∃ W : Finset (Cell q), ∃ U : Finset L, W.card=s ∧ W⊆rich H a d ∧ U⊆H ∧
      s*d≤U.card+s.choose 2 ∧
      (∀ l, l∈U ↔ l∈H ∧ ∃ z∈W, z∈graph (a l)) ∧
      (∀ i, (W.filter (fun z => z.1=i)).card≤1 ∧ (W.filter (fun z => z.2=i)).card≤1) ∧
      (∀ l, (W.filter (fun z => a l z.1=z.2)).card≤2) ∧
      (∀ V⊆U, centers V (BoardLines a) s ⊆ W) := by
  classical
  have high := rich_count H a d hq unique
  obtain ⟨W,sw,cells,axes,cap,_,gain⟩ := rich_arc H a s d unique (by omega)
  let U := W.biUnion (through H (BoardLines a))
  have mem (l) : l∈U ↔ l∈H ∧ ∃ z∈W, z∈graph (a l) := by
    constructor
    · intro hl
      obtain ⟨z,hz,hp⟩ := mem_biUnion.mp hl
      exact ⟨(mem_filter.mp hp).1,z,hz,(mem_filter.mp hp).2⟩
    · rintro ⟨hl,z,hz,zl⟩
      exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hl,zl⟩⟩
  refine ⟨W,U,sw,cells,(fun l hl => ((mem l).mp hl).1),gain,mem,axes,?_,?_⟩
  · intro l
    simpa only [mem_graph] using cap l
  · intro V sub
    exact (kernel V (BoardLines a) W s sw.le (fun l hl => ((mem l).mp (sub hl)).2)
      (fun _ _ _ _ ne _ xl _ yl xm ym => meet unique ne xl yl xm ym)).1

#print axioms rich_count
#print axioms rich_arc
#print axioms dense_instance

/-- A finite positive-exponent example. If r=floor(q^(1/6)), the board bound
    q≤64*r^6 holds for r≥1. Density 3*q*r^5 already suffices. The final integer
    inequality gives |U|≥(q/64)^(7/6), with no asymptotic premise. -/
theorem power_example (H : Finset L) (a : L → Equiv.Perm (Fin q)) (r : ℕ)
    (hq : 1<q) (hr : 2≤r) (scale : q≤64*r^6)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (density : 3*q*r^5≤H.card) :
    ∃ W : Finset (Cell q), ∃ U⊆H, W.card=r^2 ∧
      q^7 ≤ 64^7*U.card^6 ∧
      (∀ l, l∈U ↔ l∈H ∧ ∃ z∈W, z∈graph (a l)) ∧
      (∀ i, (W.filter (fun z => z.1=i)).card≤1 ∧ (W.filter (fun z => z.2=i)).card≤1) ∧
      (∀ l, (W.filter (fun z => a l z.1=z.2)).card≤2) := by
  classical
  have pow_le {i j : ℕ} (ij : i≤j) : r^i≤r^j := Nat.pow_le_pow_right (by omega) ij
  have r4 : 2*r^2 < r^4 := by
    have a2 : 4≤r^2 := by nlinarith only [Nat.mul_le_mul hr hr]
    have p2 : 0<r^2 := pow_pos (by omega) 2
    have ge := Nat.mul_le_mul_right (r^2) a2
    nlinarith only [ge,p2]
  have step : r^4+2*r^2<r^5 := by
    have v := Nat.mul_le_mul_right (r^4) hr
    nlinarith only [v,r4]
  have enough : ((r^2)*(r^2)+2*r^2)*q+q*(2*r^5) < H.card := by
    have strict := Nat.mul_lt_mul_of_pos_right step (show 0<q by omega)
    apply lt_of_lt_of_le _ density
    nlinarith only [strict]
  obtain ⟨W,U,sz,_,under,count,mem,axes,cap,_⟩ :=
    dense_instance H a (r^2) (2*r^5) hq unique enough
  have chooseSmall : (r^2).choose 2≤r^7 := by
    rw [Nat.choose_two_right]
    have sub := Nat.mul_le_mul_left (r^2) (Nat.sub_le (r^2) 1)
    have bound : r^2 * (r^2-1)≤r^4 := sub.trans_eq (by ring)
    exact (Nat.div_le_self _ _).trans (bound.trans (pow_le (by decide)))
  have lower : r^7≤U.card := by nlinarith only [count,chooseSmall]
  refine ⟨W,U,under,sz,?_,mem,axes,cap⟩
  calc
    q^7 ≤ (64*r^6)^7 := Nat.pow_le_pow_left scale _
    _ = 64^7*(r^7)^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _)

#print axioms power_example
end Erdos1159.PencilKernel
