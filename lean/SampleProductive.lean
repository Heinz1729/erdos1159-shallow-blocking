import SampleStep

namespace Erdos1159.SampleReuse
open Finset GridRepair PencilKernel Colored
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {q : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

/-- Each append reads the lines actually missed by all earlier cells.
    It removes *every* such line through the selected point. -/
inductive Trace (a : L → Equiv.Perm (Fin q)) (H : Finset L) (η : ℝ) :
    Finset (Cell q) → Finset L → Prop
  | start : Trace a H η ∅ H
  | append {S R} (old : Trace a H η S R) (z : Cell q) (allowed : z∈board S)
      (productive : |(q:ℝ)*deg R a z - R.card| ≤ η*R.card) :
      Trace a H η (insert z S) (R \ through R (BoardLines a) z)

theorem true_residual (a : L → Equiv.Perm (Fin q)) (H : Finset L) (η : ℝ)
    {S R} (run : Trace a H η S R) :
    R⊆H ∧ (∀ l, l∈R ↔ l∈H ∧ ∀ z∈S, z∉graph (a l)) := by
  induction run with
  | start => simp
  | @append A B _ z _ _ ih =>
    refine ⟨(sdiff_subset _ _).trans ih.1,?_⟩
    intro l
    simp only [mem_sdiff,through,mem_filter,BoardLines,ih.2,forall_mem_insert]
    tauto

theorem assignments (a : L → Equiv.Perm (Fin q)) (H : Finset L) (η : ℝ)
    (e1 : η≤1) {S R} (run : Trace a H η S R) :
    ∃ owner : Cell q → Finset L,
      (∀ z∈S, owner z⊆H \ R) ∧
      (∀ z∈S, ∀ l∈owner z, z∈graph (a l)) ∧
      (∀ z∈S, (1-η)*(R.card:ℝ) ≤ (q:ℝ)*(owner z).card) ∧
      ∀ z∈S, ∀ u∈S, z≠u → Disjoint (owner z) (owner u) := by
  classical
  induction run with
  | start => exact ⟨fun _ => ∅,by simp⟩
  | @append A B prev z allowed prod ih =>
    obtain ⟨W,sub,supported,gain,apart⟩ := ih
    let C := through B (BoardLines a) z
    let W' := fun u => if u=z then C else W u
    have subC : C⊆B := filter_subset _ _
    have shr : ((B \ C).card:ℝ) ≤ B.card := by exact_mod_cast card_le_card (sdiff_subset B C)
    have scale := mul_le_mul_of_nonneg_left shr (sub_nonneg.mpr e1)
    have prevH := (true_residual a H η prev).1
    have fresh := (fresh_at allowed).1
    have sep (u) (hu : u∈A) : Disjoint C (W u) := disjoint_left.mpr (fun _ hc hw =>
      (mem_sdiff.mp (sub u hu hw)).2 (subC hc))
    refine ⟨W',?_,?_,?_,?_⟩
    · intro u hu l hl
      rcases mem_insert.mp hu with rfl|hu
      · have hC : l∈C := by simpa [W'] using hl
        exact mem_sdiff.mpr ⟨prevH (subC hC),fun h => (mem_sdiff.mp h).2 hC⟩
      · have hW : l∈W u := by simpa [W',ne_of_mem_of_not_mem hu fresh] using hl
        have old := mem_sdiff.mp (sub u hu hW)
        exact mem_sdiff.mpr ⟨old.1,fun h => old.2 (mem_sdiff.mp h).1⟩
    · intro u hu l hl
      rcases mem_insert.mp hu with rfl|hu
      · have hC : l∈C := by simpa [W'] using hl
        exact (mem_filter.mp hC).2
      · exact supported u hu l (by simpa [W',ne_of_mem_of_not_mem hu fresh] using hl)
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · simp only [W',if_true]
        change _ ≤ (q:ℝ)*deg B a u
        linarith only [scale,(abs_le.mp prod).1]
      · simpa [W',ne_of_mem_of_not_mem hu fresh] using scale.trans (gain u hu)
    · intro u hu v hv ne
      by_cases ueq : u=z
      · subst u
        simpa [W',ne.symm] using sep v ((mem_insert.mp hv).resolve_left ne.symm)
      · have huA := (mem_insert.mp hu).resolve_left ueq
        by_cases veq : v=z
        · subst v; simpa [W',ueq] using (sep u huA).symm
        · simpa [W',ueq,veq] using apart u huA v ((mem_insert.mp hv).resolve_left veq) ne

/-- A productive partial matching. Every recorded group consists of distinct
    actual new hits, and all monitored lines are simultaneously shallow.
    The power interval is two-sided, independently of the given line family. -/
theorem productive (Z : Finset (Cell q)) (a : L → Equiv.Perm (Fin q)) (H : Finset L)
    (η : ℝ) (s b e w K : ℕ) (hq : 1<q) (he : 0<η) (h1 : η<1)
    (hb : 0<b) (hw : 1<w)
    (unique : ∀ l m, l≠m → ∀ i j, a l i=a m i → a l j=a m j → i=j)
    (space : b*q+e+Z.card≤(q-s)^2)
    (mass : (q:ℝ)^3≤(e:ℝ)*η^2*((1-(1+η)/q)^s*H.card))
    (peak : (b+(w-1))^s*Fintype.card L < b^s*w^K) :
    ∃ S : Finset (Cell q), ∃ R : Finset L, S.card=s ∧ Matching S ∧ Trace a H η S R ∧
      (1-(1+η)/q)^s*(H.card:ℝ)≤R.card ∧ (R.card:ℝ)≤(1-(1-η)/q)^s*H.card ∧
      (∀ z∈S, z∉Z) ∧ (∀ l, load a S l<K) := by
  classical
  let lo := 1-(1+η)/(q:ℝ)
  let hi := 1-(1-η)/(q:ℝ)
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have q2 : (2:ℝ)≤q := by exact_mod_cast hq
  have lop : 0<lo := sub_pos.mpr ((div_lt_one qp).mpr (by linarith))
  have hip : 0≤hi := sub_nonneg.mpr ((div_le_one qp).mpr (by linarith))
  have lo1 : lo≤1 := by dsimp [lo]; linarith [div_nonneg (show 0≤1+η by linarith) qp.le]
  have go : ∀ j≤s, ∃ S : Finset (Cell q), ∃ R : Finset L, S.card=j ∧ Matching S ∧
      Trace a H η S R ∧ lo^j*H.card≤R.card ∧ (R.card:ℝ)≤hi^j*H.card ∧
      (∀ z∈S, z∉Z) ∧ b^j*potential a w S≤(b+(w-1))^j*Fintype.card L := by
    intro j
    induction j with
    | zero => intro _; exact ⟨∅,H,by simp,by intro; simp,Trace.start,by simp,by simp,by simp,by simp [potential,load]⟩
    | succ j ih =>
      intro js
      obtain ⟨S,R,sz,mat,run,lower,upper,avoid,old⟩ := ih (by omega)
      have inc := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one lop.le lo1 (show j≤s by omega)) (Nat.cast_nonneg H.card)
      have amount : (q:ℝ)^3≤(e:ℝ)*η^2*R.card := mass.trans (mul_le_mul_of_nonneg_left (inc.trans lower) (by positivity))
      have rpos : 0<R.card := by
        by_contra! hn
        rw [show R.card=0 by omega] at amount
        simp only [Nat.cast_zero,mul_zero] at amount
        exact (not_le_of_gt (pow_pos qp 3)) amount
      let T := board S \ irregular R a η
      let U := T \ Z
      have spare : b*q+e+Z.card ≤ (q-S.card)^2 := space.trans (Nat.pow_le_pow_left (by rw [sz];omega) 2)
      have avail := board_size S
      have err := (crowd R a η he.le unique rpos).trans amount
      have rr : 0<(R.card:ℝ) := by exact_mod_cast rpos
      have countI : (irregular R a η).card≤e := by
        exact_mod_cast ((mul_le_mul_right (pow_pos he 2)).mp ((mul_le_mul_right rr).mp err))
      have cutI := card_sdiff_add_card_inter (board S) (irregular R a η)
      have cutZ := card_sdiff_add_card_inter T Z
      have leI := (card_le_card (inter_subset_right (board S) (irregular R a η))).trans countI
      have leZ := card_le_card (inter_subset_right T Z)
      have room : b*q≤U.card := by dsimp only [U,T] at *;omega
      obtain ⟨z,hz,weight⟩ := potential_step a S U b w (by omega) hb hw.le room ((sdiff_subset _ _).trans (sdiff_subset _ _))
      obtain ⟨inT,unblocked⟩ := mem_sdiff.mp hz
      obtain ⟨allowed,typ⟩ := mem_sdiff.mp inT
      have regular : |(q:ℝ)*deg R a z-R.card|≤η*R.card := by simpa [irregular] using typ
      let C := through R (BoardLines a) z
      have sc : C⊆R := filter_subset _ _
      have count : ((R \ C).card:ℝ)=(R.card:ℝ)-deg R a z := by
        rw [card_sdiff sc,Nat.cast_sub (card_le_card sc)]
      have stepLow : lo*R.card≤(R \ C).card := by
        rw [count]; dsimp [lo]
        apply (mul_le_mul_right qp).mp
        field_simp
        nlinarith only [(abs_le.mp regular).2]
      have stepHigh : ((R \ C).card:ℝ)≤hi*R.card := by
        rw [count]; dsimp [hi]
        apply (mul_le_mul_right qp).mp
        field_simp
        nlinarith only [(abs_le.mp regular).1]
      refine ⟨insert z S,R \ C,by rw [card_insert_of_not_mem (fresh_at allowed).1,sz],
        insert_matching mat allowed,Trace.append run z allowed regular,?_,?_,?_,?_⟩
      · calc
          _ = lo*(lo^j*H.card) := by rw [pow_succ];ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left lower lop.le).trans stepLow
      · calc
          _ ≤ _ := stepHigh.trans (mul_le_mul_of_nonneg_left upper hip)
          _ = _ := by rw [pow_succ]; ring
      · simpa only [forall_mem_insert] using And.intro unblocked avoid
      · calc
          _ = b^j*(b*potential a w (insert z S)) := by rw [pow_succ];ring
          _ ≤ _ := Nat.mul_le_mul_left _ weight
          _ = (b+(w-1))*(b^j*potential a w S) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ old
          _ = _ := by rw [pow_succ];ring
  obtain ⟨S,R,sz,mat,run,lower,upper,avoid,wgt⟩ := go s le_rfl
  refine ⟨S,R,sz,mat,run,lower,upper,avoid,?_⟩
  intro l
  have lew : w^(load a S l)≤potential a w S :=
    single_le_sum (f:=fun v => w^(load a S v)) (fun _ _ => Nat.zero_le _) (mem_univ l)
  have lt := (Nat.mul_le_mul_left (b^s) lew).trans_lt (wgt.trans_lt peak)
  have p := Nat.lt_of_mul_lt_mul_left lt
  by_contra! h
  exact p.not_le (Nat.pow_le_pow_right (by omega) h)

#print axioms assignments
#print axioms productive
end Erdos1159.SampleReuse
