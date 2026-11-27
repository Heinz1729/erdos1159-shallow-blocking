import SampleDiagonal

namespace Erdos1159.SampleReuse
open Finset Real Filter Configuration GeometryPair
open ProjectivePlane (order)
open scoped Topology
attribute [local instance] Classical.propDecidable
universe u v

/-- Use the actual first-layer misses for the second pass. The lower scale
    h can be any superlinear threshold below exp(-2) times the task count. -/
theorem two_pass (g h : ℕ → ℕ)
    (sparse : Tendsto (fun q : ℕ => (g q:ℝ)/q) atTop (𝓝 0))
    (rich : Tendsto (fun q : ℕ => (h q:ℝ)/q) atTop atTop) :
    ∃ err : ℕ→ℝ, Tendsto err atTop (𝓝 0) ∧
      Tendsto (fun q => (exp (-1)+err q)^2) atTop (𝓝 (exp (-2))) ∧
      ∀ᶠ q : ℕ in atTop, ∀ (P : Type u) (L : Type v) [Membership P L] [ProjectivePlane P L]
        [Fintype P] [Fintype L], order P L=q → ∀ (F : Frame P L) (H : Finset (Across F)) (bad : P → Prop),
        (h q:ℝ)≤exp (-2)*H.card →
        (∀ l : L, (F.r∈l ∨ F.c∈l) → l≠F.horizon →
          (univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad p)).card≤g q) →
        ∃ A B : Finset P, A.card=q ∧ B.card=q ∧ Disjoint A B ∧
          (∀ p∈A∪B, p∉F.horizon ∧ ¬bad p) ∧
          (∀ l : L, ((A.filter (fun p => p∈l)).card:ℝ)≤err q*log q ∧
                     ((B.filter (fun p => p∈l)).card:ℝ)≤err q*log q) ∧
          (∀ l : L, (F.r∈l ∨ F.c∈l) → ((A∪B).filter (fun p => p∈l)).card≤2) ∧
          ((H.filter (fun l => ∀ p∈A∪B, p∉l.val)).card:ℝ)≤(exp (-1)+err q)^2*H.card := by
  classical
  have smallOne : Tendsto (fun q : ℕ => (1:ℝ)/q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨err,lim,ev⟩ := physical_nearly_all.{u,v} (fun q => g q+1) h
    (by simpa [add_div] using sparse.add smallOne) rich
  have square : exp (-1)^2=exp (-2) := by rw [sq,←exp_add];norm_num
  refine ⟨err,lim,?_,?_⟩
  · simpa only [add_zero,square] using (tendsto_const_nhds.add lim : Tendsto (fun q => exp (-1)+err q) _ _).pow 2
  filter_upwards [ev] with q ke
  obtain ⟨ep,run⟩ := ke
  intro P L _ _ _ _ ord F H bad plentiful board
  have hH' : (h q:ℝ)≤H.card := plentiful.trans (by
    simpa using mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (by norm_num : (-2:ℝ)≤0)) (Nat.cast_nonneg H.card))
  have hH : h q≤H.card := by exact_mod_cast hH'
  obtain ⟨A,C,_,sz,ca,_,fresh,capA,axA,_,_,resA⟩ := run P L ord F H bad hH
    (fun l ax hor => (board l ax hor).trans (Nat.le_succ _))
  let R := H.filter (fun l => ∀ p∈A, p∉l.val)
  have rCap : (R.card:ℝ)≤(exp (-1)+err q)*H.card := (by
    exact_mod_cast card_le_card (show R⊆H.filter (fun l => ∀ p∈C, p∉l.val) from
      fun l hl => mem_filter.mpr ⟨(mem_filter.mp hl).1,fun p hp => (mem_filter.mp hl).2 p (ca hp)⟩) :
      (R.card:ℝ)≤(H.filter (fun l => ∀ p∈C,p∉l.val)).card).trans resA
  let T := if h q≤R.card then R else H
  have ht : h q≤T.card := by dsimp [T];split_ifs with c;exact c;exact hH
  let bad' := fun p => bad p ∨ p∈A
  have newBoard (l : L) (ax : F.r∈l ∨ F.c∈l) (hor : l≠F.horizon) :
      (univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad' p)).card ≤ g q+1 := by
    have sub : univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad' p) ⊆
        univ.filter (fun p : P => p∈l ∧ p∉F.horizon ∧ bad p) ∪ A.filter (fun p => p∈l) := by
      rintro p hp
      obtain ⟨_,pl,aff,old|ha⟩ := mem_filter.mp hp
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,pl,aff,old⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,pl⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (board l ax hor) (axA l ax)))
  obtain ⟨B,D,_,szB,db,_,freshB,capB,axB,_,_,resB⟩ := run P L ord F T bad' ht
    (fun l ax hor => by
      convert newBoard l ax hor using 1
      apply congrArg Finset.card
      ext p
      simp only [mem_filter])
  refine ⟨A,B,sz,szB,disjoint_left.mpr (fun p ha hb => (freshB p hb).2 (Or.inr ha)),?_,fun l => ⟨capA l,capB l⟩,?_,?_⟩
  · intro p hp
    exact (mem_union.mp hp).elim (fresh p) (fun hb => ⟨(freshB p hb).1,fun x => (freshB p hb).2 (Or.inl x)⟩)
  · intro l ax
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add (axA l ax) (axB l ax))
  · let U := H.filter (fun l => ∀ p∈A∪B, p∉l.val)
    have ur : U ⊆ R := fun l hl => mem_filter.mpr ⟨(mem_filter.mp hl).1,
      fun p hp => (mem_filter.mp hl).2 p (mem_union_left _ hp)⟩
    have xp : 0≤exp (-1)+err q := by positivity
    by_cases many : h q≤R.card
    · have ud : U⊆T.filter (fun l => ∀ p∈D, p∉l.val) := fun l hl =>
        mem_filter.mpr ⟨(show T=R from if_pos many) ▸ ur hl,fun p hp => (mem_filter.mp hl).2 p (mem_union_right _ (db hp))⟩
      have bound : (U.card:ℝ)≤_ := (by exact_mod_cast card_le_card ud :
        (U.card:ℝ)≤(T.filter (fun l => ∀ p∈D,p∉l.val)).card).trans resB
      rw [show T=R from if_pos many] at bound
      exact bound.trans ((mul_le_mul_of_nonneg_left rCap xp).trans_eq (by ring))
    · have size : U.card≤h q := (card_le_card ur).trans (Nat.le_of_not_ge many)
      have cmp : exp (-2)≤(exp (-1)+err q)^2 := square ▸ pow_le_pow_left (exp_pos (-1)).le (le_add_of_nonneg_right ep.le) 2
      exact (by exact_mod_cast size : (U.card:ℝ)≤h q).trans (plentiful.trans (mul_le_mul_of_nonneg_right cmp (Nat.cast_nonneg H.card)))

#print axioms two_pass
end Erdos1159.SampleReuse
