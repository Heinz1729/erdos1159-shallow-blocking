import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.Hall.Finite

/-! Capacitated protection of previously covered lines in a simultaneous
exchange. The batch of inserted points is arbitrary. -/
namespace Erdos1159.CrossPencil
open Finset Configuration
variable {P L : Type*} [Membership P L] [Fintype L] [DecidableEq P] [DecidableEq L]

noncomputable def slice (S : Finset P) (l : L) : Finset P := by
  classical exact S.filter (· ∈ l)

@[simp] theorem mem_slice {S : Finset P} {l : L} {x : P} :
    x ∈ slice S l ↔ x ∈ S ∧ x ∈ l := by classical simp [slice]

def hit (S : Finset P) (l : L) : Prop := (slice S l).Nonempty

private theorem hit_mono {S T : Finset P} (h : S ⊆ T) (l : L) :
    hit S l → hit T l := by
  rintro ⟨x,hx⟩
  exact ⟨x,mem_slice.mpr ⟨h (mem_slice.mp hx).1,(mem_slice.mp hx).2⟩⟩

private theorem slice_union (S T : Finset P) (l : L) :
    slice (S ∪ T) l = slice S l ∪ slice T l := by
  classical ext x; simp; tauto

private theorem slice_mono {S T : Finset P} (h : S ⊆ T) (l : L) :
    slice S l ⊆ slice T l := by
  intro x hx
  exact mem_slice.mpr ⟨h (mem_slice.mp hx).1,(mem_slice.mp hx).2⟩

/-- The lines on which keeping *all* the old points together with all the
new centers would exceed the cap. -/
noncomputable def overloaded (S X : Finset P) (t : ℕ) : Finset L := by
  classical exact univ.filter (fun l : L => t < (slice (S ∪ X) l).card)

@[simp] theorem mem_overloaded {S X : Finset P} {t : ℕ} {l : L} :
    l ∈ overloaded S X t ↔ t < (slice (S ∪ X) l).card := by classical simp [overloaded]

/-- The base is the union of the retained anchors and the incoming centers.
A fragile line has lost its old guarantee when only this base is kept. -/
noncomputable def fragile (S base : Finset P) : Finset L := by
  classical exact univ.filter (fun l : L => hit S l ∧ ¬ hit base l)

@[simp] theorem mem_fragile {S base : Finset P} {l : L} :
    l ∈ fragile S base ↔ hit S l ∧ ¬ hit base l := by classical simp [fragile]

/-- A witness on a fragile line can spend one slot on b if no other overloaded
line passes through that witness. -/
def owns (S : Finset P) (B : Finset L) (m b : L) (y : P) : Prop :=
  y ∈ S ∧ y ∈ m ∧ y ∈ b ∧ ∀ l ∈ B, y ∈ l → l = b

noncomputable def slots (S base : Finset P) (B : Finset L) (t : ℕ) (m : L) :
    Finset (L × ℕ) := by
  classical
  exact (B ×ˢ range t).filter fun p =>
    p.2 < t - (slice base p.1).card ∧ ∃ y, owns S B m p.1 y

private theorem slot_spec {S base : Finset P} {B : Finset L} {t : ℕ} {m : L} {p : L × ℕ}
    (hp : p ∈ slots S base B t m) :
    p.2 < t - (slice base p.1).card ∧ ∃ y, owns S B m p.1 y := by
  classical exact (mem_filter.mp hp).2

private theorem slot_capacity {I : Type*} [Fintype I] (f : I → L × ℕ)
    (inj : Function.Injective f) (capacity : L → ℕ) (room : ∀ m, (f m).2 < capacity (f m).1)
    (b : L) : (univ.filter fun m => (f m).1 = b).card ≤ capacity b := by
  classical
  let F := univ.filter fun m => (f m).1 = b
  let pos (m : F) : Fin (capacity b) :=
    ⟨(f m.val).2, (mem_filter.mp m.property).2 ▸ room m.val⟩
  have one : Function.Injective pos := by
    intro m n e
    apply Subtype.ext
    apply inj
    apply Prod.ext
    · exact (mem_filter.mp m.property).2.trans (mem_filter.mp n.property).2.symm
    · exact congrArg Fin.val e
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective pos one

/-- One Hall matching secures all later orders of insertion. X0 is the first
batch of centers, and X is the whole planned sequence. The retained subset K
is independent of the intermediate set Y. Capacity is booked against the
final X while coverage of old lines must already hold after the first X0. -/
theorem staged_hall_exchange (S X R X0 : Finset P) (t : ℕ) (hR : R ⊆ S)
    (hbase : ∀ l : L, (slice (R ∪ X) l).card ≤ t)
    (hall : ∀ U : Finset ↥(fragile (L:=L) S (R ∪ X0)),
      U.card ≤ (U.biUnion fun m => slots S (R ∪ X) (overloaded S X t) t m.val).card) :
    ∃ K : Finset P, K ⊆ S ∧ R ⊆ K ∧ ∀ Y : Finset P, X0 ⊆ Y → Y ⊆ X →
      (∀ l : L, (slice (K ∪ Y) l).card ≤ t) ∧
      (∀ l : L, hit (K ∪ Y) l ↔ hit (S ∪ Y) l) := by
  classical
  let base := R ∪ X
  let B := overloaded (L:=L) S X t
  let I := ↥(fragile (L:=L) S (R ∪ X0))
  obtain ⟨f,inj,room⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun m : I => slots S base B t m.val)).mp hall
  have spec (m : I) := slot_spec (room m)
  choose y hy using fun m : I => (spec m).2
  let reps : Finset P := univ.image y
  let T := base ∪ reps
  have base_sub : base ⊆ S ∪ X := union_subset_union_left hR
  have reps_sub : reps ⊆ S := by
    intro x hx
    obtain ⟨m,_,rfl⟩ := mem_image.mp hx
    exact (hy m).1
  have inc : T ⊆ S ∪ X := union_subset base_sub (reps_sub.trans (subset_union_left _ _))
  have capT : ∀ b : L, (slice T b).card ≤ t := by
    intro b
    by_cases hb : b ∈ B
    · let F := univ.filter fun m : I => (f m).1 = b
      have sub : slice reps b ⊆ F.image y := by
        intro x hx
        obtain ⟨hr,hl⟩ := mem_slice.mp hx
        obtain ⟨m,_,rfl⟩ := mem_image.mp hr
        have hm := (hy m).2.2.2 b hb hl
        exact mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_univ _,hm.symm⟩,rfl⟩
      have many : (slice reps b).card ≤ t-(slice base b).card :=
        (card_le_card sub).trans (card_image_le.trans
          (slot_capacity f inj (fun l => t-(slice base l).card) (fun m => (spec m).1) b))
      have hc := hbase b
      change (slice (base ∪ reps) b).card ≤ t
      rw [slice_union]
      exact (card_union_le _ _).trans (by change (slice base b).card ≤ t at hc; omega)
    · exact (card_le_card (slice_mono inc b)).trans
        (le_of_not_gt fun bad => hb (mem_overloaded.mpr bad))
  let K := R ∪ reps
  have hK : K ⊆ S := union_subset hR reps_sub
  refine ⟨K,hK,subset_union_left _ _,?_⟩
  intro Y h0 hY
  have small : K ∪ Y ⊆ T := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_union_left _ (mem_union_left _ h)
      · exact mem_union_right _ h
    · exact mem_union_left _ (mem_union_right _ (hY h))
  refine ⟨fun l => (card_le_card (slice_mono small l)).trans (capT l),?_⟩
  intro m
  refine ⟨hit_mono (union_subset_union_left hK) m,?_⟩
  have init : R ∪ X0 ⊆ K ∪ Y := union_subset_union (subset_union_left _ _) h0
  intro h
  by_cases hb : hit (R ∪ X0) m
  · exact hit_mono init m hb
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hSX,hl⟩ := mem_slice.mp hx
    rcases mem_union.mp hSX with hs|hx
    · have old : hit S m := ⟨x,mem_slice.mpr ⟨hs,hl⟩⟩
      let i : I := ⟨m,mem_fragile.mpr ⟨old,hb⟩⟩
      have rep : y i ∈ reps := mem_image.mpr ⟨i,mem_univ _,rfl⟩
      exact ⟨y i,mem_slice.mpr ⟨mem_union_left _ (mem_union_right _ rep),(hy i).2.1⟩⟩
    · exact ⟨x,mem_slice.mpr ⟨mem_union_right _ hx,hl⟩⟩

/-- Arbitrary old anchors and all new centers remain. Exactly the lines touched
by the old set or by the new centers are hit. -/
theorem simultaneous_hall_exchange (S X R : Finset P) (t : ℕ) (hR : R ⊆ S)
    (hbase : ∀ l : L, (slice (R ∪ X) l).card ≤ t)
    (hall : ∀ U : Finset ↥(fragile (L:=L) S (R ∪ X)),
      U.card ≤ (U.biUnion fun m => slots S (R ∪ X) (overloaded S X t) t m.val).card) :
    ∃ T : Finset P, R ∪ X ⊆ T ∧ T ⊆ S ∪ X ∧
      (∀ l : L, (slice T l).card ≤ t) ∧ (∀ l : L, hit T l ↔ hit (S ∪ X) l) := by
  obtain ⟨K,hK,keep,allY⟩ := staged_hall_exchange S X R X t hR hbase hall
  exact ⟨K ∪ X,union_subset_union_left keep,union_subset_union_left hK,
    allY X (Subset.rfl) (Subset.rfl)⟩

/-- A deprioritized singleton which no planned center hits must retain its
original owner in every feasible exchange. -/
theorem forced_singleton_owner (S X T : Finset P) (l : L) (y : P)
    (one : slice S l = {y}) (miss : ¬ hit X l) (sub : T ⊆ S ∪ X)
    (covered : hit T l) : y ∈ T := by
  classical
  obtain ⟨x,hx⟩ := covered
  obtain ⟨ht,hl⟩ := mem_slice.mp hx
  rcases mem_union.mp (sub ht) with hs|hi
  · have eq : x ∈ ({y} : Finset P) := one ▸ mem_slice.mpr ⟨hs,hl⟩
    exact mem_singleton.mp eq ▸ ht
  · exact False.elim (miss ⟨x,mem_slice.mpr ⟨hi,hl⟩⟩)

noncomputable def privateLines (S : Finset P) (y : P) : Finset L := by
  classical exact univ.filter (fun l : L => slice S l = {y})

noncomputable def offLine (S : Finset P) (b : L) : Finset P := by
  classical exact S.filter (fun x => x ∉ b)

/-- When y is removed from a non-private line b, each distinct old private line
through y needs a distinct replacement center off b. This allows arbitrary
deletions, and uses the unique join axiom of a projective plane. -/
theorem outside_replacement_budget [ProjectivePlane P L] (S T : Finset P)
    (y : P) (b : L) (hy : y ∉ T) (hb : y ∈ b) (hbig : 2 ≤ (slice S b).card)
    (protect : ∀ l : L, hit S l → hit T l) :
    (privateLines (L:=L) S y).card ≤ (offLine (T \ S) b).card := by
  classical
  let D := privateLines (L:=L) S y
  have one (l : D) : slice S l.val = {y} := (mem_filter.mp l.property).2
  have belongs (l : D) : y ∈ slice S l.val := (one l).symm ▸ mem_singleton_self y
  have get (l : D) : ∃ x ∈ ((T \ S).filter fun x => x ∉ b), x ∈ l.val := by
    obtain ⟨x,hx⟩ := protect l.val ⟨y,belongs l⟩
    obtain ⟨ht,hl⟩ := mem_slice.mp hx
    have ne : y ≠ x := fun e => hy (e ▸ ht)
    have ns : x ∉ S := by
      intro hs
      have eq : x ∈ ({y} : Finset P) := one l ▸ mem_slice.mpr ⟨hs,hl⟩
      exact ne (mem_singleton.mp eq).symm
    have nb : x ∉ b := by
      intro hxb
      have line_eq := (Nondegenerate.eq_or_eq (mem_slice.mp (belongs l)).2 hl hb hxb).resolve_left ne
      have bad := one l
      rw [line_eq] at bad
      rw [bad,card_singleton] at hbig
      omega
    exact ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,ns⟩,nb⟩,hl⟩
  choose pt hpt hline using get
  let g : D → ↥((T \ S).filter fun x => x ∉ b) := fun l => ⟨pt l,hpt l⟩
  have inj : Function.Injective g := by
    intro l m eq
    have e : pt l = pt m := congrArg Subtype.val eq
    have ne : y ≠ pt l := fun he => hy (he ▸ (mem_sdiff.mp (mem_filter.mp (hpt l)).1).1)
    have same := (Nondegenerate.eq_or_eq (mem_slice.mp (belongs l)).2 (hline l)
      (mem_slice.mp (belongs m)).2 (e ▸ hline m)).resolve_left ne
    exact Subtype.ext same
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj

/-- If every old owner on a full b would need more replacement centers off b
than actually arrive there, an exchange cannot add any new center on b. -/
theorem locked_saturated_line [ProjectivePlane P L] (S T : Finset P) (t : ℕ)
    (b : L) (ht : 2 ≤ t) (full : (slice S b).card = t)
    (hcap : (slice T b).card ≤ t) (protect : ∀ l : L, hit S l → hit T l)
    (hard : ∀ y ∈ slice S b, (offLine (T \ S) b).card < (privateLines (L:=L) S y).card) :
    slice T b = slice S b := by
  classical
  have keep : slice S b ⊆ slice T b := by
    intro y hy
    obtain ⟨_,hb⟩ := mem_slice.mp hy
    apply mem_slice.mpr
    refine ⟨?_,hb⟩
    by_contra missing
    exact (not_lt_of_ge (outside_replacement_budget S T y b missing hb (full ▸ ht) protect))
      (hard y hy)
  exact (eq_of_subset_of_card_le keep (full ▸ hcap)).symm

end Erdos1159.CrossPencil

#print axioms Erdos1159.CrossPencil.staged_hall_exchange
#print axioms Erdos1159.CrossPencil.simultaneous_hall_exchange
#print axioms Erdos1159.CrossPencil.forced_singleton_owner
#print axioms Erdos1159.CrossPencil.outside_replacement_budget
#print axioms Erdos1159.CrossPencil.locked_saturated_line
