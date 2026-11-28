import FreshBinaryField

namespace Erdos1159.FreshStrict

open Finset Function BinaryInterceptField FreshBinaryField

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

def value (s u x : K) : K := s*(Equiv.swap 0 u x)^2

def graph (s u : K) : Finset (K × K) :=
  univ.image (fun x : K => (x,value s u x))

@[simp] theorem mem_graph {s u x y : K} : (x,y) ∈ graph s u ↔ y = value s u x := by
  simp [graph, eq_comm]

theorem permutes {s : K} (hs : s ≠ 0) (u : K) : Bijective (value s u) := by
  have inj : Injective (value s u) := by
    intro x y h
    have eqn := mul_left_cancel₀ hs h
    change (Equiv.swap 0 u x)^2 = (Equiv.swap 0 u y)^2 at eqn
    have zero : (Equiv.swap 0 u x - Equiv.swap 0 u y)^2 = 0 := by
      rw [CharTwo.sub_eq_add, CharTwo.add_sq, eqn, CharTwo.add_self_eq_zero]
    exact (Equiv.swap 0 u).injective (sub_eq_zero.mp (pow_eq_zero zero))
  exact ⟨inj, Finite.injective_iff_surjective.mp inj⟩

theorem distinct_graphs {s t u v : K} (hs : s ≠ 0) (ht : t ≠ 0)
    (st : s ≠ t) (uv : u ≠ v) (hc : s*u^2 ≠ t*v^2) : Disjoint (graph s u) (graph t v) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ h1 h2
  have h := (mem_graph.mp h1).symm.trans (mem_graph.mp h2)
  by_cases x0 : x=0
  · subst x; exact hc (by simpa [value] using h)
  by_cases xu : x=u
  · subst x
    have hn := mul_ne_zero ht (pow_ne_zero 2 x0)
    apply hn
    simpa [value,Equiv.swap_apply_of_ne_of_ne x0 uv] using h.symm
  by_cases xv : x=v
  · subst x
    have hn := mul_ne_zero hs (pow_ne_zero 2 x0)
    apply hn
    simpa [value,Equiv.swap_apply_of_ne_of_ne x0 xu] using h
  apply st
  apply mul_right_cancel₀ (pow_ne_zero 2 x0)
  simpa [value,Equiv.swap_apply_of_ne_of_ne x0 xu,Equiv.swap_apply_of_ne_of_ne x0 xv] using h

theorem avoids_original {a s u x : K} (ha : a ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0)
    (sa : s ≠ a) : value s u x ≠ a*x^2 := by
  intro h
  by_cases x0 : x=0
  · subst x; exact (mul_ne_zero hs (pow_ne_zero 2 hu)) (by simpa [value] using h)
  by_cases xu : x=u
  · subst x; exact (mul_ne_zero ha (pow_ne_zero 2 hu)) (by simpa [value] using h.symm)
  exact sa (mul_right_cancel₀ (pow_ne_zero 2 x0)
    (by simpa [value,Equiv.swap_apply_of_ne_of_ne x0 xu] using h))

theorem avoids_anchor {r s u v : K} (hr : r ≠ 0) (hu : u ≠ 0)
    (same : r=s → u=v) : (u,r*u^2) ∉ graph s v := by
  intro h
  have val := mem_graph.mp h
  by_cases eq : u=v
  · subst v; exact (mul_ne_zero hr (pow_ne_zero 2 hu)) (by simpa [value] using val)
  apply eq
  apply same
  apply mul_right_cancel₀ (pow_ne_zero 2 hu)
  simpa [value,Equiv.swap_apply_of_ne_of_ne hu eq] using val

/-- The permanent graph and the two nonzero endpoints of the cuts in the
    final two parabolas. The shared origin belongs to the permanent graph. -/
def guard (a d e u v : K) : Finset (K × K) :=
  support {a} ∪ {(u,d*u^2),(v,e*v^2)}

def endpoint (a d e u v : K) : Finset (K × K) :=
  guard a d e u v ∪ (graph d u ∪ graph e v)

theorem restore {a d e u v : K} :
    support {a,d,e} ⊆ endpoint a d e u v := by
  rintro ⟨x,y⟩ hp
  have hnon : ({a,d,e} : Finset K).Nonempty := ⟨a,by simp⟩
  have ha : ({a} : Finset K).Nonempty := ⟨a,by simp⟩
  obtain ⟨s,hs,hy⟩ := (mem_support hnon).mp hp
  by_cases x0 : x=0
  · subst x
    have yy : y=0 := by simpa using hy
    subst y
    apply mem_union_left
    apply mem_union_left
    exact (mem_support ha).mpr ⟨a,by simp,by simp⟩
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with h | h | h
  · subst s
    exact mem_union_left _ (mem_union_left _ ((mem_support ha).mpr ⟨a,by simp,hy⟩))
  · subst s
    by_cases eq : x=u
    · subst x; subst y; exact mem_union_left _ (mem_union_right _ (by simp))
    exact mem_union_right _ (mem_union_left _ (mem_graph.mpr
      (by simpa [value,Equiv.swap_apply_of_ne_of_ne x0 eq] using hy)))
  · subst s
    by_cases eq : x=v
    · subst x; subst y; exact mem_union_left _ (mem_union_right _ (by simp))
    exact mem_union_right _ (mem_union_right _ (mem_graph.mpr
      (by simpa [value,Equiv.swap_apply_of_ne_of_ne x0 eq] using hy)))

/-- Arbitrarily many tagged old/new layers can be made simultaneously
    disjoint, including disjointness from the permanent anchors. -/
theorem strict_system {I : Type*} (a : K) (s u : I → K) (last next : I)
    (ha : a ≠ 0) (hs : ∀ i, s i ≠ 0) (hu : ∀ i, u i ≠ 0)
    (away : ∀ i, s i ≠ a) (sc : Injective s) (ur : Injective u)
    (oc : Injective (fun i => s i*(u i)^2)) :
    (∀ i, Bijective (value (s i) (u i))) ∧
    (∀ i j, i ≠ j → Disjoint (graph (s i) (u i)) (graph (s j) (u j))) ∧
    (∀ i, Disjoint (graph (s i) (u i)) (guard a (s last) (s next) (u last) (u next))) := by
  refine ⟨fun i => permutes (hs i) (u i), fun i j hij => ?_, fun i => ?_⟩
  · exact distinct_graphs (hs i) (hs j) (fun h => hij (sc h)) (fun h => hij (ur h))
      (fun h => hij (oc h))
  · apply disjoint_left.mpr
    rintro ⟨x,y⟩ hit g
    rcases mem_union.mp g with fixed | anchors
    · have ne : ({a}:Finset K).Nonempty := ⟨a,by simp⟩
      obtain ⟨r,hr,eq⟩ := (mem_support ne).mp fixed
      have ra := mem_singleton.mp hr
      subst r
      exact avoids_original ha (hs i) (hu i) (away i) ((mem_graph.mp hit).symm.trans eq)
    · simp only [mem_insert,mem_singleton] at anchors
      rcases anchors with eq | eq
      · exact avoids_anchor (hs last) (hu last) (fun h => congrArg u (sc h)) (eq ▸ hit)
      · exact avoids_anchor (hs next) (hu next) (fun h => congrArg u (sc h)) (eq ▸ hit)

theorem strict_blocker {a d : K} (ha : a ≠ 0) (hd : d ≠ 0) (he : a+d ≠ 0)
    (u v : K) (l : Line K) : 1 ≤ load (endpoint a d (a+d) u v) l := by
  have lo := (projective_cap_six ha hd he l).1
  rw [← triple_load] at lo
  exact lo.trans (load_mono restore l)

/-- The swaps can use inverse coefficients, so their domains and their
    new values at zero are the very same set of distinct field elements. -/
theorem inverse_cut {s : K} (hs : s ≠ 0) : s*(s⁻¹)^2 = s⁻¹ := by
  rw [pow_two,← mul_assoc,mul_inv_cancel hs,one_mul]

theorem canonical_system {I : Type*} (a : K) (s : I → K) (k l : I)
    (ha : a ≠ 0) (hs : ∀ i, s i ≠ 0) (away : ∀ i, s i ≠ a) (sc : Injective s) :
    (∀ i, Bijective (value (s i) (s i)⁻¹)) ∧
    (∀ i j, i ≠ j → Disjoint (graph (s i) (s i)⁻¹) (graph (s j) (s j)⁻¹)) ∧
    (∀ i, Disjoint (graph (s i) (s i)⁻¹) (guard a (s k) (s l) (s k)⁻¹ (s l)⁻¹)) := by
  apply strict_system a s (fun i => (s i)⁻¹) k l ha hs (fun i => inv_ne_zero (hs i)) away sc
  · exact fun _ _ h => sc (inv_injective h)
  · intro i j h
    dsimp only at h
    rw [inverse_cut (hs i),inverse_cut (hs j)] at h
    exact sc (inv_injective h)

theorem card_graph (s u : K) : (graph s u).card = Fintype.card K := by
  unfold graph
  rw [card_image_of_injective,card_univ]
  exact fun _ _ h => congrArg Prod.fst h

private theorem stage_difference {α : Type*} [DecidableEq α] {G B D : Finset α}
    (hg : Disjoint D G) (hb : Disjoint D B) : (G ∪ D) \ (G ∪ B) = D := by
  ext p
  have hg' : p ∈ D → p ∉ G := fun hp => disjoint_left.mp hg hp
  have hb' : p ∈ D → p ∉ B := fun hp => disjoint_left.mp hb hp
  simp only [mem_sdiff,mem_union]
  tauto

/-- Simultaneously retire two entire permutations and install two others.
    Cardinalities refer to the actual differences of endpoint point sets. -/
theorem canonical_balanced_exchange {a b c d : K}
    (distinct : [a,b,c,d,a+d].Nodup) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hd : d≠0) (he : a+d≠0) :
    let e := a+d
    let G := guard a d e d⁻¹ e⁻¹
    let S := G ∪ (graph b b⁻¹ ∪ graph c c⁻¹)
    let T := endpoint a d e d⁻¹ e⁻¹
    (T \ S).card = 2*Fintype.card K ∧ (S \ T).card = 2*Fintype.card K ∧
    ∀ line, 1 ≤ load T line := by
  dsimp only
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.mem_nil_iff,
    not_false_eq_true,List.nodup_nil,and_true,not_or] at distinct
  rcases distinct with ⟨⟨ab,ac,ad,ae⟩,⟨bc,bd,be⟩,⟨cd,ce⟩,de⟩
  let I := {s : K // s≠0 ∧ s≠a}
  let i : I := ⟨b,hb,Ne.symm ab⟩
  let j : I := ⟨c,hc,Ne.symm ac⟩
  let k : I := ⟨d,hd,Ne.symm ad⟩
  let l : I := ⟨a+d,he,Ne.symm ae⟩
  obtain ⟨_,pair,gu⟩ := canonical_system a (fun z : I => z.val) k l ha
    (fun z => z.property.1) (fun z => z.property.2) Subtype.val_injective
  have old := pair i j (fun h => bc (congrArg Subtype.val h))
  have new := pair k l (fun h => de (congrArg Subtype.val h))
  have cross : Disjoint (graph b b⁻¹ ∪ graph c c⁻¹)
      (graph d d⁻¹ ∪ graph (a+d) (a+d)⁻¹) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨pair i k (fun h => bd (congrArg Subtype.val h)),
        pair i l (fun h => be (congrArg Subtype.val h))⟩,
       disjoint_union_right.mpr ⟨pair j k (fun h => cd (congrArg Subtype.val h)),
        pair j l (fun h => ce (congrArg Subtype.val h))⟩⟩
  refine ⟨?_,?_,strict_blocker ha hd he _ _⟩
  · unfold endpoint
    rw [stage_difference (disjoint_union_left.mpr ⟨gu k,gu l⟩) cross.symm,
        card_union_of_disjoint new,card_graph,card_graph,two_mul]
  · unfold endpoint
    rw [stage_difference (disjoint_union_left.mpr ⟨gu i,gu j⟩) cross,
        card_union_of_disjoint old,card_graph,card_graph,two_mul]

#print axioms strict_system
#print axioms strict_blocker
#print axioms canonical_system
#print axioms canonical_balanced_exchange
end Erdos1159.FreshStrict
