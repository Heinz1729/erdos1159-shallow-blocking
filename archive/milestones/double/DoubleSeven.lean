import Mathlib.Data.List.Perm

namespace Erdos1159.DoubleSeven

def residues := List.range 7
def allLines := List.range 57
def guard : List Nat := [5,4,2,1,0,3,6]
def active : List Nat := [4,2,1,3,6,5,0]
def target₁ : List Nat := [6,1,2,3,5,4,0]
def target₂ : List Nat := [4,2,1,5,0,3,6]

/-- Point 7*x+y is affine. Point 56 is the vertical point at infinity.
    Lines 0..48 are 7*m+b, 49..55 are vertical, and 56 is at infinity. -/
def onLine (point line : Nat) : Bool :=
  if point == 56 then line >= 49
  else if line < 49 then point % 7 == (line / 7 * (point / 7) + line % 7) % 7
  else if line < 56 then point / 7 == line - 49
  else false

def graph (p : List Nat) := residues.map fun x => 7*x + p.get! x
def pair (p r : List Nat) := 56 :: (graph p ++ graph r).eraseDups
def holes (s : List Nat) := allLines.filter fun l => !(s.any fun v => onLine v l)
def capFour (s : List Nat) := allLines.all fun l => (s.filter fun v => onLine v l).length ≤ 4
def seed := pair guard active
def initialHoles : List Nat := [17,21,30,38,42,44]

/-- For a frozen graph, only its own holes can end up empty. Required lines
    were hit by the seed. A gain is witnessed by a hit on a seed hole. -/
def improves (fixed movable : List Nat) : Bool :=
  let h := holes (56 :: graph fixed)
  let needed := h.filter fun l => !initialHoles.contains l
  let hits := fun l => (graph movable).any fun v => onLine v l
  needed.all hits && initialHoles.any hits

def stuckTest (fixed p : List Nat) : Bool :=
  !improves fixed p || !capFour (pair fixed p)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Split the exhaustive checks to keep the kernel's working set small.
private theorem frozenGuard : residues.permutations.all (stuckTest guard) = true := by decide
private theorem frozenActive : residues.permutations.all (stuckTest active) = true := by decide

theorem neither_single_layer_moves (fixed p : List Nat)
    (hf : fixed = guard ∨ fixed = active) (hp : p.Perm residues)
    (capacity : capFour (pair fixed p) = true) : improves fixed p = false := by
  have hm := List.mem_permutations.mpr hp
  have hh : stuckTest fixed p = true := by
    rcases hf with rfl | rfl
    · exact (List.all_eq_true.mp frozenGuard) p hm
    · exact (List.all_eq_true.mp frozenActive) p hm
  simpa [stuckTest, capacity] using hh

def edits : List (Bool × Nat) :=
  [(false,11),(true,6),(false,40),(true,26),(false,34),(true,8),
   (false,5),(true,39),(false,22),(true,33)]
def applyEdit (s : List Nat) (e : Bool × Nat) :=
  if e.1 then e.2 :: s else s.erase e.2
def atStep (i : Nat) := (edits.take i).foldl applyEdit seed

def escape : List (Bool × Nat) :=
  [(false,9),(true,36),(false,33),(true,43)]
def escapeStep (i : Nat) := (escape.take i).foldl applyEdit (atStep 10)

theorem protected_double_exchange :
    holes seed = initialHoles ∧
    ([guard,active,target₁,target₂].all fun p => decide (p.Perm residues)) = true ∧
    ((List.range 11).all fun i => capFour (atStep i) &&
      (atStep i).length == 15-i%2 && decide (atStep i).Nodup) = true ∧
    ((List.range 10).all fun i =>
      (holes (atStep (i+1))).all (holes (atStep i)).contains) = true ∧
    (atStep 10).Perm (pair target₁ target₂) ∧
    holes (atStep 10) = [17,30,42] := by decide

#print axioms neither_single_layer_moves
#print axioms protected_double_exchange

theorem protected_escape_to_blocker :
    ((List.range 5).all fun i => capFour (escapeStep i) &&
      (escapeStep i).length == 15-i%2 && decide (escapeStep i).Nodup) = true ∧
    ((List.range 4).all fun i =>
      (holes (escapeStep (i+1))).all (holes (escapeStep i)).contains) = true ∧
    holes (escapeStep 4) = [] ∧
    ((List.range 49).all fun v => !([17,30,42].all (onLine v))) = true := by decide
#print axioms protected_escape_to_blocker
end Erdos1159.DoubleSeven
