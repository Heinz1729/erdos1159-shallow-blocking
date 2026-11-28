import Lean

/- The affine chart of PG(2,17) has rows x, columns y.  We permanently
   include the vertical point at infinity.  Each line is encoded by a
   distinct identifier from 0 through 306. -/
namespace PairedRectangles17
def residues := List.range 17
def guard : List (List Nat) :=
  [[0,10,15,12,6,14,3,8,13,1,2,5,11,9,4,7,16],
   [3,11,1,14,10,5,8,9,2,16,6,13,15,4,0,7,12],
   [14,8,13,9,6,10,1,15,7,3,11,5,16,2,0,12,4]]
def active := [6,15,5,10,14,11,2,13,8,7,16,0,1,12,3,9,4]
def pairs := [(10,11), (8,14), (0,6), (1,15)]
def route (mask x : Nat) : Nat :=
  (pairs.enum.foldl (fun a pair =>
    let (i,(r,s)) := pair
    if mask.testBit i then
      if x == r then s else if x == s then r else a
    else a) x)
def value (mask x : Nat) := active.get! (route mask x)
def row (mask x : Nat) :=
  (value mask x :: guard.map (fun p => p.get! x)).eraseDups
def incidence (mask line : Nat) : List Nat :=
  if line < 289 then
    residues.filter fun x => (row mask x).contains ((line / 17*x + line % 17) % 17)
  else if line < 306 then
    17 :: row mask (line-289)
  else [17]
def counts (mask : Nat) : Nat × Nat × Nat :=
  (((residues.map (fun x => (row mask x).length)).foldl (· + ·) 0 + 1),
   (List.range 307).foldl (fun acc line =>
      let k := (incidence mask line).length
      (acc.1 + (k == 0).toNat, max acc.2 k)) (0,0))
def goodPerm (p : List Nat) :=
  p.length == 17 && p.eraseDups.length == 17 && p.all (· < 17)
def handoff := [(14,16),(7,7),(2,7),(5,10)]
def targets := [13,15,9,1]

/-- For each allowed pair of switches, every old hit persists, both single
   switches lose their own former singleton, the paired moves replace
   both witnesses, and installing the new points first never exceeds 10. -/
def batchOK (mask i : Nat) : Bool :=
  let next := mask ||| (3 <<< i)
  let legal := (List.range 307).all fun line =>
    let before := incidence mask line
    let after := incidence next line
    (before.isEmpty || !after.isEmpty) &&
      (before ++ after).eraseDups.length ≤ 10
  let forced := [i,i+1].all fun j =>
    let (m,b) := handoff.get! j
    let line := 17*m+b
    let before := incidence mask line
    let after := incidence next line
    before.length == 1 && after.length == 1 && before != after &&
      (incidence (mask ||| (1 <<< j)) line).isEmpty &&
      (incidence mask (17*8+targets.get! j)).isEmpty &&
      !(incidence next (17*8+targets.get! j)).isEmpty
  let removed := (residues.map fun x =>
    ((row mask x).filter fun y => !(row next x).contains y).length).foldl (· + ·) 0
  let added := (residues.map fun x =>
    ((row next x).filter fun y => !(row mask x).contains y).length).foldl (· + ·) 0
  legal && forced && removed == 4 && added == 4

theorem genuine_permutations : guard.all goodPerm = true ∧
    (List.range 16).all (fun mask => goodPerm (residues.map (value mask))) = true := by decide

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem empty_lines_and_sizes :
    [0,3,12,15].map counts = [(64,7,10),(64,3,8),(64,5,9),(64,1,9)] := by decide

theorem both_schedules_protect_old_lines :
    [(0,0),(0,2),(3,2),(12,0)].all (fun p => batchOK p.1 p.2) = true ∧
    residues.all (fun b => !(incidence 15 (8*17+b)).isEmpty) = true := by decide

#print axioms genuine_permutations
#print axioms empty_lines_and_sizes
#print axioms both_schedules_protect_old_lines
end PairedRectangles17
