-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted
meta import FourRestricted

@[expose] public section

/-!
Run the actual optimization and recovery code on the chorded square.
Only this test substitutes exhaustive search for the decision routine.
The independent reference optimum is computed over the 32 possible words.
-/
open FourRestricted FourRestricted.Examples TriangleFree

def words : List (Word 5) :=
  (List.range 32).map fun i e => i.testBit e.val

def family (i : ℕ) : Cycles 5 :=
  let c : Fin 3 → Finset (Fin 5) := fun j =>
    if j = 0 then rim else if j = 1 then {0, 1, 4} else {2, 3, 4}
  (Finset.univ.filter fun j => i.testBit j.val).image c

def caps (i : ℕ) (v : Fin 4) := i / 3 ^ v.val % 3

def avoids (C : Cycles 5) (X : Word 5) : Bool :=
  decide (∀ c ∈ C, ¬ ∀ e ∈ c, X e = true)

/-- Independent counts in the edge order 01, 12, 23, 03, 02. -/
def counts (X : Word 5) : List ℕ :=
  let b := fun i => (X i).toNat
  [b 0 + b 3 + b 4, b 0 + b 1, b 1 + b 2 + b 4, b 2 + b 3]

def lookupTable (C : Cycles 5) : List (Word 5 × List ℕ) :=
  (words.filter (avoids C)).map fun X => (X, counts X)

def decision (table : List (Word 5 × List ℕ)) : Recovery.Decision 4 5 :=
  fun _ a D =>
    let target := [a 0, a 1, a 2, a 3]
    table.any fun (X, deg) => deg == target && decide (∀ e, X e = true → e ∈ D)

def checkInstance (C : Cycles 5) (table : List (Word 5 × List ℕ)) (a : Fin 4 → ℕ) : Bool :=
  let test := decision table
  let result := optimize chorded C a test
  let fits := fun (d : List ℕ) => (d.zip [a 0, a 1, a 2, a 3]).all fun (x, y) => x ≤ y
  let best := table.foldl (fun k t => if fits t.2 then max k (t.2.sum / 2) else k) 0
  let factorOK := match FourRestricted.findFactor chorded C a test with
    | none => !(test Graph.emptyWord a Finset.univ)
    | some X => avoids C X && (counts X == [a 0, a 1, a 2, a 3])
  avoids C result.1 && fits (counts result.1) && (size result.1 == best) &&
    (result.2 ≤ 4 ^ 3) && factorOK

def edge : Graph 2 1 where
  edge _ := (0, 1)
  ordered _ := by decide
  simple _ _ _ := Subsingleton.elim _ _

/-- All capacities on a single edge, with the full table procedure. -/
def testEdge : IO Unit := do
  for i in [:3] do
    for j in [:3] do
      let b := fun k : Fin 2 => if k = 0 then i else j
      let best := maximumMatching edge ∅ b
      let f := FourRestricted.factor edge ∅ b
      unless (size best == min 1 (min i j)) &&
          (f.isSome == (i == j && i ≤ 1)) do
        throw (IO.userError s!"Failed on the edge with capacities {i}, {j}")
  IO.println "Passed all 9 single-edge instances using the complete table solver."

def main : IO Unit := do
  testEdge
  for i in [:8] do
    let table := lookupTable (family i)
    for j in [:81] do
      unless checkInstance (family i) table (caps j) do
        throw (IO.userError s!"Failed on family {i}, capacity code {j}")
    IO.println s!"Passed all 81 capacity vectors for cycle family {i}."
  IO.println "Passed all 648 combinations of forbidden cycles and capacities on the chorded square."
