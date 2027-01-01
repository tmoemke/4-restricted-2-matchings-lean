-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Machine
meta import FourRestricted.Machine
public import FourRestricted.Examples
meta import FourRestricted.Examples

@[expose] public section

open FourRestricted FourRestricted.Raw FourRestricted.Examples TriangleFree

def emptyGraph : Graph 0 0 where
  edge := Fin.elim0
  ordered i := Fin.elim0 i
  simple := fun i => Fin.elim0 i

def single : Graph 2 1 where
  edge _ := (0,1)
  ordered _ := by decide
  simple _ _ _ := Subsingleton.elim _ _

def main : IO Unit := do
  unless machine (generatedInput emptyGraph true (fun _ => 2)) == [true] do
    throw (IO.userError "the empty graph has an empty factor")
  for i in [:3] do
    for j in [:3] do
      let b := fun k : Fin 2 => if k = 0 then i else j
      let expected := [i == j && i ≤ 1, i > 0 && j > 0]
      for s in [explicitInput single [] b, generatedInput single true b,
          generatedInput single false b] do
        unless machine s == expected do
          throw (IO.userError s!"Wrong answer for capacities {i}, {j}")
  unless (generate false (edges chorded) 4).dedup.length == 1 &&
      (generate true (edges chorded) 4).dedup.length == 3 do
    throw (IO.userError "Wrong cycle family on the chorded square")
  IO.println "Passed all 28 encoded inputs and both cycle generator checks."
