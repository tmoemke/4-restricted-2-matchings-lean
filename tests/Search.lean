-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Search
meta import FourRestricted.Search
public import FourRestricted.Examples
meta import FourRestricted.Examples

@[expose] public section

open FourRestricted TriangleFree

def line : Graph 4 3 where
  edge e := match e.val with
    | 0 => (0, 1)
    | 1 => (1, 2)
    | _ => (2, 3)
  ordered := by decide
  simple := by unfold Function.Injective; decide

def central : Word 3 := fun e => decide (e = 1)

/-- The first success needs a neutral move. In the last two examples
only the rim restriction changes, with the chord still available. -/
def main : IO Unit := do
  unless Search.run line ∅ (fun _ => 1) central do
    throw (IO.userError "missed a path augmentation")
  if Search.run line ∅ (fun i => if i = 3 then 0 else if i = 0 then 2 else 1) central then
    throw (IO.userError "accepted an impossible demand on a leaf")
  IO.println "Passed both path cases."
  unless Search.run Examples.chorded ∅ (fun _ => 2) Examples.path do
    throw (IO.userError "missed an unrestricted factor")
  if Search.run Examples.chorded {Examples.rim} (fun _ => 2) Examples.path then
    throw (IO.userError "accepted a forbidden rim")
  IO.println "Passed both chorded-square cases."
