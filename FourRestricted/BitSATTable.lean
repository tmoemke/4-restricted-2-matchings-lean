-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSATGreedy

@[expose] public section

/-! Initial pair table. Each candidate pair is tested against unit,
degree and cycle constraints supported on those two edge positions.
The scans are total on arbitrary list inputs. -/
namespace FourRestricted.Raw
namespace BitSAT

def literals (m : ℕ) : List Lit :=
  (List.range m).flatMap fun i => [(i,false),(i,true)]

def entries (m : ℕ) : Table :=
  (literals m).flatMap fun x => (literals m).map fun y => (x,y)

def covered (z : Entry × ℕ) : Bool :=
  decide (z.2 = z.1.1.1) || decide (z.2 = z.1.2.1)

def selected (z : Entry × ℕ) : Bool :=
  (decide (z.2 = z.1.1.1) && z.1.1.2) || (decide (z.2 = z.1.2.1) && z.1.2.2)

def edgeList (t : Trial) : Edges := t.1.1.1

def demand (t : Trial) : List ℕ := t.1.1.2.2

def pool (t : Trial) : Family := t.1.1.2.1

def position (t : Trial) : List ℕ := List.range (edgeList t).length

def star (z : Trial × List Bool × ℕ × ℕ) : Bool :=
  z.2.1.getD z.2.2.1 false &&
    (decide (((edgeList z.1).getD z.2.2.1 (0,0)).1 = z.2.2.2) ||
      decide (((edgeList z.1).getD z.2.2.1 (0,0)).2 = z.2.2.2))

def available (z : Trial × ℕ) : ℕ :=
  ((position z.1).filter fun e => star (z.1,z.1.2,e,z.2)).length

def incumbent (z : Trial × ℕ × ℕ) : Bool :=
  star (z.1,z.1.1.2,z.2.1,z.2.2)

def scope (z : Trial × Entry × ℕ) : Bool :=
  (position z.1).all fun e => !(incumbent (z.1,e,z.2.2)) || covered (z.2.1,e)

def picked (z : Trial × Entry × ℕ) : ℕ :=
  ((position z.1).filter fun e => incumbent (z.1,e,z.2.2) && selected (z.2.1,e)).length

def fixed (z : Trial × ℕ) : ℕ :=
  ((position z.1).filter fun e =>
    star (z.1,z.1.2,e,z.2) && !(incumbent (z.1,e,z.2))).length

def degreeCheck (z : Trial × Entry × ℕ) : Bool :=
  !(scope z) || decide (picked z + fixed (z.1,z.2.2) = (demand z.1).getD z.2.2 0)

def unitCheck (z : Trial × Entry) : Bool :=
  z.1.1.2.getD z.2.1.1 false || decide (z.2.1.2 = z.1.2.getD z.2.1.1 false)

def tight (z : Trial × ℕ) : Bool :=
  decide (available z = (demand z.1).getD z.2 0)

def free (z : Trial × List Bool × ℕ) : Bool :=
  z.2.1.getD z.2.2 false && z.1.1.2.getD z.2.2 false &&
    !(tight (z.1,((edgeList z.1).getD z.2.2 (0,0)).1)) &&
    !(tight (z.1,((edgeList z.1).getD z.2.2 (0,0)).2))

def inMask (z : Trial × List Bool) : Bool :=
  (position z.1).all fun e => !(z.2.getD e false) || z.1.2.getD e false

def cycleCheck (z : Trial × Entry × List Bool) : Bool :=
  !(inMask (z.1,z.2.2)) ||
    !((position z.1).all fun e => !(free (z.1,z.2.2,e)) || selected (z.2.1,e))

def inspect (z : Trial × Entry) : Bool :=
  unitCheck z &&
    (List.range (demand z.1).length).all (fun v => degreeCheck (z.1,z.2,v)) &&
    (pool z.1).all (fun C => cycleCheck (z.1,z.2,C))

def initial (t : Trial) : Table := (entries (edgeList t).length).filter fun p => inspect (t,p)

end BitSAT

def finish (t : Trial) : List Bool :=
  BitSAT.solve (BitSAT.edgeList t).length (BitSAT.initial t)

end FourRestricted.Raw
