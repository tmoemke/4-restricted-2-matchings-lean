-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Raw
public import BitMatch.ScreenRange
meta import BitMatch.ScreenTime

@[expose] public section

namespace FourRestricted.Raw
open BitMatch.Scan

namespace BitCycles

/-- The order on endpoints is immaterial for a square. -/
def side (p : (ℕ × ℕ) × ℕ × ℕ) : Bool :=
  decide (p.1 = p.2) || decide (p.1 = (p.2.2, p.2.1))

theorem side_time : Timed side := by unfold side; sc_time

def adjacent (p : Edges × ℕ × ℕ) : Bool :=
  p.1.any fun e => side (e, p.2)

theorem adjacent_time : Timed adjacent := by unfold adjacent; sc_time side_time

def checkTri (p : Edges × ℕ × ℕ × ℕ) : Bool :=
  decide ((p.2.1, p.2.2.1) ∈ p.1) && decide ((p.2.1, p.2.2.2) ∈ p.1) &&
    decide ((p.2.2.1, p.2.2.2) ∈ p.1)

theorem checkTri_time : Timed checkTri := by unfold checkTri; sc_time

def triWord (p : Edges × ℕ × ℕ × ℕ) : List Bool :=
  p.1.map fun e => decide (e = (p.2.1, p.2.2.1)) || decide (e = (p.2.1, p.2.2.2)) ||
    decide (e = (p.2.2.1, p.2.2.2))

theorem triWord_time : Timed triWord := by unfold triWord; sc_time

def checkQuad (p : Edges × ℕ × ℕ × ℕ × ℕ) : Bool :=
  !(decide (p.2.1 = p.2.2.1)) && !(decide (p.2.1 = p.2.2.2.1)) &&
  !(decide (p.2.1 = p.2.2.2.2)) && !(decide (p.2.2.1 = p.2.2.2.1)) &&
  !(decide (p.2.2.1 = p.2.2.2.2)) && !(decide (p.2.2.2.1 = p.2.2.2.2)) &&
  adjacent (p.1, p.2.1, p.2.2.1) && adjacent (p.1, p.2.2.1, p.2.2.2.1) &&
  adjacent (p.1, p.2.2.2.1, p.2.2.2.2) && adjacent (p.1, p.2.2.2.2, p.2.1)

theorem checkQuad_time : Timed checkQuad := by unfold checkQuad; sc_time adjacent_time

def quadWord (p : Edges × ℕ × ℕ × ℕ × ℕ) : List Bool :=
  p.1.map fun e =>
    side (e, p.2.1, p.2.2.1) || side (e, p.2.2.1, p.2.2.2.1) ||
    side (e, p.2.2.2.1, p.2.2.2.2) || side (e, p.2.2.2.2, p.2.1)

theorem quadWord_time : Timed quadWord := by unfold quadWord; sc_time side_time

def triangles (p : Edges × ℕ) : Family :=
  (List.range p.2).flatMap fun a => (List.range p.2).flatMap fun b =>
    ((List.range p.2).filter fun c => checkTri (p.1, a, b, c)).map fun c =>
      triWord (p.1, a, b, c)

theorem triangles_time : Timed triangles := by
  unfold triangles
  sc_time checkTri_time triWord_time

def squares (p : Edges × ℕ) : Family :=
  (List.range p.2).flatMap fun a => (List.range p.2).flatMap fun b =>
    (List.range p.2).flatMap fun c =>
      ((List.range p.2).filter fun d => checkQuad (p.1, a, b, c, d)).map fun d =>
        quadWord (p.1, a, b, c, d)

theorem squares_time : Timed squares := by
  unfold squares
  sc_time checkQuad_time quadWord_time

end BitCycles

/-- Generate all square words and, optionally, all triangle words.
Rotations and reversals of a square may repeat a word. -/
def generate (includeTriangles : Bool) (edges : Edges) (n : ℕ) : Family :=
  if includeTriangles then BitCycles.triangles (edges, n) ++ BitCycles.squares (edges, n)
  else BitCycles.squares (edges, n)

theorem generate_time (includeTriangles : Bool) :
    Timed (fun p : Edges × ℕ => generate includeTriangles p.1 p.2) := by
  cases includeTriangles
  · exact BitCycles.squares_time
  · exact appendL BitCycles.triangles_time BitCycles.squares_time

end FourRestricted.Raw
