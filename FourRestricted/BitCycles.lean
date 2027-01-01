-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitCyclesScan
public import FourRestricted.Enumerate

@[expose] public section

namespace FourRestricted.Raw
open TriangleFree Finset Enumeration

variable {n m : ℕ} {G : Graph n m} {a b c d : Fin n} {w : List Bool}

namespace BitCycles

private theorem eq_pair {p : Fin n × Fin n} :
    (p.1.val, p.2.val) = (a.val, b.val) ↔ p = (a, b) := by
  rw [Prod.mk.injEq, ← Fin.ext_iff, ← Fin.ext_iff]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => Prod.ext_iff.mp h⟩

private theorem in_edges : (a.val, b.val) ∈ edges G ↔ ∃ i, G.edge i = (a, b) := by
  simp only [edges, List.mem_ofFn, eq_pair]

private theorem side_iff {e : Fin m} :
    side (((G.edge e).1.val, (G.edge e).2.val), a.val, b.val) = true ↔ Joins G e a b := by
  simp only [side, Bool.or_eq_true, decide_eq_true_eq, eq_pair, Joins]

private theorem adjacent_iff :
    adjacent (edges G, a.val, b.val) = true ↔ ∃ e, Joins G e a b := by
  simp only [adjacent, List.any_eq_true, edges, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, side_iff.mp h⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, ⟨i, rfl⟩, side_iff.mpr hi⟩

private theorem checkTri_iff :
    checkTri (edges G, a.val, b.val, c.val) = true ↔ Tri G a b c := by
  simp only [checkTri, Bool.and_eq_true, decide_eq_true_eq, in_edges, and_assoc, Tri]

private theorem checkQuad_iff :
    checkQuad (edges G, a.val, b.val, c.val, d.val) = true ↔ Quad G a b c d := by
  simp only [checkQuad, Bool.and_eq_true, BitMatch.Scan.no_test, decide_eq_true_eq,
    ← Fin.ext_iff, adjacent_iff, and_assoc, Quad, ne_eq]

private theorem triWord_eq :
    triWord (edges G, a.val, b.val, c.val) = bits (tri G a b c) := by
  rw [triWord, edges, List.map_ofFn, bits]
  apply congrArg List.ofFn
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq, eq_pair, or_assoc,
    tri, mem_filter, mem_univ, true_and]

private theorem quadWord_eq :
    quadWord (edges G, a.val, b.val, c.val, d.val) = bits (quad G a b c d) := by
  rw [quadWord, edges, List.map_ofFn, bits]
  apply congrArg List.ofFn
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq, side_iff, or_assoc, mem_quad]

private theorem ex_range {p : ℕ → Prop} :
    (∃ i ∈ List.range n, p i) ↔ ∃ i : Fin n, p i.val := by
  simp only [List.mem_range, Fin.exists_iff, exists_prop]

theorem triangles_iff :
    w ∈ triangles (edges G, n) ↔ ∃ C, IsTriangle G C ∧ w = bits C := by
  simp only [triangles, List.mem_flatMap, List.mem_map, List.mem_filter, and_assoc, ex_range,
    checkTri_iff, triWord_eq]
  constructor
  · rintro ⟨a, b, c, h, rfl⟩
    exact ⟨_, triangle_iff.mpr ⟨a, b, c, h, rfl⟩, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨a, b, c, h, rfl⟩ := triangle_iff.mp hC
    exact ⟨a, b, c, h, rfl⟩

theorem squares_iff :
    w ∈ squares (edges G, n) ↔ ∃ C, IsSquare G C ∧ w = bits C := by
  simp only [squares, List.mem_flatMap, List.mem_map, List.mem_filter, and_assoc, ex_range,
    checkQuad_iff, quadWord_eq]
  constructor
  · rintro ⟨a, b, c, d, h, rfl⟩
    exact ⟨_, square_iff.mpr ⟨a, b, c, d, h, rfl⟩, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨a, b, c, d, h, rfl⟩ := square_iff.mp hC
    exact ⟨a, b, c, d, h, rfl⟩

end BitCycles

theorem mem_generate (includeTriangles : Bool) :
    w ∈ generate includeTriangles (edges G) n ↔
      ∃ C ∈ enumerate G includeTriangles, w = bits C := by
  cases includeTriangles
  · simpa only [generate, Bool.false_eq_true, ↓reduceIte, enumerate_false, mem_allSquares]
      using (BitCycles.squares_iff (G := G) (w := w))
  simp only [generate, ↓reduceIte, List.mem_append, BitCycles.triangles_iff,
    BitCycles.squares_iff, mem_enumerate, true_and, or_and_right, exists_or]

theorem generate_correct (G : Graph n m) (includeTriangles : Bool) :
    Represents (enumerate G includeTriangles) (generate includeTriangles (edges G) n) :=
  ⟨fun _ h => (mem_generate _).mp h, fun C hC => (mem_generate _).mpr ⟨C, hC, rfl⟩⟩

end FourRestricted.Raw
