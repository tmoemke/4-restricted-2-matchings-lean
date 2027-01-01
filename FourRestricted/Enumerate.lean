-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.PathBasic

@[expose] public section

/-!
Enumerate by tuples of vertices. A chord is never one of the tested
sides of a square. The same predicates can be checked on the raw list
of endpoints by a constant number of scans per tuple.
-/
namespace FourRestricted
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {a b c d : Fin n} {C : Finset (Fin m)}

namespace Enumeration

def Tri (G : Graph n m) (a b c : Fin n) : Prop :=
  (∃ i, G.edge i = (a, b)) ∧ (∃ j, G.edge j = (a, c)) ∧ (∃ k, G.edge k = (b, c))

instance (G : Graph n m) (a b c : Fin n) : Decidable (Tri G a b c) := by
  unfold Tri
  infer_instance

def tri (G : Graph n m) (a b c : Fin n) : Finset (Fin m) :=
  univ.filter fun i => G.edge i = (a, b) ∨ G.edge i = (a, c) ∨ G.edge i = (b, c)

def Quad (G : Graph n m) (a b c d : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  (∃ i, Joins G i a b) ∧ (∃ j, Joins G j b c) ∧ (∃ k, Joins G k c d) ∧ (∃ l, Joins G l d a)

instance (G : Graph n m) (a b c d : Fin n) : Decidable (Quad G a b c d) := by
  unfold Quad Joins
  infer_instance

def quad (G : Graph n m) (a b c d : Fin n) : Finset (Fin m) := by
  let pred (i : Fin m) := Joins G i a b ∨ Joins G i b c ∨ Joins G i c d ∨ Joins G i d a
  letI : DecidablePred pred := by unfold pred Joins; infer_instance
  exact univ.filter pred

@[simp] theorem mem_quad {i : Fin m} :
    i ∈ quad G a b c d ↔ Joins G i a b ∨ Joins G i b c ∨ Joins G i c d ∨ Joins G i d a := by
  simp [quad]

private theorem tri_eq {i j k : Fin m} (hi : G.edge i = (a, b))
    (hj : G.edge j = (a, c)) (hk : G.edge k = (b, c)) : tri G a b c = {i, j, k} := by
  ext e
  simp only [tri, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  rw [← hi, ← hj, ← hk, G.simple.eq_iff, G.simple.eq_iff, G.simple.eq_iff]

private theorem quad_eq {i j k l : Fin m} (hi : Joins G i a b)
    (hj : Joins G j b c) (hk : Joins G k c d) (hl : Joins G l d a) :
    quad G a b c d = {i, j, k, l} := by
  ext e
  simp only [mem_quad, mem_insert, mem_singleton]
  constructor
  · exact Or.imp (fun h => Path.eq_edge h hi)
      (Or.imp (fun h => Path.eq_edge h hj)
        (Or.imp (fun h => Path.eq_edge h hk) (fun h => Path.eq_edge h hl)))
  · rintro (rfl | rfl | rfl | rfl) <;> tauto

theorem triangle_iff : IsTriangle G C ↔ ∃ a b c, Tri G a b c ∧ C = tri G a b c := by
  constructor
  · rintro ⟨i, j, k, ⟨h₁, h₂, h₃⟩, rfl⟩
    let a := (G.edge i).1
    let b := (G.edge i).2
    let c := (G.edge j).2
    have hi : G.edge i = (a, b) := rfl
    have hj : G.edge j = (a, c) := Prod.ext h₁.symm rfl
    have hk : G.edge k = (b, c) := Prod.ext h₂.symm h₃.symm
    exact ⟨a, b, c, ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩, (tri_eq hi hj hk).symm⟩
  · rintro ⟨a, b, c, ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩, rfl⟩
    exact ⟨i, j, k, by simp [Graph.Triangle, hi, hj, hk], tri_eq hi hj hk⟩

theorem square_iff : IsSquare G C ↔ ∃ a b c d, Quad G a b c d ∧ C = quad G a b c d := by
  constructor
  · rintro ⟨a, b, c, d, i, j, k, l, ab, ac, ad, bc, bd, cd, hi, hj, hk, hl, rfl⟩
    exact ⟨a, b, c, d, ⟨ab, ac, ad, bc, bd, cd, ⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩,
      (quad_eq hi hj hk hl).symm⟩
  · rintro ⟨a, b, c, d, ⟨ab, ac, ad, bc, bd, cd, ⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩, rfl⟩
    exact ⟨a, b, c, d, i, j, k, l, ab, ac, ad, bc, bd, cd, hi, hj, hk, hl, quad_eq hi hj hk hl⟩

end Enumeration

open Enumeration

def allTriangles (G : Graph n m) : Cycles m :=
  univ.biUnion fun a => univ.biUnion fun b =>
    (univ.filter (Tri G a b)).image (tri G a b)

def allSquares (G : Graph n m) : Cycles m :=
  univ.biUnion fun a => univ.biUnion fun b => univ.biUnion fun c =>
    (univ.filter (Quad G a b c)).image (quad G a b c)

def enumerate (G : Graph n m) (includeTriangles : Bool) : Cycles m :=
  if includeTriangles then allTriangles G ∪ allSquares G else allSquares G

@[simp] theorem mem_allTriangles : C ∈ allTriangles G ↔ IsTriangle G C := by
  simp [allTriangles, triangle_iff, eq_comm]

@[simp] theorem mem_allSquares : C ∈ allSquares G ↔ IsSquare G C := by
  simp [allSquares, square_iff, eq_comm]

@[simp] theorem mem_enumerate {includeTriangles : Bool} :
    C ∈ enumerate G includeTriangles ↔
      (includeTriangles = true ∧ IsTriangle G C) ∨ IsSquare G C := by
  cases includeTriangles <;> simp [enumerate]

@[simp] theorem enumerate_true (G : Graph n m) : enumerate G true = allShort G := by
  ext C
  simp

@[simp] theorem enumerate_false (G : Graph n m) : enumerate G false = allSquares G := rfl

theorem short_enumerate (G : Graph n m) (includeTriangles : Bool) :
    Short G (enumerate G includeTriangles) :=
  fun _ h => (mem_enumerate.mp h).imp And.right id

theorem short_allSquares (G : Graph n m) : Short G (allSquares G) :=
  short_enumerate G false

end FourRestricted
