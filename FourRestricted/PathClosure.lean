-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.PathBasic

@[expose] public section

namespace FourRestricted.Path
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M O : Word m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {u v w a : Fin n} {e f g i j : Fin m}

variable {C : Finset (Fin m)}

/-- Start at a deficient vertex u and follow two selected edges i,j
through a to w. There is only one possible such prefix. -/
structure Stem (G : Graph n m) (M : Word m) (u a w : Fin n) (i j : Fin m) : Prop where
  first : Joins G i u a
  second : Joins G j a w
  ne : u ≠ w
  inFirst : M i = true
  inSecond : M j = true

theorem Stem.distEdges (s : Stem G M u a w i j) : i ≠ j :=
  s.first.symm.ne_of_ne s.second s.ne

theorem Stem.unique {a' w' : Fin n} {i' j' : Fin m}
    (s : Stem G M u a w i j) (t : Stem G M u a' w' i' j')
    (low : degree G M u ≤ 1) (bound : ∀ x, degree G M x ≤ 2) :
    a = a' ∧ w = w' ∧ i = i' ∧ j = j' := by
  rw [← card_selectedStar] at low
  obtain rfl : i = i' := card_le_one.mp low i (star s.first s.inFirst) i'
    (star t.first t.inFirst)
  obtain rfl := target s.first t.first
  obtain rfl : j = j' := other_eq (star s.first.symm s.inFirst) (star s.second s.inSecond)
    (star t.second t.inSecond) s.distEdges t.distEdges (bound a)
  exact ⟨rfl, target s.second t.second, rfl, rfl⟩

/-- Adding e = uv may close the prefix immediately or after one more
selected edge. The index g denotes the last old edge of this cycle. -/
inductive Tail (G : Graph n m) (M : Word m) (e : Fin m)
    (v a w : Fin n) (i j : Fin m) : Fin m → Finset (Fin m) → Prop
  | triangle (eq : v = w) : Tail G M e v a w i j j {e, i, j}
  | square {g : Fin m} (ne : v ≠ a) (last : Joins G g w v) (sel : M g = true) :
      Tail G M e v a w i j g {e, i, j, g}

def Closed (G : Graph n m) (M : Word m) (e : Fin m)
    (u v : Fin n) (C : Finset (Fin m)) : Prop :=
  ∃ (a w : Fin n) (i j g : Fin m), Stem G M u a w i j ∧ Tail G M e v a w i j g C

private theorem close_tri {x y z : Fin n}
    (hx : Joins G e x y) (hi : Joins G i x z) (hj : Joins G j z y)
    (he : Joins G e u v) (hc : Contains (add M e) {e, i, j}) :
    Closed G M e u v {e, i, j} := by
  have mI := hc i (by simp)
  have mJ := hc j (by simp)
  rw [add_of_ne (hi.ne_of_ne hx (distinct hj))] at mI
  rw [add_of_ne (hj.symm.ne_of_ne hx.symm (distinct hi).symm)] at mJ
  rcases ends he hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨z, v, i, j, j, ⟨hi, hj, distinct he, mI, mJ⟩, .triangle rfl⟩
  · refine ⟨z, v, j, i, i, ⟨hj.symm, hi.symm, distinct he, mJ, mI⟩, ?_⟩
    rw [show ({e, i, j} : Finset (Fin m)) = {e, j, i} by ext; simp; tauto]
    exact .triangle rfl

private theorem close_sq {x y z d : Fin n}
    (hx : Joins G e x y) (hi : Joins G i x z) (hj : Joins G j z d) (hg : Joins G g d y)
    (xd : x ≠ d) (yz : y ≠ z)
    (he : Joins G e u v) (hc : Contains (add M e) {e, i, j, g}) :
    Closed G M e u v {e, i, j, g} := by
  have ne : j ≠ e := by
    rintro rfl
    rcases ends hj hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact (distinct hi) h.symm
    · exact yz h.symm
  have mI := hc i (by simp)
  have mJ := hc j (by simp)
  have mG := hc g (by simp)
  rw [add_of_ne (hi.ne_of_ne hx yz.symm)] at mI
  rw [add_of_ne ne] at mJ
  rw [add_of_ne (hg.symm.ne_of_ne hx.symm xd.symm)] at mG
  rcases ends he hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨z, d, i, j, g, ⟨hi, hj, xd, mI, mJ⟩, .square yz hg mG⟩
  · refine ⟨d, z, g, j, i, ⟨hg.symm, hj.symm, yz, mG, mJ⟩, ?_⟩
    rw [show ({e, i, j, g} : Finset (Fin m)) = {e, g, j, i} by ext; simp; tauto]
    exact .square xd hi.symm mI

theorem closed_of_contains (hs : IsTriangle G C ∨ IsSquare G C) (he : Joins G e u v)
    (mem : e ∈ C) (hc : Contains (add M e) C) : Closed G M e u v C := by
  rcases hs with ⟨i, j, k, ⟨h₁, h₂, h₃⟩, rfl⟩ |
    ⟨x, y, z, d, i, j, k, l, _, xz, _, _, yd, _, hi, hj, hk, hl, rfl⟩
  · have hi : Joins G i (G.edge i).1 (G.edge i).2 := .inl rfl
    have hj : Joins G j (G.edge i).1 (G.edge k).2 := .inl (by rw [h₁, ← h₃])
    have hk : Joins G k (G.edge i).2 (G.edge k).2 := .inl (by rw [h₂])
    simp only [mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact close_tri hi hj hk.symm he hc
    · rw [show ({i, e, k} : Finset (Fin m)) = {e, i, k} by ext; simp; tauto] at hc ⊢
      exact close_tri hj hi hk he hc
    · rw [show ({i, j, e} : Finset (Fin m)) = {e, i, j} by ext; simp; tauto] at hc ⊢
      exact close_tri hk hi.symm hj he hc
  · simp only [mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact close_sq hi.symm hj hk hl yd xz he hc
    · rw [show ({i, e, k, l} : Finset (Fin m)) = {e, k, l, i} by ext; simp; tauto] at hc ⊢
      exact close_sq hj.symm hk hl hi xz.symm yd he hc
    · rw [show ({i, j, e, l} : Finset (Fin m)) = {e, l, i, j} by ext; simp; tauto] at hc ⊢
      exact close_sq hk.symm hl hi hj yd.symm xz.symm he hc
    · rw [show ({i, j, k, e} : Finset (Fin m)) = {e, i, j, k} by ext; simp; tauto] at hc ⊢
      exact close_sq hl.symm hi hj hk xz yd.symm he hc

end FourRestricted.Path
