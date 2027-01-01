-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Obstruction

@[expose] public section

/-! A matching uses at most two edges of a forbidden short cycle. -/

namespace FourRestricted
open TriangleFree Finset

private theorem Joins.touches_left {n m : ℕ} {G : Graph n m} {i : Fin m} {a b : Fin n}
    (h : Joins G i a b) : (G.edge i).1 = a ∨ (G.edge i).2 = a := by
  rcases h with h | h <;> simp [h]

/-- Two vertices cover a triangle or a square. In a square choose opposite vertices. -/
theorem short_cover {n m : ℕ} {G : Graph n m} {C : Finset (Fin m)}
    (hs : IsTriangle G C ∨ IsSquare G C) :
    ∃ a c : Fin n, ∀ e ∈ C,
      ((G.edge e).1 = a ∨ (G.edge e).2 = a) ∨ ((G.edge e).1 = c ∨ (G.edge e).2 = c) := by
  rcases hs with ⟨i, j, k, ⟨h, _, _⟩, rfl⟩ |
    ⟨a, b, c, d, i, j, k, l, _, _, _, _, _, _, hi, hj, hk, hl, rfl⟩
  · refine ⟨(G.edge i).1, (G.edge k).1, ?_⟩
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact .inl (.inl rfl)
    · exact .inl (.inl h.symm)
    · exact .inr (.inl rfl)
  · refine ⟨a, c, ?_⟩
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact .inl hi.touches_left
    · exact .inr hj.symm.touches_left
    · exact .inr hk.touches_left
    · exact .inl hl.symm.touches_left

theorem short_packing {n m : ℕ} {G : Graph n m} {C S : Finset (Fin m)}
    (hs : IsTriangle G C ∨ IsSquare G C) (sub : S ⊆ C)
    (disj : ∀ i ∈ S, ∀ j ∈ S, ∀ v, ((G.edge i).1 = v ∨ (G.edge i).2 = v) →
      ((G.edge j).1 = v ∨ (G.edge j).2 = v) → i = j) : S.card ≤ 2 := by
  let star := fun v : Fin n => S.filter fun e => (G.edge e).1 = v ∨ (G.edge e).2 = v
  have one (v : Fin n) : (star v).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨mi, ti⟩ := mem_filter.mp hi
    obtain ⟨mj, tj⟩ := mem_filter.mp hj
    exact disj i mi j mj v ti tj
  obtain ⟨a, c, cover⟩ := short_cover hs
  have incl : S ⊆ star a ∪ star c := by
    intro e he
    apply mem_union.mpr
    rcases cover e (sub he) with h | h
    · exact .inl (mem_filter.mpr ⟨he, h⟩)
    · exact .inr (mem_filter.mpr ⟨he, h⟩)
  exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add (one a) (one c)))

end FourRestricted
