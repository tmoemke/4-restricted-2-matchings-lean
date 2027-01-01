-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.CyclePacking
public import FourRestricted.ResidualDegrees

@[expose] public section

/-!
A short cycle gives at most one binary clause after deletion.
At a vertex whose remaining degree equals its demand, every incident
edge is compulsory. If two incumbent edges meet elsewhere, no degree
completion can select both. Thus we can work directly with edge bits.
-/
namespace FourRestricted
open TriangleFree Finset
variable {n m : ℕ} {G : Graph n m} {M X : Word m} {a : Fin n → ℕ}
  {D C : Finset (Fin m)} {v : Fin n}

def freePart (G : Graph n m) (M : Word m) (a : Fin n → ℕ)
    (D C : Finset (Fin m)) : Finset (Fin m) :=
  C.filter fun e => M e = true ∧
    degree G (maskWord D) (G.edge e).1 ≠ a (G.edge e).1 ∧
    degree G (maskWord D) (G.edge e).2 ≠ a (G.edge e).2

private theorem star_sub (h : Deletion.Allowed D X) (G : Graph n m) (v : Fin n) :
    selectedStar G X v ⊆ selectedStar G (maskWord D) v := by
  intro e he
  obtain ⟨sel, inc⟩ := mem_selectedStar.mp he
  exact mem_selectedStar.mpr ⟨decide_eq_true (h e sel), inc⟩

private theorem saturated_star (h : Deletion.Allowed D X) (deg : degree G X = a)
    (sat : degree G (maskWord D) v = a v) :
    selectedStar G X v = selectedStar G (maskWord D) v := by
  apply eq_of_subset_of_card_le (star_sub h G v)
  rw [card_selectedStar, card_selectedStar, deg, sat]

/-- Every cycle edge omitted by the clause is already forced. -/
theorem contains_free_iff (keep : Deletion.Allowed D M) (h : Frozen M D X)
    (deg : degree G X = a) (sub : C ⊆ D) :
    Contains X (freePart G M a D C) ↔ Contains X C := by
  refine ⟨?_, fun hc e he => hc e (mem_filter.mp he).1⟩
  intro hf e he
  have force (v : Fin n) (inc : (G.edge e).1 = v ∨ (G.edge e).2 = v)
      (sat : degree G (maskWord D) v = a v) : X e = true := by
    have mem : e ∈ selectedStar G (maskWord D) v :=
      mem_selectedStar.mpr ⟨decide_eq_true (sub he), inc⟩
    rw [← saturated_star (h.allowed keep) deg sat] at mem
    exact (mem_selectedStar.mp mem).1
  cases hm : M e with
  | false => exact (h e hm).mpr (sub he)
  | true =>
    by_cases h₁ : degree G (maskWord D) (G.edge e).1 = a (G.edge e).1
    · exact force _ (.inl rfl) h₁
    by_cases h₂ : degree G (maskWord D) (G.edge e).2 = a (G.edge e).2
    · exact force _ (.inr rfl) h₂
    exact hf e (mem_filter.mpr ⟨he, hm, h₁, h₂⟩)

/-- If two distinct incumbent edges at v are selected then all available
edges there have been selected, because the other edges are frozen. -/
private theorem full_of_pair (keep : Deletion.Allowed D M) (h : Frozen M D X)
    (small : degree G M v ≤ 2) {i j : Fin m} (ne : i ≠ j)
    (hi : i ∈ selectedStar G M v) (hj : j ∈ selectedStar G M v)
    (xi : X i = true) (xj : X j = true) :
    degree G (maskWord D) v = degree G X v := by
  have eq : ({i, j} : Finset (Fin m)) = selectedStar G M v := by
    refine eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj)) ?_
    simpa [card_selectedStar, ne] using small
  rw [← card_selectedStar, ← card_selectedStar]
  symm
  apply congrArg Finset.card
  apply Subset.antisymm (star_sub (h.allowed keep) G v)
  intro e he
  obtain ⟨sel, inc⟩ := mem_selectedStar.mp he
  refine mem_selectedStar.mpr ⟨?_, inc⟩
  cases hm : M e with
  | false => exact (h e hm).mpr (of_decide_eq_true sel)
  | true =>
    have mem : e ∈ selectedStar G M v := mem_selectedStar.mpr ⟨hm, inc⟩
    rw [← eq, mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl <;> assumption

theorem freePart_small_of_contains (hs : IsTriangle G C ∨ IsSquare G C)
    (keep : Deletion.Allowed D M) (small : ∀ v, degree G M v ≤ 2)
    (h : Frozen M D X) (deg : degree G X = a) (hc : Contains X C) :
    (freePart G M a D C).card ≤ 2 := by
  apply short_packing hs (filter_subset _ _)
  intro i hi j hj v iv jv
  obtain ⟨ci, mi, l, r⟩ := mem_filter.mp hi
  obtain ⟨cj, mj, _⟩ := mem_filter.mp hj
  by_contra ne
  have eq := full_of_pair keep h (small v) ne (mem_selectedStar.mpr ⟨mi, iv⟩)
    (mem_selectedStar.mpr ⟨mj, jv⟩) (hc i ci) (hc j cj)
  rw [deg] at eq
  rcases iv with e | e
  · exact l (e.symm ▸ eq)
  · exact r (e.symm ▸ eq)

end FourRestricted
