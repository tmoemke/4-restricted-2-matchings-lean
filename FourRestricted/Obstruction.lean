-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Problem

@[expose] public section

/-! Minimal families obstructing a factor of the prescribed degrees. -/

namespace FourRestricted
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {𝒞 ℱ : Cycles m} {b : Fin n → ℕ}
  {M : Word m} {C : Finset (Fin m)} {i j : Fin m} {u v w : Fin n}

/-- In the absence of an ordinary factor the minimal family is empty. -/
structure MinimalObstruction (G : Graph n m) (ℱ : Cycles m) (b : Fin n → ℕ) : Prop where
  noFactor : ¬ ∃ M, Factor G ℱ b M
  minimal : ∀ ℛ ⊂ ℱ, ∃ M, Factor G ℛ b M

theorem exists_minimal_obstruction (h : ¬ ∃ M, Factor G 𝒞 b M) :
    ∃ ℱ ⊆ 𝒞, MinimalObstruction G ℱ b := by
  induction 𝒞 using Finset.strongInductionOn with
  | _ 𝒞 ih =>
    by_cases hmin : ∀ ℛ ⊂ 𝒞, ∃ M, Factor G ℛ b M
    · exact ⟨𝒞, Subset.rfl, h, hmin⟩
    obtain ⟨ℛ, hr⟩ := not_forall.mp hmin
    obtain ⟨sub, bad⟩ := not_imp.mp hr
    obtain ⟨ℱ, hsub, hℱ⟩ := ih ℛ sub bad
    exact ⟨ℱ, hsub.trans sub.1, hℱ⟩

/-- Every remaining prohibition is essential. The witness for C contains C
and avoids every other cycle of the minimal family. -/
theorem MinimalObstruction.witness (h : MinimalObstruction G ℱ b) (hC : C ∈ ℱ) :
    ∃ M, Factor G (ℱ.erase C) b M ∧ Contains M C := by
  obtain ⟨M, hf⟩ := h.minimal _ (erase_ssubset hC)
  refine ⟨M, hf, ?_⟩
  by_contra habs
  refine h.noFactor ⟨M, ?_, hf.2⟩
  intro D hD
  by_cases eq : D = C
  · exact eq.symm ▸ habs
  exact hf.1 D (mem_erase.mpr ⟨eq, hD⟩)

/-- The selected edges incident with a given vertex. -/
def selectedStar (G : Graph n m) (M : Word m) (u : Fin n) : Finset (Fin m) :=
  univ.filter fun i => M i = true ∧ ((G.edge i).1 = u ∨ (G.edge i).2 = u)

@[simp] theorem mem_selectedStar :
    i ∈ selectedStar G M u ↔ M i = true ∧ ((G.edge i).1 = u ∨ (G.edge i).2 = u) := by
  simp [selectedStar]

theorem card_selectedStar (G : Graph n m) (M : Word m) (u : Fin n) :
    (selectedStar G M u).card = degree G M u := by
  unfold selectedStar degree
  rw [card_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : (G.edge e).1 = u
  · have ne : (G.edge e).2 ≠ u := fun h => (G.ordered e).ne (he.trans h.symm)
    simp [he, ne]
  · cases M e <;> simp [he]

theorem Joins.symm (h : Joins G i u v) : Joins G i v u := Or.symm h

theorem Joins.ne_of_ne (hi : Joins G i u v) (hj : Joins G j u w) (hne : v ≠ w) :
    i ≠ j := by
  rintro rfl
  rcases hi with h | h <;> rcases hj with g | g <;> rw [h] at g <;>
    simp only [Prod.mk.injEq] at g <;> exact hne (by grind)

private theorem Joins.star_mem (h : Joins G i u v) (hi : M i = true) :
    i ∈ selectedStar G M u := by
  refine mem_selectedStar.mpr ⟨hi, ?_⟩
  rcases h with h | h <;> simp [h]

private theorem closed_at (hc : Contains M C) (hdeg : degree G M = b) (hb : ∀ a, b a ≤ 2)
    (hi : Joins G i u v) (hj : Joins G j u w) (hne : v ≠ w) (ci : i ∈ C) (cj : j ∈ C) :
    b u = 2 ∧ selectedStar G M u ⊆ C := by
  have pair : ({i, j} : Finset (Fin m)) ⊆ selectedStar G M u := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hi.star_mem (hc i ci), hj.star_mem (hc j cj)⟩
  have hcard : ({i, j} : Finset (Fin m)).card = 2 := by simp [hi.ne_of_ne hj hne]
  have heq : ({i, j} : Finset (Fin m)) = selectedStar G M u := by
    apply eq_of_subset_of_card_le pair
    rw [card_selectedStar, hdeg, hcard]
    exact hb u
  rw [heq, card_selectedStar, hdeg] at hcard
  rw [← heq]
  exact ⟨hcard, insert_subset ci (singleton_subset_iff.mpr cj)⟩

private theorem Joins.at_endpoints {P : Fin n → Prop}
    (h : Joins G i u v) (hu : P u) (hv : P v) :
    P (G.edge i).1 ∧ P (G.edge i).2 := by
  rcases h with h | h
  · rw [h]
    exact ⟨hu, hv⟩
  · rw [h]
    exact ⟨hv, hu⟩

/-- Every vertex of a selected short cycle has demand two, and no selected
edge can join that cycle to another component. -/
theorem Contains.saturated (hc : Contains M C) (hshort : IsTriangle G C ∨ IsSquare G C)
    (hdeg : degree G M = b) (hb : ∀ a, b a ≤ 2) (e : Fin m) (he : e ∈ C) :
    (b (G.edge e).1 = 2 ∧ selectedStar G M (G.edge e).1 ⊆ C) ∧
    (b (G.edge e).2 = 2 ∧ selectedStar G M (G.edge e).2 ⊆ C) := by
  let P := fun u => b u = 2 ∧ selectedStar G M u ⊆ C
  change P (G.edge e).1 ∧ P (G.edge e).2
  have close {i j : Fin m} {u v w : Fin n} (hi : Joins G i u v) (hj : Joins G j u w)
      (hne : v ≠ w) (ci : i ∈ C) (cj : j ∈ C) : P u := closed_at hc hdeg hb hi hj hne ci cj
  rcases hshort with ⟨i, j, k, ⟨h₁, h₂, h₃⟩, hC⟩ |
    ⟨a, a', c, d, i, j, k, l, _, ac, _, _, bd, _, hi, hj, hk, hl, hC⟩
  · have hi : Joins G i (G.edge i).1 (G.edge i).2 := .inl rfl
    have hj : Joins G j (G.edge i).1 (G.edge k).2 := .inl (by rw [h₁, ← h₃])
    have hk : Joins G k (G.edge i).2 (G.edge k).2 := .inl (by rw [h₂])
    have bc : (G.edge i).2 < (G.edge k).2 := h₂.symm ▸ G.ordered k
    have ha : P (G.edge i).1 := close hi hj bc.ne (by simp [hC]) (by simp [hC])
    have hb' : P (G.edge i).2 :=
      close hi.symm hk ((G.ordered i).trans bc).ne (by simp [hC]) (by simp [hC])
    have hd : P (G.edge k).2 :=
      close hj.symm hk.symm (G.ordered i).ne (by simp [hC]) (by simp [hC])
    simp only [hC, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hi.at_endpoints ha hb'
    · exact hj.at_endpoints ha hd
    · exact hk.at_endpoints hb' hd
  · have ha : P a := close hi hl.symm bd (by simp [hC]) (by simp [hC])
    have hb' : P a' := close hi.symm hj ac (by simp [hC]) (by simp [hC])
    have hc' : P c := close hj.symm hk bd (by simp [hC]) (by simp [hC])
    have hd : P d := close hl hk.symm ac (by simp [hC]) (by simp [hC])
    simp only [hC, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hi.at_endpoints ha hb'
    · exact hj.at_endpoints hb' hc'
    · exact hk.at_endpoints hc' hd
    · exact hl.at_endpoints hd ha

/-- Every edge of the minimal family joins two vertices of demand two. -/
theorem MinimalObstruction.demand (h : MinimalObstruction G ℱ b) (hs : Short G ℱ)
    (hb : ∀ a, b a ≤ 2) (hC : C ∈ ℱ) (hi : i ∈ C) :
    b (G.edge i).1 = 2 ∧ b (G.edge i).2 = 2 := by
  obtain ⟨M, hf, hc⟩ := h.witness hC
  have pair := hc.saturated (hs C hC) hf.2 hb i hi
  exact ⟨pair.1.1, pair.2.1⟩

end FourRestricted
