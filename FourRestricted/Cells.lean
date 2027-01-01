-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Blocks
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
Partition the edge set by its blocks. We index the cells by all edge numbers.
Only the least edge number of each block carries a nonempty cell. This leaves
all other indices available as gates with zero degree everywhere.
-/
namespace FourRestricted
open TriangleFree Finset

variable {n m : ℕ}

private theorem reverse_block {𝒞 : Cycles m} {e f : Fin m}
    (h : SameBlock 𝒞 e f) : SameBlock 𝒞 f e := by
  let : Std.Symm (CoCyclic 𝒞) :=
    ⟨fun _ _ ⟨C, hC, x, y⟩ => ⟨C, hC, y, x⟩⟩
  exact Std.Symm.symm e f h

open Classical
noncomputable def blockMembers (𝒞 : Cycles m) (e : Fin m) :=
  univ.filter (fun f => SameBlock 𝒞 f e)

theorem block_nonempty (𝒞 : Cycles m) (e : Fin m) : (blockMembers 𝒞 e).Nonempty :=
  ⟨e, mem_filter.mpr ⟨mem_univ _, .refl⟩⟩

noncomputable def label (𝒞 : Cycles m) (e : Fin m) : Fin m :=
  (blockMembers 𝒞 e).min' (block_nonempty 𝒞 e)

noncomputable def cell (𝒞 : Cycles m) (e : Fin m) : Finset (Fin m) :=
  univ.filter fun f => label 𝒞 f = e

noncomputable def pick (𝒞 : Cycles m) (e : Fin m) (M : Word m) : Word m :=
  fun f => if label 𝒞 f = e then M f else false

variable {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ} {e f : Fin m}
  {C : Finset (Fin m)} {M : Word m}

theorem label_sameBlock (𝒞 : Cycles m) (f : Fin m) : SameBlock 𝒞 (label 𝒞 f) f :=
  (mem_filter.mp (min'_mem _ (block_nonempty 𝒞 f))).2

private theorem label_le (h : SameBlock 𝒞 e f) : label 𝒞 f ≤ label 𝒞 e :=
  min'_le (blockMembers 𝒞 f) (label 𝒞 e) (mem_filter.mpr ⟨mem_univ _, (label_sameBlock 𝒞 e).trans h⟩)

theorem label_eq (h : SameBlock 𝒞 e f) : label 𝒞 e = label 𝒞 f :=
  le_antisymm (label_le (reverse_block h)) (label_le h)

@[simp] theorem mem_cell : f ∈ cell 𝒞 e ↔ label 𝒞 f = e := by
  simp [cell]

theorem cell_sameBlock (h : f ∈ cell 𝒞 e) : SameBlock 𝒞 e f :=
  mem_cell.mp h ▸ label_sameBlock 𝒞 f

theorem cycle_subset_cell (hc : C ∈ 𝒞) (he : e ∈ C) : C ⊆ cell 𝒞 (label 𝒞 e) := by
  intro f hf
  exact mem_cell.mpr (label_eq (.single ⟨C, hc, hf, he⟩))

theorem BlockCover.cell_cover (hc : BlockCover G 𝒞) (e : Fin m) :
    ∃ U : Finset (Fin n), U.card ≤ 3 ∧
      ∀ f ∈ cell 𝒞 e, (G.edge f).1 ∈ U ∨ (G.edge f).2 ∈ U := by
  obtain ⟨U, hU, h⟩ := hc e
  exact ⟨U, hU, fun f hf => h f (cell_sameBlock hf)⟩

theorem pick_apply (𝒞 : Cycles m) (e : Fin m) (M : Word m) (f : Fin m) :
    pick 𝒞 e M f = if label 𝒞 f = e then M f else false := rfl

@[simp] theorem pick_eq_true : pick 𝒞 e M f = true ↔ label 𝒞 f = e ∧ M f = true := by
  simp [pick]

theorem pick_allowed (𝒞 : Cycles m) (e : Fin m) (M : Word m) :
    Deletion.Allowed (cell 𝒞 e) (pick 𝒞 e M) :=
  fun _ h => mem_cell.mpr (pick_eq_true.mp h).1

theorem Avoids.pick (hm : Avoids 𝒞 M) (e : Fin m) : Avoids 𝒞 (pick 𝒞 e M) :=
  fun C hc h => hm C hc (fun f hf => (pick_eq_true.mp (h f hf)).2)

theorem degree_pick_sum (G : Graph n m) (𝒞 : Cycles m) (M : Word m) (v : Fin n) :
    degree G M v = ∑ e, degree G (pick 𝒞 e M) v := by
  unfold degree
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_eq_single (label 𝒞 f)]
  · simp [pick]
  · intro e _ he
    simp [pick, Ne.symm he]
  · simp

theorem degree_pick_le (G : Graph n m) (𝒞 : Cycles m) (e : Fin m) (M : Word m) :
    degree G (pick 𝒞 e M) ≤ degree G M := by
  intro v
  rw [degree_pick_sum G 𝒞 M v]
  exact single_le_sum (f := fun a => degree G (pick 𝒞 a M) v)
    (fun _ _ => Nat.zero_le _) (mem_univ e)

theorem Matching.pick (hm : Matching G 𝒞 b M) (e : Fin m) : Matching G 𝒞 b (pick 𝒞 e M) :=
  ⟨hm.1.pick e, (degree_pick_le G 𝒞 e M).trans hm.2⟩

/-- Assemble the cell realizations. A prohibited cycle, if fully selected,
would already have been selected by its single cell. -/
theorem assemble (hs : Short G 𝒞) (words : Fin m → Word m)
    (ha : ∀ e, Deletion.Allowed (cell 𝒞 e) (words e)) (ho : ∀ e, Avoids 𝒞 (words e)) :
    ∃ M, Avoids 𝒞 M ∧ ∀ e, pick 𝒞 e M = words e := by
  let M := fun f => words (label 𝒞 f) f
  have heq (e : Fin m) : pick 𝒞 e M = words e := by
    funext f
    by_cases h : label 𝒞 f = e
    · simp [pick, M, h]
    · have hno : words e f ≠ true := fun he => h (mem_cell.mp (ha e f he))
      simp [pick, h, Bool.eq_false_of_not_eq_true hno]
  refine ⟨M, ?_, heq⟩
  intro C hc h
  have hne : C.Nonempty := by
    rcases hs C hc with ⟨i, j, k, _, rfl⟩ |
      ⟨_, _, _, _, i, j, k, l, _, _, _, _, _, _, _, _, _, _, rfl⟩
    · exact ⟨i, by simp⟩
    · exact ⟨i, by simp⟩
  obtain ⟨e, he⟩ := hne
  apply ho (label 𝒞 e) C hc
  rw [← heq]
  intro f hf
  exact pick_eq_true.mpr ⟨mem_cell.mp (cycle_subset_cell hc he hf), h f hf⟩

end FourRestricted
