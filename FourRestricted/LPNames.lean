-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.SearchStep
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace FourRestricted.LP
open TriangleFree Finset

variable {n m ℓ t : ℕ} {G : Graph n m} {b : Fin n → ℕ} {𝒞 : Cycles m} {M : Word m}
    {U T : Finset (Fin n)}

/-- A name is a finite-domain variable whose local joint distributions
will be the LP variables. Time is bounded by the set `names n ℓ`. -/
inductive Name (n : ℕ)
  | star (t : ℕ) (v : Fin n)
  | deficit (t : ℕ)
  | move (t : ℕ)
  deriving DecidableEq

def frame (t : ℕ) (U : Finset (Fin n)) : Finset (Name n) :=
  insert (.deficit t) (U.image (.star t))

def bridge (t : ℕ) (U : Finset (Fin n)) : Finset (Name n) :=
  insert (.move t) (insert (.deficit t) (frame (t + 1) U))

def pair (t : ℕ) (U : Finset (Fin n)) : Finset (Name n) :=
  insert (.move t) (frame t U ∪ frame (t + 1) U)

def names (n ℓ : ℕ) : Finset (Name n) :=
  ((range (ℓ + 2)).biUnion fun t => frame t univ) ∪ ((range (ℓ + 1)).image .move)

def phase (ℓ t : ℕ) : MoveKind := if t < ℓ then .neutral else .final

def Value (m : ℕ) : Name n → Type
  | .star _ _ => Finset (Fin m)
  | .deficit _ => Fin n → ℕ
  | .move _ => Fin m × Option (Fin m)

def deficits (b : Fin n → ℕ) (ℓ t : ℕ) : Finset (Fin n → ℕ) :=
  (Search.vectors n 2).filter fun (h : Fin n → ℕ) =>
      (∀ v, h v ≤ b v) ∧ (∑ v, h v) = if t ≤ ℓ then 2 else 0

def domain (G : Graph n m) (b : Fin n → ℕ) (ℓ : ℕ) : (i : Name n) → Finset (Value m i)
  | .star _ v => Search.small (Search.visibleEdges G {v}) 2
  | .deficit t => deficits b ℓ t
  | .move t => Search.valid G (phase ℓ t)

/-- Only these sets of names index marginal distributions. -/
abbrev Row (n ℓ : ℕ) := ↥(Search.small (names n ℓ) 33)

abbrev Joint (G : Graph n m) (b : Fin n → ℕ) (ℓ : ℕ) (I : Finset (Name n)) :=
  ∀ i : I, ↥(domain G b ℓ i.val)

theorem frame_mono (t : ℕ) (sub : T ⊆ U) : frame t T ⊆ frame t U :=
  insert_subset_insert _ (image_subset_image sub)

theorem frame_subset (U : Finset (Fin n)) (ht : t ≤ ℓ + 1) : frame t U ⊆ names n ℓ :=
  (frame_mono t (subset_univ U)).trans (fun _ hx =>
    mem_union_left _ (mem_biUnion.mpr ⟨t, mem_range.mpr (by omega), hx⟩))

@[simp] theorem move_mem : Name.move t ∈ names n ℓ ↔ t ≤ ℓ := by
  simp [names, frame, Nat.lt_succ_iff]

theorem frame_sub_bridge (t : ℕ) (U : Finset (Fin n)) : frame (t + 1) U ⊆ bridge t U :=
  (subset_insert _ _).trans (subset_insert _ _)

theorem bridge_sub_pair (t : ℕ) (sub : T ⊆ U) : bridge t T ⊆ pair t U := by
  apply insert_subset_insert
  exact insert_subset (mem_union_left _ (mem_insert_self _ _))
    ((frame_mono _ sub).trans subset_union_right)

theorem frame_sub_pair (t : ℕ) (sub : T ⊆ U) : frame t T ⊆ pair t U :=
  (frame_mono _ sub).trans (subset_union_left.trans (subset_insert _ _))

theorem pair_subset (U : Finset (Fin n)) (ht : t ≤ ℓ) : pair t U ⊆ names n ℓ :=
  insert_subset (move_mem.mpr ht)
    (union_subset (frame_subset U (by omega)) (frame_subset U (by omega)))

theorem card_frame (t : ℕ) (U : Finset (Fin n)) : (frame t U).card ≤ U.card + 1 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)

def emptyRow (n ℓ : ℕ) : Row n ℓ :=
  ⟨∅, Search.mem_small.mpr ⟨empty_subset _, by simp⟩⟩

def frameRow (ℓ t : ℕ) (U : Finset (Fin n)) (ht : t ≤ ℓ + 1) (hu : U.card ≤ 6) : Row n ℓ :=
  ⟨frame t U, Search.mem_small.mpr ⟨frame_subset U ht, (card_frame t U).trans (by omega)⟩⟩

def bridgeRow (ℓ t : ℕ) (U : Finset (Fin n)) (ht : t ≤ ℓ) (hu : U.card ≤ 6) : Row n ℓ :=
  ⟨bridge t U, Search.mem_small.mpr
    ⟨(bridge_sub_pair t Subset.rfl).trans (pair_subset U ht), by
      unfold bridge
      have := card_frame (t + 1) U
      exact (card_insert_le _ _).trans ((Nat.succ_le_succ (card_insert_le _ _)).trans (by omega))⟩⟩

def pairRow (ℓ t : ℕ) (U : Finset (Fin n)) (ht : t ≤ ℓ) (hu : U.card ≤ 15) : Row n ℓ :=
  ⟨pair t U, Search.mem_small.mpr ⟨pair_subset U ht, by
    unfold pair
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans ?_))
    have := card_frame t U
    have := card_frame (t + 1) U
    omega⟩⟩

end FourRestricted.LP
