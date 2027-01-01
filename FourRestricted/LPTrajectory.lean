-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.LPMarginals
public import FourRestricted.Path

@[expose] public section

namespace FourRestricted.LP
open TriangleFree Finset

variable {n m ℓ t : ℕ} {G : Graph n m} {b : Fin n → ℕ} {𝒞 : Cycles m} {M : Word m}
    {U T : Finset (Fin n)}

/-- A run with a terminal state at time ℓ + 1 and a typed move at
every time through ℓ. Values beyond these times are ignored. -/
structure Trajectory (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m) (ℓ : ℕ) where
  x : ℕ → Record n m
  p : ∀ t, Proposal G (phase ℓ t)
  initial : x 0 = Record.start b G M
  step : ∀ t ≤ ℓ, Proposal.Step 𝒞 b (p t) univ (x t) (x (t + 1))
  legal : ∀ t, Record.Legal G 𝒞 b univ (x t)
  total : ∀ t, (∑ v, (x t).missing v) = if t ≤ ℓ then 2 else 0

theorem trajectory_of_run (run : Path.Run G 𝒞 b M ℓ) :
    Nonempty (Trajectory G 𝒞 b M ℓ) := by
  obtain ⟨x, start, neutral, last, y, final⟩ := run
  let z (t : ℕ) := if t ≤ ℓ then x t else y
  have moves : ∀ t, ∃ p : Proposal G (phase ℓ t),
      t ≤ ℓ → Proposal.Step 𝒞 b p univ (z t) (z (t + 1)) := by
    intro t
    by_cases h : t < ℓ
    · rw [phase, ite_eq_left h]
      obtain ⟨p, hp⟩ := neutral t h
      exact ⟨p, fun ht => by simpa [z, ht, Nat.succ_le_of_lt h] using hp⟩
    rw [phase, ite_eq_right h]
    refine ⟨last, fun ht => ?_⟩
    obtain rfl := le_antisymm ht (le_of_not_gt h)
    simpa [z] using final
  choose p hp using moves
  refine ⟨z, p, by simp [z, start], hp, ?_, ?_⟩
  · intro t
    by_cases ht : t ≤ ℓ
    · exact (hp t ht).before
    · simpa [z, ht] using final.after
  · intro t
    by_cases ht : t ≤ ℓ
    · rw [ite_eq_left ht]
      exact (hp t ht).two
    rw [ite_eq_right ht]
    simpa [z, ht, MoveKind.remaining] using final.total

namespace Trajectory

variable (r : Trajectory G 𝒞 b M ℓ) (hb : ∀ i, b i ≤ 2)

def value : (i : Name n) → Value m i
  | .star t v => selectedStar G (r.x t).bits v
  | .deficit t => (r.x t).missing
  | .move t => ((r.p t).add, (r.p t).drop)

theorem value_mem (hb : ∀ i, b i ≤ 2) (i : Name n) : r.value i ∈ domain G b ℓ i := by
  cases i with
  | star t v =>
    refine Search.mem_small.mpr ⟨?_, ?_⟩
    · intro e he
      have inc := (mem_selectedStar.mp he).2
      exact mem_filter.mpr ⟨mem_univ _, by simpa [Record.Visible] using inc⟩
    · rw [value, card_selectedStar]
      exact (Nat.le_add_right _ _).trans (((r.legal t).bound v).trans (hb v))
  | deficit t =>
    have sum := r.total t
    have le : (∑ v, (r.x t).missing v) ≤ 2 := by rw [sum]; split <;> omega
    change (r.x t).missing ∈ deficits b ℓ t
    exact mem_filter.mpr ⟨Search.mem_vectors.mpr le,
      fun v => (Nat.le_add_left _ _).trans ((r.legal t).bound v), sum⟩
  | move t =>
    have kind : ∀ {k} (p : Proposal G k), Search.Kind k p.add p.drop := by
      intro k p
      cases k <;> exact p.kind
    change ((r.p t).add, (r.p t).drop) ∈ Search.valid G (phase ℓ t)
    exact mem_filter.mpr ⟨mem_univ _, kind (r.p t), (r.p t).small⟩

def label (hb : ∀ i, b i ≤ 2) (I : Finset (Name n)) : Joint G b ℓ I :=
  fun i => ⟨r.value i.val, r.value_mem hb i.val⟩

theorem has {I : Finset (Name n)} {i : Name n} (hi : i ∈ I) :
    Has (r.label hb I) i (r.value i) := ⟨hi, rfl⟩

theorem reports {I : Finset (Name n)} (sub : frame t U ⊆ I) :
    Reports (r.label hb I) t U (Record.restrict G U (r.x t)) := by
  refine ⟨r.has hb (sub (mem_insert_self _ _)), fun v hv => ?_⟩
  rw [Record.restrict_star _ _ hv]
  exact r.has hb (sub (mem_insert_of_mem (mem_image_of_mem _ hv)))

theorem specifies {I : Finset (Name n)} (sub : pair t U ⊆ I) (ht : t ≤ ℓ) :
    Specifies (r.label hb I) t (r.p t) := by
  refine ⟨r.has hb (sub (mem_insert_self _ _)), ?_⟩
  rw [← (r.step t ht).fixed]
  exact r.has hb (sub (mem_insert_of_mem (mem_union_left _ (mem_insert_self _ _))))

end Trajectory

end FourRestricted.LP
