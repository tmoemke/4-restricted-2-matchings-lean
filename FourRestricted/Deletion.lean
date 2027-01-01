-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Problem

@[expose] public section

/-!
The deletion phase of factor recovery. A mask records which edges remain
available. We keep all edges of the incumbent M, so the decision routine
only needs to be correct for masks containing M. A factor using only
available edges automatically avoids every cycle with a deleted edge.
-/
namespace FourRestricted.Deletion
open TriangleFree

variable {n m : ℕ}

abbrev Mask (m : ℕ) := Finset (Fin m)

def Allowed (D : Mask m) (N : Word m) : Prop :=
  ∀ e, N e = true → e ∈ D

def HasFactor (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (D : Mask m) : Prop :=
  ∃ N, Factor G 𝒞 b N ∧ Allowed D N

def Correct (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (M : Word m) (query : Mask m → Bool) : Prop :=
  ∀ D, Allowed D M → (query D = true ↔ HasFactor G 𝒞 b D)

/-- Attempt one deletion and record the number of decision calls. -/
def step (M : Word m) (query : Mask m → Bool) (D : Mask m) (e : Fin m) : Mask m × ℕ :=
  if M e then (D, 0) else
    let D' := D.erase e
    (if query D' then D' else D, 1)

/-- The order may be arbitrary. The proof also permits repeated edges. -/
def prune (M : Word m) (query : Mask m → Bool) (D : Mask m) :
    List (Fin m) → Mask m × ℕ
  | [] => (D, 0)
  | e :: es =>
    let trial := step M query D e
    let result := prune M query trial.1 es
    (result.1, trial.2 + result.2)

/-- Start with the entire graph and process each edge once. -/
def run (M : Word m) (query : Mask m → Bool) : Mask m × ℕ :=
  prune M query Finset.univ (List.finRange m)

variable {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {M N : Word m} {query : Mask m → Bool} {D E : Mask m}

theorem Allowed.mono (h : Allowed D N) (sub : D ⊆ E) : Allowed E N :=
  fun e he => sub (h e he)

theorem Allowed.erase (h : Allowed D N) {e : Fin m} (he : N e ≠ true) :
    Allowed (D.erase e) N := by
  intro f hf
  exact Finset.mem_erase.mpr ⟨fun eq => he (eq ▸ hf), h f hf⟩

theorem prune_count (M : Word m) (query : Mask m → Bool) (D : Mask m) (es : List (Fin m)) :
    (prune M query D es).2 = (es.filter fun e => !M e).length := by
  induction es generalizing D with
  | nil => rfl
  | cons e es ih =>
    rw [prune]
    dsimp only
    rw [ih]
    cases he : M e <;> simp [step, he, Nat.add_comm]

theorem run_bound (M : Word m) (query : Mask m → Bool) : (run M query).2 ≤ m := by
  rw [run, prune_count]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

private theorem step_spec (hq : Correct G 𝒞 b M query) (keep : Allowed D M)
    (existsD : HasFactor G 𝒞 b D) (e : Fin m) :
    let E := (step M query D e).1
    E ⊆ D ∧ Allowed E M ∧ HasFactor G 𝒞 b E ∧
      (M e = false → e ∈ E → ∀ N, Factor G 𝒞 b N → Allowed E N → N e = true) := by
  dsimp only [step]
  split
  next he =>
    exact ⟨Finset.Subset.rfl, keep, existsD, by simp [he]⟩
  next he =>
    have safe := keep.erase he
    have answer := hq (D.erase e) safe
    split
    next yes =>
      exact ⟨Finset.erase_subset _ _, safe, answer.mp yes,
        fun _ mem => False.elim (Finset.notMem_erase e D mem)⟩
    next no =>
      refine ⟨Finset.Subset.rfl, keep, existsD, ?_⟩
      intro _ _ N factor allowed
      by_contra absent
      exact no (answer.mpr ⟨N, factor, allowed.erase absent⟩)

/-- An edge that survived its test is forced in every remaining factor.
Later deletions can only shrink the set of available edges. -/
theorem prune_spec (hq : Correct G 𝒞 b M query) (keep : Allowed D M)
    (existsD : HasFactor G 𝒞 b D) (es : List (Fin m)) :
    let E := (prune M query D es).1
    E ⊆ D ∧ Allowed E M ∧ HasFactor G 𝒞 b E ∧
      ∀ e ∈ es, M e = false → e ∈ E → ∀ N, Factor G 𝒞 b N → Allowed E N → N e = true := by
  induction es generalizing D with
  | nil => exact ⟨Finset.Subset.rfl, keep, existsD, by simp⟩
  | cons e es ih =>
    obtain ⟨sub, safe, feas, forced⟩ := step_spec hq keep existsD e
    obtain ⟨sub', safe', feas', forced'⟩ := ih safe feas
    rw [prune]
    refine ⟨sub'.trans sub, safe', feas', ?_⟩
    intro f hf outside mem N factor allowed
    rcases List.mem_cons.mp hf with rfl | tail
    · exact forced outside (sub' mem) N factor (allowed.mono sub')
    · exact forced' f tail outside mem N factor allowed

/-- The mask still contains M and supports a factor. Outside M, every
remaining factor selects exactly the surviving edges. -/
theorem run_spec (hq : Correct G 𝒞 b M query) (initial : ∃ N, Factor G 𝒞 b N) :
    let E := (run M query).1
    Allowed E M ∧ HasFactor G 𝒞 b E ∧
      ∀ N, Factor G 𝒞 b N → Allowed E N → ∀ e, M e = false → (N e = true ↔ e ∈ E) := by
  obtain ⟨N, factor⟩ := initial
  have full (X : Word m) : Allowed Finset.univ X := fun e _ => Finset.mem_univ e
  obtain ⟨_, keep, feas, forced⟩ :=
    prune_spec hq (full M) ⟨N, factor, full N⟩ (List.finRange m)
  exact ⟨keep, feas, fun X hx allowed e he =>
    ⟨allowed e, fun mem => forced e (List.mem_finRange e) he mem X hx allowed⟩⟩

end FourRestricted.Deletion
