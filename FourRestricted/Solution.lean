-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Decision
public import FourRestricted.Reduction

@[expose] public section

/-! Executable optimization and factor construction. The only hypotheses
are the input conditions on the family and on the capacities. -/
namespace FourRestricted
open TriangleFree

variable {n m : ℕ}

def maximumMatching (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) : Word m :=
  (optimize G 𝒞 b (decideMasked G 𝒞)).1

def factor (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) : Option (Word m) :=
  findFactor G 𝒞 b (decideMasked G 𝒞)

variable {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ}

theorem maximumMatching_correct (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2) :
    Maximum G 𝒞 b (maximumMatching G 𝒞 b) :=
  (optimize_correct hs hb (degree_exchange hs hb) (decideMasked_correct hs hb)).1

theorem factor_correct (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2) :
    (∀ N, factor G 𝒞 b = some N → Factor G 𝒞 b N) ∧
    (factor G 𝒞 b = none ↔ ¬ ∃ N, Factor G 𝒞 b N) :=
  findFactor_correct hs hb (degree_exchange hs hb) (decideMasked_correct hs hb)

theorem four_restricted (G : Graph n m) :
    let M := maximumMatching G (allShort G) (fun _ => 2)
    FourRestrictedMatching G M ∧ (∀ N, FourRestrictedMatching G N → size N ≤ size M) ∧
      (size M = n ↔ ∃ N, Factor G (allShort G) (fun _ => 2) N) := by
  have h := maximumMatching_correct (short_allShort G) (fun _ => le_rfl)
  refine ⟨h.1, h.2, ?_⟩
  rw [h.factor_iff]
  rw [h.1.factor_iff]
  simp
  omega

end FourRestricted
