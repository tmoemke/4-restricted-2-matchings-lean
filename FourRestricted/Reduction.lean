-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Elimination

@[expose] public section

/-!
The optimization and factor reductions take a decision routine for
instances obtained by deleting edges outside the incumbent. They do
not require a search oracle. The decision routine is a parameter.
-/
namespace FourRestricted
open TriangleFree

variable {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {test : Recovery.Decision n m}

def residualSolver (G : Graph n m) (𝒞 : Cycles m) : Recovery.Residual n m :=
  TwoSAT.finish G 𝒞 TwoSAT.solve

theorem residualSolver_correct (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2) :
    Recovery.CorrectResidual G 𝒞 b (residualSolver G 𝒞) :=
  TwoSAT.finish_correct hs hb TwoSAT.solve_correct

def optimize (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (test : Recovery.Decision n m) : Word m × ℕ :=
  solve G b (Recovery.oracle test (residualSolver G 𝒞))

/-- The second output counts recovery calls. Each recovery call uses at
most m+1 decision calls, as proved by Recovery.recover_bound. -/
theorem optimize_correct (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hex : DegreeExchange G 𝒞 b) (ht : Recovery.CorrectDecision G 𝒞 b test) :
    Maximum G 𝒞 b (optimize G 𝒞 b test).1 ∧ (optimize G 𝒞 b test).2 ≤ n ^ 3 :=
  Recovery.solve_spec hs hb hex ht (residualSolver_correct hs hb)

def findFactor (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (test : Recovery.Decision n m) : Option (Word m) :=
  Recovery.findFactor G b test (residualSolver G 𝒞)

theorem findFactor_correct (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hex : DegreeExchange G 𝒞 b) (ht : Recovery.CorrectDecision G 𝒞 b test) :
    (∀ N, findFactor G 𝒞 b test = some N → Factor G 𝒞 b N) ∧
    (findFactor G 𝒞 b test = none ↔ ¬ ∃ N, Factor G 𝒞 b N) :=
  Recovery.findFactor_spec hs hb hex ht (residualSolver_correct hs hb)

theorem four_restricted_optimum
    (hex : DegreeExchange G (allShort G) (fun _ => 2))
    (ht : Recovery.CorrectDecision G (allShort G) (fun _ => 2) test) :
    let M := (optimize G (allShort G) (fun _ => 2) test).1
    FourRestrictedMatching G M ∧ ∀ N, FourRestrictedMatching G N → size N ≤ size M :=
  (optimize_correct (short_allShort G) (fun _ => le_rfl) hex ht).1

end FourRestricted
