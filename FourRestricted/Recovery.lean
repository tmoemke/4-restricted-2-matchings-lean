-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Augment
public import FourRestricted.Deletion

@[expose] public section

/-! Factor recovery from a decision test and a solver for the residual
problem in which the choice of edges outside the incumbent is fixed. -/

namespace FourRestricted.Recovery
open TriangleFree Deletion
variable {n m : ℕ}

abbrev Decision (n m : ℕ) := Word m → (Fin n → ℕ) → Mask m → Bool
abbrev Residual (n m : ℕ) := Word m → (Fin n → ℕ) → Mask m → Vector Bool m

/-- Store a computed matching before the outer loop reads its bits.
This prevents a new recovery computation for each degree query. -/
def asWord (v : Vector Bool m) : Word m := fun i => v[i.val]

@[simp] theorem asWord_ofFn (X : Word m) : asWord (Vector.ofFn X) = X := by
  funext i
  simp [asWord]

def CorrectDecision (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (test : Decision n m) : Prop :=
  ∀ M a, a ≤ b → Matching G 𝒞 a M → (∑ i, a i) = 2 * size M + 2 →
    Deletion.Correct G 𝒞 a M (test M a)

/-- Every remaining factor agrees on all edges outside M. -/
def Pruned (G : Graph n m) (𝒞 : Cycles m) (a : Fin n → ℕ) (M : Word m) (D : Mask m) : Prop :=
  Allowed D M ∧ HasFactor G 𝒞 a D ∧
    ∀ N, Factor G 𝒞 a N → Allowed D N → ∀ e, M e = false → (N e = true ↔ e ∈ D)

/-- The residual solver has no obligations on infeasible inputs. -/
def CorrectResidual (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (finish : Residual n m) : Prop :=
  ∀ M a, a ≤ b → Matching G 𝒞 a M → (∑ i, a i) = 2 * size M + 2 →
    ∀ D, Pruned G 𝒞 a M D →
      Factor G 𝒞 a (asWord (finish M a D)) ∧ Allowed D (asWord (finish M a D))

/-- The second component counts the initial test and all deletion tests. -/
def recover (test : Decision n m) (finish : Residual n m) (M : Word m) (a : Fin n → ℕ) :
    Option (Word m) × ℕ :=
  if test M a Finset.univ then
    let result := Deletion.run M (test M a)
    let bits := finish M a result.1
    (some (asWord bits), result.2 + 1)
  else (none, 1)

def oracle (test : Decision n m) (finish : Residual n m) : Oracle n m :=
  fun M a => (recover test finish M a).1

theorem recover_bound (test : Decision n m) (finish : Residual n m)
    (M : Word m) (a : Fin n → ℕ) : (recover test finish M a).2 ≤ m + 1 := by
  unfold recover
  split
  · exact Nat.succ_le_succ (Deletion.run_bound M (test M a))
  · exact Nat.le_add_left _ _

variable {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ}
  {test : Decision n m} {finish : Residual n m}

theorem oracle_correct (ht : CorrectDecision G 𝒞 b test) (hr : CorrectResidual G 𝒞 b finish) :
    CorrectOracle G 𝒞 b (oracle test finish) := by
  intro M a ha hm hsum
  have correct := ht M a ha hm hsum
  have full (N : Word m) : Allowed Finset.univ N := fun e _ => Finset.mem_univ e
  have answer := correct _ (full M)
  unfold oracle recover
  split
  next yes =>
    obtain ⟨N, hf, _⟩ := answer.mp yes
    have pruned := Deletion.run_spec correct ⟨N, hf⟩
    have valid := (hr M a ha hm hsum _ pruned).1
    refine ⟨?_, by simp⟩
    intro U eq
    exact Option.some.inj eq ▸ valid
  next no =>
    refine ⟨by simp, ?_⟩
    rintro _ ⟨N, hf⟩
    exact no (answer.mpr ⟨N, hf, full N⟩)

/-- The optimization loop makes at most n³ recovery calls. Each applies
the decision routine at most m + 1 times and the residual solver at most once. -/
theorem solve_spec (hc : Short G 𝒞) (hb : ∀ i, b i ≤ 2) (hex : DegreeExchange G 𝒞 b)
    (ht : CorrectDecision G 𝒞 b test) (hr : CorrectResidual G 𝒞 b finish) :
    Maximum G 𝒞 b (solve G b (oracle test finish)).1 ∧
      (solve G b (oracle test finish)).2 ≤ n ^ 3 :=
  FourRestricted.solve_spec hc hb hex (oracle_correct ht hr)

def findFactor (G : Graph n m) (b : Fin n → ℕ) (test : Decision n m)
    (finish : Residual n m) : Option (Word m) :=
  let M := (solve G b (oracle test finish)).1
  if 2 * size M = ∑ i, b i then some M else none

theorem findFactor_spec (hc : Short G 𝒞) (hb : ∀ i, b i ≤ 2) (hex : DegreeExchange G 𝒞 b)
    (ht : CorrectDecision G 𝒞 b test) (hr : CorrectResidual G 𝒞 b finish) :
    (∀ N, findFactor G b test finish = some N → Factor G 𝒞 b N) ∧
    (findFactor G b test finish = none ↔ ¬ ∃ N, Factor G 𝒞 b N) := by
  have h := (solve_spec hc hb hex ht hr).1
  rw [h.factor_iff, h.1.factor_iff]
  unfold findFactor
  dsimp only
  split
  next eq =>
    refine ⟨?_, by simp [eq]⟩
    intro N found
    exact Option.some.inj found ▸ h.1.factor_iff.mpr eq
  next ne => simp [ne]

end FourRestricted.Recovery
