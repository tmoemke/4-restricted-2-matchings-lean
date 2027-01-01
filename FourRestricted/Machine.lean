-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Length
public import FourRestricted.BitSearchTime

@[expose] public section

/-! The complete deterministic machine. Its only input is a bit string.
The graph-only form supplies no list of cycles. The first output bit
reports factor feasibility and all remaining bits describe the solution. -/
namespace FourRestricted
open TriangleFree Raw

def machine : List Bool → List Bool := program decideNear

theorem machine_correct : Specification machine := program_spec decide_correct

theorem machine_time : RationalLP.TidyPolyTime machine := program_time decide_time

variable {n m : ℕ}

theorem prescribed (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2) :
    CorrectOutput G 𝒞 b (machine (explicitInput G (familyList 𝒞) b)) :=
  machine_correct.1 G 𝒞 _ b (familyList_rep 𝒞) hs hb

theorem four_restricted_machine (G : Graph n m) :
    CorrectOutput G (allShort G) (fun _ => 2)
      (machine (generatedInput G true (fun _ => 2))) := by
  simpa only [enumerate_true] using machine_correct.2 G true (fun _ => 2) (fun _ => le_rfl)

theorem square_free_machine (G : Graph n m) :
    CorrectOutput G (allSquares G) (fun _ => 2)
      (machine (generatedInput G false (fun _ => 2))) :=
  machine_correct.2 G false _ (fun _ => le_rfl)

/-- Common resource bounds for raw bits and every representation satisfying
the graph-size length estimate, independently of the order of the cycles. -/
theorem machine_bounds :
    ∃ (k C D : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
      (∀ s : List Bool, tm.ComputesTidilyInTimeAndSpace s (machine s)
        (C * (s.length + 1)^D) (C * (s.length + 1)^D)) ∧
      (∀ (s : List Bool) (v : ℕ), s.length + 1 ≤ 48 * (v + 1)^5 →
        tm.ComputesTidilyInTimeAndSpace s (machine s)
          (C * (v + 1)^D) (C * (v + 1)^D)) := by
  obtain ⟨c,d,k,Q,hQ,tm,h⟩ := machine_time
  have bound (s : List Bool) (v : ℕ) (hs : s.length + 1 ≤ 48 * (v + 1)^5) :
      tm.ComputesTidilyInTimeAndSpace s (machine s)
        (c * 48^d * (v + 1)^(5*d)) (c * 48^d * (v + 1)^(5*d)) := by
    have le : c * (s.length+1)^d ≤ c * 48^d * (v + 1)^(5*d) := by
      rw [pow_mul, mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    exact (h s).mono le le
  refine ⟨k,c*48^d,5*d,Q,hQ,tm,?_,bound⟩
  intro s
  apply bound
  have le : s.length + 1 ≤ (s.length+1)^5 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos s.length) (show 1 ≤ 5 by decide)
  omega

/-- A single finite machine and common polynomial bounds on time and
work space. The first bound applies to every string, valid or otherwise.
The two graph bounds include construction of the requested cycle family
when it is not supplied. -/
theorem turing_machine :
    ∃ (k C D : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
      Specification machine ∧
      (∀ s : List Bool, tm.ComputesTidilyInTimeAndSpace s (machine s)
        (C * (s.length + 1)^D) (C * (s.length + 1)^D)) ∧
      (∀ {n m : ℕ} (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ),
        Short G 𝒞 → (∀ v, b v ≤ 2) →
        let s := explicitInput G (familyList 𝒞) b
        tm.ComputesTidilyInTimeAndSpace s (machine s)
          (C * (n + m + 1)^D) (C * (n + m + 1)^D)) ∧
      (∀ {n m : ℕ} (G : Graph n m) (inc : Bool) (b : Fin n → ℕ),
        (∀ v, b v ≤ 2) →
        let s := generatedInput G inc b
        tm.ComputesTidilyInTimeAndSpace s (machine s)
          (C * (n + m + 1)^D) (C * (n + m + 1)^D)) := by
  obtain ⟨k,C,D,Q,hQ,tm,raw,bound⟩ := machine_bounds
  refine ⟨k,C,D,Q,hQ,tm,machine_correct,raw,?_,?_⟩
  · intro n m G 𝒞 b hs hb
    exact bound _ _ (explicit_length hs hb)
  · intro n m G inc b hb
    exact bound _ _ (generated_length G inc hb)

end FourRestricted
