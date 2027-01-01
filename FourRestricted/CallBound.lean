-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Recovery
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
Count the initial and deletion tests performed by the optimization loop.
The first projection retains both the original result and its recovery
count. The second projection accumulates the decision count returned by
each invocation of recovery. No correctness assumptions on the two
routines are needed for these bounds.
-/
namespace FourRestricted.CallBound
open TriangleFree Recovery

variable {n m : ℕ} (G : Graph n m) (b : Fin n → ℕ)
    (test : Decision n m) (finish : Residual n m)

def scan (M : Word m) :
    List (Fin n × Fin n) → (Option (Word m) × ℕ) × ℕ
  | [] => ((none, 0), 0)
  | (s, t) :: rest =>
    let a := augment (degree G M) s t
    if ∀ i, a i ≤ b i then
      let result := recover test finish M a
      match result.1 with
      | some U => ((some U, 1), result.2)
      | none =>
        let ans := scan M rest
        ((ans.1.1, ans.1.2 + 1), ans.2 + result.2)
    else scan M rest

theorem scan_erase (M : Word m) (l : List (Fin n × Fin n)) :
    (scan G b test finish M l).1 = FourRestricted.scan G b (oracle test finish) M l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨s,t⟩ := p
    rw [scan, FourRestricted.scan]
    dsimp only [oracle]
    split
    · cases (recover test finish M (augment (degree G M) s t)).1 <;> simp only [ih]
    · exact ih

/-- Only the first successful pair can start a deletion pass. -/
def extra (M : Word m) : Option (Word m) → ℕ
  | none => 0
  | some _ => ((List.finRange m).filter fun e => !M e).length

private theorem recover_calls (M : Word m) (a : Fin n → ℕ) :
    (recover test finish M a).2 = 1 + extra M (recover test finish M a).1 := by
  unfold recover
  split
  · simp only [extra, Deletion.run, Deletion.prune_count, Nat.add_comm]
  · rfl

theorem scan_calls (M : Word m) (l : List (Fin n × Fin n)) :
    (scan G b test finish M l).2 =
      (scan G b test finish M l).1.2 + extra M (scan G b test finish M l).1.1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨s,t⟩ := p
    rw [scan]
    dsimp only
    split
    · have h := recover_calls test finish M (augment (degree G M) s t)
      split
      next U eq =>
        rw [eq] at h
        exact h
      next eq =>
        rw [eq, extra] at h
        dsimp only
        omega
    · exact ih

theorem scan_bound (M : Word m) (l : List (Fin n × Fin n)) :
    (scan G b test finish M l).2 ≤ l.length + m := by
  rw [scan_calls, scan_erase]
  apply Nat.add_le_add (FourRestricted.scan_bound _ _ _ _ _)
  cases (FourRestricted.scan G b (oracle test finish) M l).1 with
  | none => exact Nat.zero_le _
  | some U => exact (List.length_filter_le _ _).trans_eq List.length_finRange

def run : ℕ → Word m → (Word m × ℕ) × ℕ
  | 0, M => ((M, 0), 0)
  | k + 1, M =>
    let step := scan G b test finish M (pairs n)
    match step.1.1 with
    | none => ((M, step.1.2), step.2)
    | some U =>
      let ans := run k U
      ((ans.1.1, step.1.2 + ans.1.2), step.2 + ans.2)

theorem run_erase (k : ℕ) (M : Word m) :
    (run G b test finish k M).1 = FourRestricted.run G b (oracle test finish) k M := by
  induction k generalizing M with
  | zero => rfl
  | succ k ih =>
    rw [run, FourRestricted.run]
    dsimp only
    rw [scan_erase]
    cases (FourRestricted.scan G b (oracle test finish) M (pairs n)).1 <;> simp only [ih]

theorem run_bound (k : ℕ) (M : Word m) :
    (run G b test finish k M).2 ≤ k * (n * n + m) := by
  induction k generalizing M with
  | zero => simp [run]
  | succ k ih =>
    have h := scan_bound G b test finish M (pairs n)
    rw [length_pairs] at h
    rw [run, Nat.succ_mul, Nat.add_comm (k * _)]
    dsimp only
    split
    · exact h.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add h (ih _)

def solve : (Word m × ℕ) × ℕ :=
  run G b test finish n Graph.emptyWord

theorem solve_erase :
    (solve G b test finish).1 = FourRestricted.solve G b (oracle test finish) :=
  run_erase G b test finish n Graph.emptyWord

theorem solve_bound : (solve G b test finish).2 ≤ n ^ 3 + n * m :=
  (run_bound G b test finish n Graph.emptyWord).trans_eq (by ring)

theorem cubic (G : Graph n m) : n ^ 3 + n * m ≤ 2 * n ^ 3 := by
  have edges : m ≤ n * n := by simpa using Fintype.card_le_of_injective G.edge G.simple
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left n edges) (n ^ 3)).trans_eq (by ring)

theorem decision_calls : (solve G b test finish).2 ≤ 2 * n ^ 3 :=
  (solve_bound G b test finish).trans (cubic G)

end FourRestricted.CallBound
