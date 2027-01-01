-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Problem
public import FourRestricted.Exchange

@[expose] public section

/-!
Reduction from maximum cardinality to one-edge augmentation. The executable
outer loop counts calls to its factor oracle. The correctness theorem
requires a constructive answer only for target degrees with deficit two.
The finite set of degree vectors occurs solely in the specification.
-/
namespace FourRestricted
open TriangleFree
variable {n m : ℕ}

noncomputable def degreeSet (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) :
    Finset (Fin n → ℕ) := by
  classical
  exact (Finset.univ.filter (Matching G 𝒞 b)).image (degree G)

variable {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ} {M N : Word m}

theorem mem_degreeSet {x : Fin n → ℕ} :
    x ∈ degreeSet G 𝒞 b ↔ ∃ U, Matching G 𝒞 b U ∧ degree G U = x := by
  classical
  simp [degreeSet]

def DegreeExchange (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) : Prop :=
  JumpExchange (fun x => x ∈ degreeSet G 𝒞 b)

theorem improving_pair (hex : DegreeExchange G 𝒞 b)
    (hm : Matching G 𝒞 b M) (hn : Matching G 𝒞 b N) (hlt : size M < size N) :
    ∃ s t, augment (degree G M) s t ≤ b ∧
      ∃ U, Factor G 𝒞 (augment (degree G M) s t) U := by
  have lt : (∑ i, degree G M i) < ∑ i, degree G N i := by
    rw [handshaking, handshaking]
    omega
  obtain ⟨s, t, h⟩ := monotone_augmentation hex (mem_degreeSet.mpr ⟨M, hm, rfl⟩)
    (mem_degreeSet.mpr ⟨N, hn, rfl⟩) lt
  obtain ⟨U, hu, eq⟩ := mem_degreeSet.mp h
  exact ⟨s, t, eq ▸ hu.2, U, hu.1, eq⟩

abbrev Oracle (n m : ℕ) := Word m → (Fin n → ℕ) → Option (Word m)

/-- A successful call must return a factor for the requested degrees.
Failure certifies that there is no such factor. -/
def CorrectOracle (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (query : Oracle n m) : Prop :=
  ∀ M a, a ≤ b → Matching G 𝒞 a M → (∑ i, a i) = 2 * size M + 2 →
    (∀ U, query M a = some U → Factor G 𝒞 a U) ∧
    (query M a = none → ¬ ∃ U, Factor G 𝒞 a U)

/-- Ordered pairs keep the diagonal and cost at most n² queries per round. -/
def pairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun s => (List.finRange n).map fun t => (s, t)

theorem mem_pairs (s t : Fin n) : (s, t) ∈ pairs n := by
  simp [pairs]

theorem length_pairs (n : ℕ) : (pairs n).length = n * n := by
  have aux (l : List (Fin n)) :
      (l.flatMap fun s => (List.finRange n).map fun t => (s, t)).length =
        l.length * n := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Nat.add_mul, Nat.add_comm]
  simpa only [pairs, List.length_finRange] using aux (List.finRange n)

def scan (G : Graph n m) (b : Fin n → ℕ) (query : Oracle n m) (M : Word m) :
    List (Fin n × Fin n) → Option (Word m) × ℕ
  | [] => (none, 0)
  | (s,t) :: rest =>
    let a := augment (degree G M) s t
    if ∀ i, a i ≤ b i then
      match query M a with
      | some U => (some U, 1)
      | none =>
        let ans := scan G b query M rest
        (ans.1, ans.2 + 1)
    else scan G b query M rest

variable {query : Oracle n m}

theorem scan_bound (G : Graph n m) (b : Fin n → ℕ) (query : Oracle n m) (M : Word m)
    (l : List (Fin n × Fin n)) : (scan G b query M l).2 ≤ l.length := by
  induction l with
  | nil => simp [scan]
  | cons p l ih =>
    rcases p with ⟨s, t⟩
    rw [scan, List.length_cons]
    dsimp only
    split
    · split <;> simp only <;> omega
    · omega

/-- On failure every in-budget pair in the list has been ruled out. -/
theorem scan_spec (hq : CorrectOracle G 𝒞 b query) (hm : Matching G 𝒞 b M)
    (l : List (Fin n × Fin n)) :
    (∀ U, (scan G b query M l).1 = some U → Matching G 𝒞 b U ∧ size U = size M + 1) ∧
    ((scan G b query M l).1 = none → ∀ s t, (s,t) ∈ l →
      augment (degree G M) s t ≤ b → ¬ ∃ U, Factor G 𝒞 (augment (degree G M) s t) U) := by
  induction l with
  | nil => simp [scan]
  | cons p l ih =>
    rcases p with ⟨s,t⟩
    let a := augment (degree G M) s t
    have old : Matching G 𝒞 a M :=
      ⟨hm.1, fun i => by dsimp [a, augment]; omega⟩
    have total : (∑ i, a i) = 2 * size M + 2 := by
      rw [sum_augment, handshaking]
    rw [scan]
    dsimp only
    split
    next ok =>
      have spec := hq M a ok old total
      split
      next U eq =>
        have f := spec.1 U eq
        have hsz := f.matching.factor_iff.mp f
        refine ⟨?_, by simp⟩
        intro V same
        have : U = V := Option.some.inj same
        subst V
        exact ⟨⟨f.1, f.2.le.trans ok⟩, by omega⟩
      next eq =>
        refine ⟨ih.1, ?_⟩
        intro failed u v mem le
        rcases List.mem_cons.mp mem with e | tail
        · cases e
          exact spec.2 eq
        · exact ih.2 failed u v tail le
    next bad =>
      refine ⟨ih.1, ?_⟩
      intro failed u v mem le
      rcases List.mem_cons.mp mem with e | tail
      · cases e
        exact (bad le).elim
      · exact ih.2 failed u v tail le

/-- Return a solution and the number of oracle calls made. -/
def run (G : Graph n m) (b : Fin n → ℕ) (query : Oracle n m) :
    ℕ → Word m → Word m × ℕ
  | 0, M => (M, 0)
  | k + 1, M =>
    let nextStep := scan G b query M (pairs n)
    match nextStep.1 with
    | none => (M, nextStep.2)
    | some U =>
      let ans := run G b query k U
      (ans.1, nextStep.2 + ans.2)

theorem run_bound (G : Graph n m) (b : Fin n → ℕ) (query : Oracle n m)
    (k : ℕ) (M : Word m) : (run G b query k M).2 ≤ k * (n * n) := by
  induction k generalizing M with
  | zero => simp [run]
  | succ k ih =>
    have h := scan_bound G b query M (pairs n)
    rw [length_pairs] at h
    rw [run, Nat.succ_mul]
    dsimp only
    split
    · exact h.trans (Nat.le_add_left _ _)
    · rw [Nat.add_comm (k * _)]
      exact Nat.add_le_add h (ih _)

theorem run_maximum (hb : ∀ i, b i ≤ 2) (hex : DegreeExchange G 𝒞 b)
    (hq : CorrectOracle G 𝒞 b query) (k : ℕ) (hm : Matching G 𝒞 b M)
    (enough : n ≤ size M + k) : Maximum G 𝒞 b (run G b query k M).1 := by
  induction k generalizing M with
  | zero =>
    exact ⟨hm, fun N hn => (hn.size_le hb).trans (by simpa [run] using enough)⟩
  | succ k ih =>
    have spec := scan_spec hq hm (pairs n)
    rw [run]
    dsimp only
    split
    next failed =>
      refine ⟨hm, fun N hn => ?_⟩
      apply Nat.le_of_not_gt
      intro hlt
      obtain ⟨s, t, ok, f⟩ := improving_pair hex hm hn hlt
      exact spec.2 failed s t (mem_pairs s t) ok f
    next U found =>
      obtain ⟨hu, eq⟩ := spec.1 U found
      exact ih hu (by omega)

def solve (G : Graph n m) (b : Fin n → ℕ) (query : Oracle n m) : Word m × ℕ :=
  run G b query n Graph.emptyWord

/-- The outer optimization loop, relative to degree exchange and the
constructive one-augmentation oracle. The call bound counts invocations
of the oracle, without charging for its internal implementation. -/
theorem solve_spec (hc : Short G 𝒞) (hb : ∀ i, b i ≤ 2) (hex : DegreeExchange G 𝒞 b)
    (hq : CorrectOracle G 𝒞 b query) :
    Maximum G 𝒞 b (solve G b query).1 ∧ (solve G b query).2 ≤ n ^ 3 := by
  refine ⟨run_maximum hb hex hq n (hc.empty_matching b) (Nat.le_add_left _ _), ?_⟩
  exact (run_bound G b query n Graph.emptyWord).trans_eq (by ring)

end FourRestricted
