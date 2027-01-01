-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.PathMoves

@[expose] public section

namespace FourRestricted.Path
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M O : Word m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {u v w a : Fin n} {e f g i j : Fin m}

/-- A full sequence of proposals, with exactly `i` neutral exchanges
followed by one insertion. -/
def Run (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m) (i : ℕ) : Prop :=
  ∃ x : ℕ → Record n m, x 0 = Record.start b G M ∧
    (∀ j < i, ∃ p : Proposal G .neutral, Proposal.Step 𝒞 b p univ (x j) (x (j + 1))) ∧
    ∃ (p : Proposal G .final) (y : Record n m), Proposal.Step 𝒞 b p univ (x i) y

private theorem prepend {L : Word m} {k : ℕ}
    (step : ∃ p : Proposal G .neutral, Proposal.Step 𝒞 b p univ
      (Record.start b G M) (Record.start b G L)) (run : Run G 𝒞 b L k) :
    Run G 𝒞 b M (k + 1) := by
  obtain ⟨x, start, neutral, last⟩ := run
  let y : ℕ → Record n m
    | 0 => Record.start b G M
    | j + 1 => x j
  refine ⟨y, rfl, ?_, last⟩
  intro j hj
  cases j with
  | zero =>
    change ∃ p : Proposal G .neutral, Proposal.Step 𝒞 b p univ (Record.start b G M) (x 0)
    rwa [start]
  | succ j => exact neutral j (Nat.lt_of_succ_lt_succ hj)

private theorem bounded (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2)
    (hf : Factor G 𝒞 b O) (k : ℕ) (reserve : 2 * n < potential G O M + k) :
    ∃ i < k, Run G 𝒞 b M i := by
  induction k generalizing M with
  | zero =>
    have := potential_le G O M hf.matching hb
    omega
  | succ k ih =>
    obtain ⟨u, hu⟩ : ∃ u, degree G M u < degree G O u := by
      by_contra! h
      have le := sum_le_sum (s := univ) (fun u _ => h u)
      rw [hf.2, gap, handshaking] at le
      omega
    rcases improving_edge hs (fun x => (hm.2 x).trans (hb x))
      (fun x => (hf.matching.2 x).trans (hb x)) hm.1 hf.1 hu with
      ⟨e, v, edge, me, _, hv, ok⟩ | ⟨e, g, v, w, edge, del, me, _, mg, ok, gain⟩
    · have h := add_matching hm hf.matching hu hv edge me ok
      obtain ⟨p, last⟩ := insert_step hm gap edge me h
      exact ⟨0, Nat.succ_pos k, fun _ => Record.start b G M, rfl,
        fun _ h => (Nat.not_lt_zero _ h).elim, p, _, last⟩
    · have h := swap_matching hm hf.matching hu edge del me mg ok
      obtain ⟨i, hi, run⟩ := ih h (by rwa [swap_size me mg]) (by omega)
      exact ⟨i + 1, Nat.succ_lt_succ hi,
        prepend (exchange_step hm gap edge del me mg h) run⟩

end FourRestricted.Path

namespace FourRestricted
open TriangleFree

variable {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ} {M O : Word m}

/-- Single-edge exchanges, after Noguchi and Terao, Lemma 6.
The potential bounds the number of replacements by twice the number of
vertices. Every transition uses the same proposals as the table test. -/
theorem single_edge_path (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2)
    (hf : Factor G 𝒞 b O) : ∃ i ≤ 2 * n, Path.Run G 𝒞 b M i := by
  obtain ⟨i, hi, run⟩ := Path.bounded hs hb hm gap hf (2 * n + 1) (by omega)
  exact ⟨i, Nat.le_of_lt_succ hi, run⟩

/-- Completeness of the graph tables for a two-unit deficit. -/
theorem accepts_of_factor (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2)
    (hf : Factor G 𝒞 b O) :
    (graphTables G 𝒞 b).Accepts (Record.start b G M) (2 * n) := by
  obtain ⟨i, hi, x, start, neutral, p, y, last⟩ := single_edge_path hs hb hm gap hf
  rw [← start]
  exact (accepts_path x hi neutral last).1

end FourRestricted
