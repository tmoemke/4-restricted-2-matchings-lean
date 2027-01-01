-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Records

@[expose] public section

/-! Instantiation of the sparse table test on the graph. Every proposal
fixes the old deficit vector before the universal extension test. -/
namespace FourRestricted
open TriangleFree
variable {n m : ℕ}

def endpoints (G : Graph n m) (e : Fin m) : Finset (Fin n) :=
  {(G.edge e).1, (G.edge e).2}

/-- A neutral move exchanges distinct edges whose union uses three vertices.
A final insertion uses just two. -/
structure Proposal (G : Graph n m) (k : MoveKind) where
  old : Fin n → ℕ
  add : Fin m
  drop : Option (Fin m)
  kind : match k with
    | .neutral => ∃ e, drop = some e ∧ e ≠ add
    | .final => drop = none
  small : (endpoints G add ∪ (drop.elim ∅ (endpoints G))).card ≤ 3

def MoveKind.remaining : MoveKind → ℕ
  | .neutral => 2
  | .final => 0

namespace Proposal
variable {G : Graph n m} {k : MoveKind} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {U T : Finset (Fin n)} {x y : Record n m}

def points (p : Proposal G k) : Finset (Fin n) :=
  endpoints G p.add ∪ p.drop.elim ∅ (endpoints G)

/-- Legality at all endpoints determines the new deficits on the move.
Off the endpoints the old deficits are carried over unchanged. -/
structure Step (𝒞 : Cycles m) (b : Fin n → ℕ) (p : Proposal G k)
    (U : Finset (Fin n)) (x y : Record n m) : Prop where
  before : x.Legal G 𝒞 b U
  after : y.Legal G 𝒞 b U
  fixed : x.missing = p.old
  two : (∑ v, x.missing v) = 2
  total : (∑ v, y.missing v) = k.remaining
  outside : ∀ v ∉ p.points, x.missing v = y.missing v
  insert : x.bits p.add = false ∧ y.bits p.add = true
  erase : ∀ e, p.drop = some e → x.bits e = true ∧ y.bits e = false
  unchanged : ∀ e, e ≠ p.add → p.drop ≠ some e → x.bits e = y.bits e

theorem Step.restrict {p : Proposal G k} (h : Step 𝒞 b p U x y) (ht : T ⊆ U) (hp : p.points ⊆ T) :
    Step 𝒞 b p T (x.restrict G T) (y.restrict G T) := by
  refine ⟨h.before.restrict_to ht, h.after.restrict_to ht, h.fixed, h.two, h.total,
    h.outside, ?_, ?_, ?_⟩
  · have vis : Record.Visible G T p.add :=
      Or.inl (hp (Finset.mem_union.mpr (.inl (by simp [endpoints]))))
    simpa only [Record.restrict, ite_eq_left vis] using h.insert
  · intro e he
    have vis : Record.Visible G T e :=
      Or.inl (hp (Finset.mem_union.mpr (.inr (by simp [he, endpoints]))))
    simpa only [Record.restrict, ite_eq_left vis] using h.erase e he
  · intro e ha he
    simp only [Record.restrict, h.unchanged e ha he]

end Proposal

def graphTables (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) : SparseTables (Fin n) where
  Record _ := Record n m
  restrict := fun {_ T} _ x => x.restrict G T
  Proposal := Proposal G
  points := Proposal.points
  small := fun p => p.small
  step := fun {_} p {U} x y => Proposal.Step 𝒞 b p U x y

theorem hereditary (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) :
    (graphTables G 𝒞 b).Hereditary where
  comp := fun h _ x => Record.restrict_comp G h x
  step := by
    intro k p V x y h U sub hp
    exact Proposal.Step.restrict h sub hp

/-- Completeness for every genuine sequence with at most 2n neutral moves.
Constructing such a sequence from a given factor is a separate lemma. -/
theorem accepts_path {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    (x : ℕ → Record n m) {i : ℕ} (hi : i ≤ 2 * n)
    (neutral : ∀ j < i, ∃ p : Proposal G .neutral,
      Proposal.Step 𝒞 b p Finset.univ (x j) (x (j + 1)))
    {p : Proposal G .final} {y : Record n m}
    (last : Proposal.Step 𝒞 b p Finset.univ (x i) y) :
    (graphTables G 𝒞 b).Accepts (x 0) (2 * n) ∧ Factor G 𝒞 b y.bits :=
  ⟨SparseTables.accepts_of_run (hereditary G 𝒞 b) x hi neutral
    (p := p) (y := y) last, last.after.factor_of_full last.total⟩

end FourRestricted
