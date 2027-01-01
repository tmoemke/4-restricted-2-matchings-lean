-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Obstruction
public import FourRestricted.Signatures
public import FourRestricted.Augment
public import FourRestricted.Deletion
public import Mathlib.Logic.Relation

@[expose] public section

/-! Edges belong to the same block if one can pass from one to the other
by a sequence of forbidden cycles. Uncovered edges are singleton blocks. -/
namespace FourRestricted
open TriangleFree

variable {n m : ℕ}

def CoCyclic (ℱ : Cycles m) (e f : Fin m) : Prop :=
  ∃ C ∈ ℱ, e ∈ C ∧ f ∈ C

abbrev SameBlock (ℱ : Cycles m) := Relation.ReflTransGen (CoCyclic ℱ)

def BlockCover (G : Graph n m) (ℱ : Cycles m) : Prop :=
  ∀ e : Fin m, ∃ U : Finset (Fin n), U.card ≤ 3 ∧
    ∀ f, SameBlock ℱ e f → (G.edge f).1 ∈ U ∨ (G.edge f).2 ∈ U

/-- Exchange in the graph restricted to a set of allowed edges. -/
def MaskedExchange (G : Graph n m) (ℱ : Cycles m) (b : Fin n → ℕ) : Prop :=
  ∀ D : Finset (Fin m), JumpExchange (fun x =>
    ∃ M, Matching G ℱ b M ∧ Deletion.Allowed D M ∧ degree G M = x)

end FourRestricted
