-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Recovery

@[expose] public section

/-! List encodings used by the bit algorithms. A cycle is an incidence
word in the same edge order as the incumbent. Its position in the list
is arbitrary, and repetitions are harmless. -/
namespace FourRestricted.Raw
open TriangleFree

abbrev Edges := List (ℕ × ℕ)
abbrev Family := List (List Bool)
abbrev Input := Edges × Family × List ℕ
abbrev Near := Input × List Bool
abbrev Trial := Near × List Bool
abbrev Answer := Bool × List Bool

variable {n m : ℕ}

def edges (G : Graph n m) : Edges :=
  List.ofFn fun e => ((G.edge e).1.val, (G.edge e).2.val)

def bits (S : Finset (Fin m)) : List Bool :=
  List.ofFn fun e => decide (e ∈ S)

def Represents (𝒞 : Cycles m) (cs : Family) : Prop :=
  (∀ c ∈ cs, ∃ C ∈ 𝒞, c = bits C) ∧ (∀ C ∈ 𝒞, bits C ∈ cs)

def input (G : Graph n m) (cs : Family) (b : Fin n → ℕ) : Input :=
  (edges G, cs, List.ofFn b)

def near (G : Graph n m) (cs : Family) (b : Fin n → ℕ) (M : Word m) : Near :=
  (input G cs b, List.ofFn M)

def trial (G : Graph n m) (cs : Family) (b : Fin n → ℕ) (M : Word m)
    (D : Finset (Fin m)) : Trial := (near G cs b M, bits D)

def Decides (f : Near → Bool) : Prop :=
  ∀ {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {cs : Family} {b : Fin n → ℕ} {M : Word m},
    Represents 𝒞 cs → Short G 𝒞 → (∀ v, b v ≤ 2) → Matching G 𝒞 b M →
    (∑ v, b v) = 2 * size M + 2 → (f (near G cs b M) = true ↔ ∃ N, Factor G 𝒞 b N)

def Finishes (f : Trial → List Bool) : Prop :=
  ∀ {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {cs : Family} {b : Fin n → ℕ} {M : Word m}
    {D : Finset (Fin m)}, Represents 𝒞 cs → Short G 𝒞 → (∀ v, b v ≤ 2) →
    Matching G 𝒞 b M → Recovery.Pruned G 𝒞 b M D →
    ∃ N, f (trial G cs b M D) = List.ofFn N ∧ Factor G 𝒞 b N ∧ Deletion.Allowed D N

end FourRestricted.Raw
