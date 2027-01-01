-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Obstruction

@[expose] public section

/-!
The potential of Noguchi and Terao counts common edges and vertices
incident with two common edges. The local exchange will work even when
the comparison matching is not a factor. This is useful for degree
exchange as well as for the path to a factor.
-/
namespace FourRestricted.Path
open TriangleFree Finset

variable {n m : ℕ}

def common (O M : Word m) : Word m := fun e => O e && M e

def doubled (G : Graph n m) (M : Word m) : Finset (Fin n) :=
  univ.filter fun v => 2 ≤ degree G M v

def potential (G : Graph n m) (O M : Word m) : ℕ :=
  size (common O M) + (doubled G (common O M)).card

variable {𝒞 : Cycles m} {b : Fin n → ℕ}

theorem potential_le (G : Graph n m) (O M : Word m) (ho : Matching G 𝒞 b O)
    (hb : ∀ i, b i ≤ 2) : potential G O M ≤ 2*n := by
  have edges : size (common O M) ≤ size O := by
    refine sum_le_sum fun e _ => ?_
    cases h : O e <;> cases k : M e <;> simp [common, h, k]
  have vertices := card_le_univ (doubled G (common O M))
  rw [Fintype.card_fin] at vertices
  unfold potential
  rw [two_mul]
  exact Nat.add_le_add (edges.trans (ho.size_le hb)) vertices

/-- Either add a unit at each of two vertices deficient relative to O,
or transfer the deficit to another vertex while increasing the potential. -/
def HasStep (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) : Prop :=
  ∀ ⦃M O : Word m⦄ ⦃u : Fin n⦄,
    Matching G 𝒞 b M → Matching G 𝒞 b O → degree G M u < degree G O u →
    (∃ (v : Fin n) (L : Word m), degree G M v < degree G O v ∧ v ≠ u ∧
      Matching G 𝒞 b L ∧ ∀ i, degree G L i = degree G M i +
        (if i = u then 1 else 0) + (if i = v then 1 else 0)) ∨
    (∃ (w : Fin n) (L : Word m), Matching G 𝒞 b L ∧ potential G O M < potential G O L ∧
      ∀ i, degree G L i + (if i = w then 1 else 0) =
        degree G M i + (if i = u then 1 else 0))

end FourRestricted.Path
