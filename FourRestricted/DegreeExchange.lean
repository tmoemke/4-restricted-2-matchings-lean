-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.DegreePath
public import FourRestricted.PathStep
public import FourRestricted.Mask

@[expose] public section

namespace FourRestricted
open TriangleFree

/-- Simultaneous exchange for the degree vectors of admissible matchings
with prescribed forbidden triangles and squares. -/
theorem degree_exchange {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2) : DegreeExchange G 𝒞 b :=
  (Path.one_step hs hb).degree_exchange hb

theorem universalExchange : UniversalExchange := @degree_exchange

end FourRestricted
