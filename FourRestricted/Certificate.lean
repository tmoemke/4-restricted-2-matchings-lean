-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Interpretation
public import FourRestricted.DegreeExchange
public import TriangleFree.RationalCertificate

@[expose] public section

/-! No certificate or minimal obstruction is computed by the algorithm.
Given a covered subfamily forbidding every factor, the certificate for
its gates rules out acceptance for the original family at every level. -/
namespace FourRestricted
open TriangleFree TriangleFree.Dual Gates

variable {n m : ℕ} {G : Graph n m} {ℱ 𝒞 : Cycles m} {b : Fin n → ℕ} {M : Word m}

theorem rejects_of_cover (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ v, b v) = 2 * size M + 2)
    (sub : ℱ ⊆ 𝒞) (no : ¬∃ X, Factor G ℱ b X) (hc : BlockCover G ℱ) (limit : ℕ) :
    ¬ (graphTables G 𝒞 b).Accepts (Record.start b G M) limit := by
  have short := hs.mono sub
  have hx := Gates.exchange (universalExchange.masked short hb)
  have feas := Gates.feasible hb (Record.legal_start hm gap) sub
  obtain ⟨R, C, _, rows, _, _, tight⟩ := rational_certificate hx feas
  have best := (tight _ feas).mpr (fun U hu =>
    le_of_eq ((optimum short no hu).trans (optimum short no feas).symm))
  exact SparseTables.rejects (M := Record.start b G M)
    (interpretation hc sub hb) rows.2 best limit

end FourRestricted
