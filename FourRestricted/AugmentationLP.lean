-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.LP
public import FourRestricted.Decision
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Exactness for one augmentation. The feasibility LP has one copy for
each possible number of neutral moves and uses at most 33 names per joint
distribution. It makes no claim about integrality of all feasible points. -/
namespace FourRestricted.LP
open TriangleFree

variable {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ} {M : Word m}

/-- Normalizing a positive copy and the support argument work over
any linearly ordered field. -/
theorem augmentation_iff_field (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2) :
    CombinedOver K G 𝒞 b M ↔ ∃ U, Factor G 𝒞 b U :=
  ⟨fun h => factor_of_accepts hs hb hm gap (accepts_of_combined hm gap h),
   fun ⟨_,h⟩ => combined_of_factor hs hb hm gap h⟩

theorem one_length_iff_field (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2) :
    (∃ ℓ ≤ 2 * n, FeasibleOver K G 𝒞 b M ℓ) ↔ ∃ U, Factor G 𝒞 b U :=
  (combined_iff_field K).symm.trans (augmentation_iff_field K hs hb hm gap)

theorem augmentation_iff (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2) :
    Combined G 𝒞 b M ↔ ∃ U, Factor G 𝒞 b U :=
  augmentation_iff_field ℚ hs hb hm gap

theorem one_length_iff (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2) :
    (∃ ℓ ≤ 2 * n, Feasible G 𝒞 b M ℓ) ↔ ∃ U, Factor G 𝒞 b U :=
  one_length_iff_field ℚ hs hb hm gap

theorem augmentation_iff_real (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2) :
    CombinedOver ℝ G 𝒞 b M ↔ ∃ U, Factor G 𝒞 b U :=
  augmentation_iff_field ℝ hs hb hm gap

theorem one_length_iff_real (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2) :
    (∃ ℓ ≤ 2 * n, FeasibleOver ℝ G 𝒞 b M ℓ) ↔ ∃ U, Factor G 𝒞 b U :=
  one_length_iff_field ℝ hs hb hm gap

end FourRestricted.LP
