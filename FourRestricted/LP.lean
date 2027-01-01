-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.LPBounds
public import FourRestricted.LPFromPath
public import FourRestricted.LPToTables

@[expose] public section

namespace FourRestricted.LP
open TriangleFree Finset

variable {n m ℓ t : ℕ} {G : Graph n m} {b : Fin n → ℕ} {𝒞 : Cycles m} {M : Word m}
    {U T : Finset (Fin n)}

/-- A single feasibility LP for all possible lengths. The weight of
a copy is its empty marginal, so auxiliary normalization variables
can be eliminated. -/
def CombinedOver (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m) : Prop :=
  ∃ μ : ∀ i : Fin (2 * n + 1), Mass G b i.val K,
    (∀ i : Fin (2 * n + 1), Law G 𝒞 b M i.val (μ i)) ∧
      (∑ i : Fin (2 * n + 1), weight (G := G) (b := b) (ℓ := i.val) (μ i)) = 1

abbrev Combined (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m) : Prop :=
  CombinedOver ℚ G 𝒞 b M

private theorem null_law (K : Type) [Field K] [LinearOrder K] (G : Graph n m)
    (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m) (ℓ : ℕ) :
    Law (K := K) G 𝒞 b M ℓ (fun _ _ => 0) :=
  ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun _ _ _ _ => by simp⟩

theorem combined_iff_field (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    CombinedOver K G 𝒞 b M ↔ ∃ ℓ ≤ 2 * n, FeasibleOver K G 𝒞 b M ℓ := by
  constructor
  · rintro ⟨μ, h, total⟩
    obtain ⟨i, _, ne⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ i : Fin (2 * n + 1), weight (G := G) (b := b) (ℓ := i.val) (μ i)) ≠ 0 by
        rw [total]
        exact one_ne_zero)
    exact ⟨i, Nat.le_of_lt_succ i.isLt,
      (h i).normalized (lt_of_le_of_ne ((h i).nonneg _ _) ne.symm)⟩
  · rintro ⟨ℓ, len, feasible⟩
    let j : Fin (2 * n + 1) := ⟨ℓ, Nat.lt_succ_of_le len⟩
    have copies : ∀ i : Fin (2 * n + 1), ∃ μ : Mass G b i.val K,
        Law G 𝒞 b M i.val μ ∧ weight (G := G) (b := b) (ℓ := i.val) μ = if i = j then 1 else 0 := by
      intro i
      by_cases eq : i = j
      · rw [ite_eq_left eq, eq]
        exact feasible
      rw [ite_eq_right eq]
      exact ⟨_, null_law K G 𝒞 b M i.val, rfl⟩
    choose μ h hw using copies
    exact ⟨μ, h, by simp [hw]⟩

theorem combined_iff : Combined G 𝒞 b M ↔ ∃ ℓ ≤ 2 * n, Feasible G 𝒞 b M ℓ :=
  combined_iff_field ℚ

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem combined_of_factor {O : Word m} (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2) (hf : Factor G 𝒞 b O) :
    CombinedOver K G 𝒞 b M :=
  (combined_iff_field K).mpr (feasible_of_factor hs hb hm gap hf)

theorem accepts_of_combined (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2)
    (lp : CombinedOver K G 𝒞 b M) :
    (graphTables G 𝒞 b).Accepts (Record.start b G M) (2 * n) := by
  obtain ⟨ℓ, len, feasible⟩ := (combined_iff_field K).mp lp
  exact accepts_of_feasible hm gap len feasible

theorem combined_variables_le (G : Graph n m) (b : Fin n → ℕ) :
    (∑ i : Fin (2 * n + 1), variableCount G b i.val) ≤
      (2 * n + 1) * (4 ^ 33 * (n + 1) ^ 165) := by
  apply (sum_le_sum (fun i _ => variables_le G b (Nat.le_of_lt_succ i.isLt))).trans
  simp

/-- Each old normalizing equation contributed one term. In their place
the joint normalization contributes one term from each copy. -/
theorem combined_terms_le (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m) :
    (∑ i : Fin (2 * n + 1), terms G 𝒞 b M i.val) ≤
      (2 * n + 1) * (1 + (2 + 2 ^ 33 * 2) * (4 ^ 33 * (n + 1) ^ 165)) := by
  apply (sum_le_sum (fun i _ => terms_le G 𝒞 b M (Nat.le_of_lt_succ i.isLt))).trans
  simp

end FourRestricted.LP
