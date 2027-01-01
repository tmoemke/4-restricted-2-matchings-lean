-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Obstruction
public import FourRestricted.Deletion

@[expose] public section

/-! After the deletion phase only incumbent edges remain to be chosen. -/
namespace FourRestricted
open TriangleFree

/-- All edge choices outside the incumbent agree with the final mask. -/
def Frozen {m : ℕ} (M : Word m) (D : Finset (Fin m)) (X : Word m) : Prop :=
  ∀ e, M e = false → (X e = true ↔ e ∈ D)

def maskWord {m : ℕ} (D : Finset (Fin m)) : Word m := fun e => decide (e ∈ D)

variable {n m : ℕ} {M X : Word m} {D : Finset (Fin m)}

theorem Frozen.allowed (h : Frozen M D X) (hm : Deletion.Allowed D M) :
    Deletion.Allowed D X := by
  intro e he
  cases hM : M e with
  | false => exact (h e hM).mp he
  | true => exact hm e hM

/-- Each degree is the sum of the variable contribution from the incumbent
and the already fixed contribution from the surviving non-incumbent edges. -/
theorem residual_degree (h : Frozen M D X) (G : Graph n m) (v : Fin n) :
    degree G X v = ((selectedStar G M v).filter fun e => X e = true).card +
      (selectedStar G (maskWord D) v \ selectedStar G M v).card := by
  have partition : selectedStar G X v =
      ((selectedStar G M v).filter fun e => X e = true) ∪
        (selectedStar G (maskWord D) v \ selectedStar G M v) := by
    ext e
    cases hm : M e with
    | false => simp [hm, h e hm, maskWord]
    | true =>
      by_cases inc : (G.edge e).1 = v ∨ (G.edge e).2 = v <;> simp [hm, inc]
  rw [← card_selectedStar, partition, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ left right =>
    (Finset.mem_sdiff.mp right).2 (Finset.mem_filter.mp left).1

end FourRestricted
