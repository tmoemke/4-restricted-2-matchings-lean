-- SPDX-License-Identifier: Apache-2.0
module

public import Std

@[expose] public section

/-! Simultaneous two-step exchange for nonnegative degree vectors.
Both steps may use the same coordinate if it still differs after the first step. -/
namespace FourRestricted
universe u
variable {ι : Type u} [DecidableEq ι]

/-- Change one coordinate by a unit towards the other vector.
The exchange property below requires the chosen coordinates to differ. -/
def advance (x y : ι → Nat) (i : ι) : ι → Nat :=
  fun k => if k = i then if x i < y i then x i + 1 else x i - 1 else x k

/-- The simultaneous exchange axiom for a constant-parity jump system. -/
def JumpExchange (J : (ι → Nat) → Prop) : Prop :=
  ∀ ⦃x y⦄, J x → J y → ∀ i, x i ≠ y i →
    ∃ j, advance x y i j ≠ y j ∧
      J (advance (advance x y i) y j) ∧ J (advance (advance y x i) x j)

end FourRestricted
