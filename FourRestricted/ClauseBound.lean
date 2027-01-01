-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.TwoSAT
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! A bound on the number of distinct clauses in any binary formula. -/

namespace FourRestricted.TwoSAT
open Finset

variable {m : ℕ}

private abbrev Slot (m : ℕ) := Option (Fin m × Bool)

private def literal : Slot m → Clause m
  | none => ⟨∅, ∅⟩
  | some (e, sign) => ⟨{e}, if sign then {e} else ∅⟩

private def decode (code : Slot m × Slot m) : Clause m :=
  let a := literal code.1
  let b := literal code.2
  ⟨a.scope ∪ b.scope, a.pattern ∪ b.pattern⟩

private theorem represent (S T : Finset (Fin m)) (h : S.card ≤ 2) :
    ∃ code, decode code = (⟨S, S.filter (· ∈ T)⟩ : Clause m) := by
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with hz | ho | ht
  · obtain rfl := card_eq_zero.mp hz
    exact ⟨(none, none), by simp [decode, literal]⟩
  · obtain ⟨i, rfl⟩ := card_eq_one.mp ho
    refine ⟨(some (i, decide (i ∈ T)), none), ?_⟩
    by_cases hi : i ∈ T <;> simp [decode, literal, filter_singleton, hi]
  · obtain ⟨i, j, _, rfl⟩ := card_eq_two.mp ht
    refine ⟨(some (i, decide (i ∈ T)), some (j, decide (j ∈ T))), ?_⟩
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
      simp [decode, literal, filter_insert, filter_singleton, hi, hj]

/-- Each of two slots is either empty or a signed variable. This includes
the empty clause and still bounds the formula when there are no variables. -/
theorem binary_card {m : ℕ} {P : Formula m} (h : Binary P) : P.card ≤ (2 * m + 1) ^ 2 := by
  have sub : P ⊆ univ.image decode := by
    intro c hc
    obtain ⟨small, valid⟩ := h c hc
    obtain ⟨code, eq⟩ := represent c.scope c.pattern small
    have filter_eq : c.scope.filter (· ∈ c.pattern) = c.pattern := by
      ext i
      exact mem_filter.trans ⟨fun hi => hi.2, fun hi => ⟨valid hi, hi⟩⟩
    rw [filter_eq] at eq
    exact mem_image.mpr ⟨code, mem_univ _, eq⟩
  refine (card_le_card sub).trans (card_image_le.trans_eq ?_)
  simp [Slot, pow_two, Nat.mul_comm]

end FourRestricted.TwoSAT
