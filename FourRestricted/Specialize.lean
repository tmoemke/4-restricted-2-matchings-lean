-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.TwoSAT

@[expose] public section

/-! Specializing a Boolean variable in a formula of forbidden patterns.
A clause mentioning the variable either becomes automatically satisfied or
forbids its remaining pattern. Clauses of empty scope are retained. -/
namespace FourRestricted.TwoSAT
open TriangleFree Finset

variable {m : ℕ}

def untouched (P : Formula m) (i : Fin m) : Formula m :=
  P.filter fun c => i ∉ c.scope

/-- Only clauses that mention the assigned variable and agree with
its assigned value in their forbidden pattern need shortening. -/
def specialize (P : Formula m) (i : Fin m) (b : Bool) : Formula m :=
  (P.filter fun c => i ∈ c.scope ∧ (b = true ↔ i ∈ c.pattern)).image fun c =>
    ⟨c.scope.erase i, c.pattern.erase i⟩

variable {P : Formula m} {i : Fin m} {b : Bool} {X : Word m} {c : Clause m}

theorem mem_specialize (h : c ∈ specialize P i b) :
    ∃ a ∈ P, i ∈ a.scope ∧ c.scope = a.scope.erase i ∧ c.pattern = a.pattern.erase i := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  obtain ⟨mem, hit, _⟩ := mem_filter.mp ha
  exact ⟨a, mem, hit, rfl, rfl⟩

private theorem update_miss (miss : i ∉ c.scope) :
    (c.scope.filter fun e => Function.update X i b e = true) =
      (c.scope.filter fun e => X e = true) := by
  ext e
  by_cases he : e = i
  · subst e
    simp [miss]
  · simp [he]

private theorem update_hit (hit : i ∈ c.scope) :
    (c.scope.filter fun e => Function.update X i b e = true) = c.pattern ↔
      (b = true ↔ i ∈ c.pattern) ∧
        ((c.scope.erase i).filter fun e => X e = true) = c.pattern.erase i := by
  constructor
  · intro h
    constructor
    · simpa [hit] using Finset.ext_iff.mp h i
    · ext e
      by_cases he : e = i
      · subst e
        simp
      · simpa [he] using Finset.ext_iff.mp h e
  · rintro ⟨agree, h⟩
    ext e
    by_cases he : e = i
    · subst e
      simpa [hit] using agree
    · simpa [he] using Finset.ext_iff.mp h e

/-- Evaluating the original formula at the updated word is equivalent
to evaluating both parts of the reduced formula at the original word. -/
theorem specialize_iff :
    Satisfies P (Function.update X i b) ↔
      Satisfies (untouched P i) X ∧ Satisfies (specialize P i b) X := by
  constructor
  · intro sat
    constructor
    · intro a ha eq
      obtain ⟨mem, miss⟩ := mem_filter.mp ha
      exact sat a mem ((update_miss miss).trans eq)
    · intro a ha eq
      obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
      obtain ⟨mem, hit, agree⟩ := mem_filter.mp hd
      exact sat d mem ((update_hit hit).mpr ⟨agree, eq⟩)
  · rintro ⟨unchanged, reduced⟩ a ha eq
    by_cases hit : i ∈ a.scope
    · obtain ⟨agree, short⟩ := (update_hit hit).mp eq
      exact reduced _ (mem_image_of_mem _ (mem_filter.mpr ⟨ha, hit, agree⟩)) short
    · exact unchanged a (mem_filter.mpr ⟨ha, hit⟩) ((update_miss hit).symm.trans eq)

end FourRestricted.TwoSAT
