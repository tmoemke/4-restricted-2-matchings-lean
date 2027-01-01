-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Merge
public import FourRestricted.Specialize
public import FourRestricted.ClauseBound

@[expose] public section

/-!
Boolean elimination. After fixing one variable, each clause that used
the variable has at most one remaining literal. Distributing the two
possible values against each other therefore produces only binary clauses.
We use finite sets to discard repeated clauses.
-/
namespace FourRestricted.TwoSAT
open TriangleFree Finset

variable {m : ℕ} {P : Formula m} {i : Fin m} {X : Word m}

def eliminate (P : Formula m) (i : Fin m) : Formula m :=
  untouched P i ∪ merge (specialize P i false) (specialize P i true)

theorem eliminate_iff :
    Satisfies (eliminate P i) X ↔ ∃ b, Satisfies P (Function.update X i b) := by
  have split : Satisfies (eliminate P i) X ↔ Satisfies (untouched P i) X ∧
      Satisfies (merge (specialize P i false) (specialize P i true)) X :=
    forall_mem_union
  rw [split, merge_iff]
  constructor
  · rintro ⟨h, hf | ht⟩
    · exact ⟨false, specialize_iff.mpr ⟨h, hf⟩⟩
    · exact ⟨true, specialize_iff.mpr ⟨h, ht⟩⟩
  · rintro ⟨b, hb⟩
    obtain ⟨h, hs⟩ := specialize_iff.mp hb
    cases b
    · exact ⟨h, .inl hs⟩
    · exact ⟨h, .inr hs⟩

private theorem specialize_small (h : Binary P) {b : Bool} {c : Clause m}
    (hc : c ∈ specialize P i b) : c.scope.card ≤ 1 ∧ c.pattern ⊆ c.scope := by
  obtain ⟨a, ha, hi, sc, eq⟩ := mem_specialize hc
  obtain ⟨le, sub⟩ := h a ha
  rw [sc, eq, card_erase_of_mem hi]
  refine ⟨by omega, ?_⟩
  intro e he
  obtain ⟨ne, mem⟩ := mem_erase.mp he
  exact mem_erase.mpr ⟨ne, sub mem⟩

theorem Binary.eliminate (h : Binary P) (i : Fin m) : Binary (TwoSAT.eliminate P i) := by
  intro c hc
  rcases mem_union.mp hc with left | right
  · exact h c (mem_filter.mp left).1
  obtain ⟨u, hu, v, hv, eqs, eqp⟩ := mem_merge right
  obtain ⟨lu, su⟩ := specialize_small h hu
  obtain ⟨lv, sv⟩ := specialize_small h hv
  rw [eqs, eqp]
  exact ⟨(card_union_le _ _).trans (Nat.add_le_add lu lv), union_subset_union su sv⟩

/-- A list may include variables unused by the formula. -/
def Supported (P : Formula m) (l : List (Fin m)) : Prop :=
  ∀ c ∈ P, ∀ e ∈ c.scope, e ∈ l

theorem Supported.tail {l : List (Fin m)} (h : Supported P (i :: l)) :
    Supported (eliminate P i) l := by
  have aux {b : Bool} (c : Clause m) (hc : c ∈ specialize P i b) (e : Fin m)
      (he : e ∈ c.scope) : e ∈ l := by
    obtain ⟨a, ha, _, eq, _⟩ := mem_specialize hc
    rw [eq] at he
    obtain ⟨ne, mem⟩ := mem_erase.mp he
    exact (List.mem_cons.mp (h a ha e mem)).resolve_left ne
  intro c hc e he
  rcases mem_union.mp hc with left | right
  · obtain ⟨mem, absent⟩ := mem_filter.mp left
    exact (List.mem_cons.mp (h c mem e he)).resolve_left (fun eq => absent (eq ▸ he))
  · obtain ⟨u, hu, v, hv, eqs, _⟩ := mem_merge right
    rw [eqs] at he
    exact (mem_union.mp he).elim (aux u hu e) (aux v hv e)

instance (P : Formula m) (X : Word m) : Decidable (Satisfies P X) := by
  unfold Satisfies
  infer_instance

/-- Each recursive call returns a stored vector. Returning a function here
would let the evaluator repeat elimination for every read of a bit. -/
def assign (P : Formula m) : List (Fin m) → Vector Bool m
  | [] => Vector.ofFn Graph.emptyWord
  | i :: l =>
    let X := Recovery.asWord (assign (eliminate P i) l)
    if Satisfies P (Function.update X i false) then Vector.ofFn (Function.update X i false)
    else Vector.ofFn (Function.update X i true)

theorem assign_correct {l : List (Fin m)} (sp : Supported P l)
    (sat : ∃ X, Satisfies P X) : Satisfies P (Recovery.asWord (assign P l)) := by
  induction l generalizing P with
  | nil =>
    obtain ⟨X, hx⟩ := sat
    intro c hc
    have empty : c.scope = ∅ := eq_empty_iff_forall_notMem.mpr
      fun e he => List.not_mem_nil (sp c hc e he)
    have h := hx c hc
    simpa [empty] using h
  | cons i l ih =>
    obtain ⟨X, hx⟩ := sat
    have sat' : Satisfies (eliminate P i) X :=
      eliminate_iff.mpr ⟨X i, by simpa using hx⟩
    obtain ⟨b, hb⟩ := eliminate_iff.mp (ih sp.tail ⟨X, sat'⟩)
    rw [assign]
    dsimp only
    split
    · rwa [Recovery.asWord_ofFn]
    next bad =>
      rw [Recovery.asWord_ofFn]
      cases b
      · exact (bad hb).elim
      · exact hb

def solve (P : Formula m) := assign P (List.finRange m)

theorem solve_correct : SolverSpec (solve (m := m)) := by
  intro Q _ sat
  exact assign_correct (fun _ _ i _ => List.mem_finRange i) sat

/-- Every formula reached after eliminating any prefix has quadratic size. -/
theorem stage_bound (h : Binary P) (l : List (Fin m)) :
    (l.foldl eliminate P).card ≤ (2 * m + 1) ^ 2 := by
  induction l generalizing P with
  | nil => exact binary_card h
  | cons i l ih => exact ih (h.eliminate i)

end FourRestricted.TwoSAT
