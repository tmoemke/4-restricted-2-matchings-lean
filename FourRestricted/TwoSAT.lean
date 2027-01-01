-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.ResidualCycles
public import FourRestricted.Recovery

@[expose] public section

/-!
Direct reduction of the residual problem to 2-SAT. A clause forbids
one assignment on its scope. It contains a negative literal for each
edge of the forbidden pattern and a positive literal for each other
edge of the scope. Empty clauses are allowed.
-/
namespace FourRestricted.TwoSAT
open TriangleFree Finset

structure Clause (m : ℕ) where
  scope : Finset (Fin m)
  pattern : Finset (Fin m)
  deriving DecidableEq

abbrev Formula (m : ℕ) := Finset (Clause m)

variable {n m : ℕ}

def Binary (P : Formula m) : Prop :=
  ∀ c ∈ P, c.scope.card ≤ 2 ∧ c.pattern ⊆ c.scope

def Satisfies (P : Formula m) (X : Word m) : Prop :=
  ∀ c ∈ P, (c.scope.filter fun e => X e = true) ≠ c.pattern

/-- Edges outside M are fixed by the deletion phase. -/
def units (M : Word m) (D : Finset (Fin m)) : Formula m :=
  (univ.filter fun e => M e = false).image fun e =>
    ⟨{e}, if e ∈ D then ∅ else {e}⟩

/-- At most four patterns are examined at each vertex. -/
def vertex (G : Graph n m) (M : Word m) (a : Fin n → ℕ) (D : Finset (Fin m))
    (v : Fin n) : Formula m :=
  let S := selectedStar G M v
  let k := (selectedStar G (maskWord D) v \ S).card
  (S.powerset.filter fun T => T.card + k ≠ a v).image fun T => ⟨S, T⟩

def cycles (G : Graph n m) (𝒞 : Cycles m) (M : Word m) (a : Fin n → ℕ)
    (D : Finset (Fin m)) : Formula m :=
  (𝒞.filter fun C => C ⊆ D ∧ (freePart G M a D C).card ≤ 2).image fun C =>
    ⟨freePart G M a D C, freePart G M a D C⟩

def formula (G : Graph n m) (𝒞 : Cycles m) (M : Word m) (a : Fin n → ℕ)
    (D : Finset (Fin m)) : Formula m :=
  units M D ∪ univ.biUnion (vertex G M a D) ∪ cycles G 𝒞 M a D

variable {G : Graph n m} {M X : Word m} {a : Fin n → ℕ}
    {D : Finset (Fin m)} {𝒞 : Cycles m}

theorem binary (small : ∀ v, degree G M v ≤ 2) :
    Binary (formula G 𝒞 M a D) := by
  intro c hc
  rcases mem_union.mp hc with left | right
  · rcases mem_union.mp left with h | h
    · obtain ⟨e, _, rfl⟩ := mem_image.mp h
      by_cases he : e ∈ D <;> simp [he]
    · obtain ⟨v, _, h⟩ := mem_biUnion.mp h
      obtain ⟨S, hS, rfl⟩ := mem_image.mp h
      exact ⟨(card_selectedStar _ _ _).trans_le (small v), mem_powerset.mp (mem_filter.mp hS).1⟩
  · obtain ⟨C, hC, rfl⟩ := mem_image.mp right
    exact ⟨(mem_filter.mp hC).2.2, Finset.Subset.rfl⟩

theorem units_iff : Satisfies (units M D) X ↔ Frozen M D X := by
  constructor
  · intro h e he
    have hc := h _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, he⟩))
    by_cases hd : e ∈ D <;> cases hx : X e <;> simp [hd, hx] at hc ⊢
  · intro h c hc
    obtain ⟨e, he, rfl⟩ := mem_image.mp hc
    have eq := h e (mem_filter.mp he).2
    by_cases hd : e ∈ D <;> simp [eq, hd]

theorem vertex_iff (h : Frozen M D X) (v : Fin n) :
    Satisfies (vertex G M a D v) X ↔ degree G X v = a v := by
  rw [residual_degree h]
  constructor
  · intro sat
    by_contra ne
    have hs := mem_powerset.mpr (filter_subset (fun e => X e = true) (selectedStar G M v))
    exact sat _ (mem_image_of_mem _ (mem_filter.mpr ⟨hs, ne⟩)) rfl
  · intro eq c hc
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hc
    intro same
    dsimp only at same
    exact (mem_filter.mp ht).2 (by rw [← same]; exact eq)

theorem cycles_iff (hs : Short G 𝒞) (keep : Deletion.Allowed D M)
    (small : ∀ v, degree G M v ≤ 2) (h : Frozen M D X) (deg : degree G X = a) :
    Satisfies (cycles G 𝒞 M a D) X ↔ Avoids 𝒞 X := by
  constructor
  · intro sat C hc full
    have sub : C ⊆ D := fun e he => h.allowed keep e (full e he)
    have le := freePart_small_of_contains (hs C hc) keep small h deg full
    refine sat _ (mem_image_of_mem _ (mem_filter.mpr ⟨hc, sub, le⟩)) ?_
    exact filter_eq_self.mpr ((contains_free_iff keep h deg sub).mpr full)
  · intro av c hc
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hc
    obtain ⟨mem, sub, _⟩ := mem_filter.mp hC
    intro eq
    exact av C mem ((contains_free_iff keep h deg sub).mp (filter_eq_self.mp eq))

/-- The formula captures exactly the factors with the prescribed
non-incumbent bits. There is no quantification over completions in its
construction. -/
theorem satisfies_iff (hs : Short G 𝒞) (keep : Deletion.Allowed D M)
    (small : ∀ v, degree G M v ≤ 2) :
    Satisfies (formula G 𝒞 M a D) X ↔ Frozen M D X ∧ Factor G 𝒞 a X := by
  constructor
  · intro sat
    have h : Frozen M D X := units_iff.mp
      (fun c hc => sat c (mem_union_left _ (mem_union_left _ hc)))
    have eq : degree G X = a := by
      funext v
      exact (vertex_iff h v).mp fun c hc =>
        sat c (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨v, mem_univ _, hc⟩)))
    exact ⟨h, (cycles_iff hs keep small h eq).mp
      (fun c hc => sat c (mem_union_right _ hc)), eq⟩
  · rintro ⟨h, av, eq⟩ c hc
    rcases mem_union.mp hc with left | right
    · rcases mem_union.mp left with hu | hv
      · exact units_iff.mpr h c hu
      obtain ⟨v, _, mem⟩ := mem_biUnion.mp hv
      exact (vertex_iff h v).mpr (congrFun eq v) c mem
    · exact (cycles_iff hs keep small h eq).mpr av c right

/-- Only satisfiable formulas of width at most two need to be solved. -/
def SolverSpec (solver : Formula m → Vector Bool m) : Prop :=
  ∀ P, Binary P → (∃ X, Satisfies P X) → Satisfies P (Recovery.asWord (solver P))

def finish (G : Graph n m) (𝒞 : Cycles m) (solver : Formula m → Vector Bool m) :
    Recovery.Residual n m := fun M a D => solver (formula G 𝒞 M a D)

theorem finish_correct {b : Fin n → ℕ} (hs : Short G 𝒞) (hb : ∀ v, b v ≤ 2)
    {solver : Formula m → Vector Bool m} (correct : SolverSpec solver) :
    Recovery.CorrectResidual G 𝒞 b (finish G 𝒞 solver) := by
  intro M a le hm _ D pruned
  have small : ∀ v, degree G M v ≤ 2 := fun v => (hm.2 v).trans ((le v).trans (hb v))
  obtain ⟨keep, ⟨N, f, allowed⟩, forced⟩ := pruned
  have iffX := satisfies_iff (X := N) (a := a) hs keep small
  have sat := iffX.mpr ⟨forced N f allowed, f⟩
  have sol := correct _ (binary small) ⟨N, sat⟩
  obtain ⟨frozen, factor⟩ := (satisfies_iff hs keep small).mp sol
  exact ⟨factor, frozen.allowed keep⟩

end FourRestricted.TwoSAT
