-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.TwoSAT

@[expose] public section

/-! Disjoining two formulas by combining forbidden patterns. A word
violates the disjunction exactly when it realizes a forbidden pattern
from each formula. Only compatible pairs can occur in the same word. -/
namespace FourRestricted.TwoSAT
open TriangleFree Finset

variable {m : ℕ} {U V : Formula m} {X : Word m}

/-- Restricting the union to either scope must recover the corresponding
pattern. This also removes clauses whose patterns exceed their scopes. -/
abbrev Compatible (a b : Clause m) : Prop :=
  (a.pattern ∪ b.pattern) ∩ a.scope = a.pattern ∧
  (a.pattern ∪ b.pattern) ∩ b.scope = b.pattern

/-- Each pair of clauses contributes at most one forbidden pattern. -/
def merge (U V : Formula m) : Formula m :=
  U.biUnion fun a => (V.filter (Compatible a)).image fun b =>
    ⟨a.scope ∪ b.scope, a.pattern ∪ b.pattern⟩

theorem card_merge_le (U V : Formula m) : (merge U V).card ≤ U.card * V.card := by
  unfold merge
  refine card_biUnion_le_card_mul _ _ _ (fun a _ => ?_)
  exact card_image_le.trans (card_filter_le _ _)

theorem mem_merge {c : Clause m} (h : c ∈ merge U V) :
    ∃ a ∈ U, ∃ b ∈ V, c.scope = a.scope ∪ b.scope ∧ c.pattern = a.pattern ∪ b.pattern := by
  obtain ⟨a, ha, h⟩ := mem_biUnion.mp h
  obtain ⟨b, hb, rfl⟩ := mem_image.mp h
  exact ⟨a, ha, b, (mem_filter.mp hb).1, rfl, rfl⟩

private theorem restrict_pattern {A B : Finset (Fin m)} (h : A ⊆ B) (X : Word m) :
    (B.filter fun i => X i = true) ∩ A = (A.filter fun i => X i = true) := by
  ext i
  simp only [mem_inter, mem_filter]
  exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨h hx.1, hx.2⟩, hx.1⟩⟩

private theorem realize_pair (a b : Clause m) (X : Word m) :
    ((a.scope.filter fun i => X i = true) = a.pattern ∧
      (b.scope.filter fun i => X i = true) = b.pattern) ↔
    (Compatible a b ∧
      ((a.scope ∪ b.scope).filter fun i => X i = true) = a.pattern ∪ b.pattern) := by
  have ha := restrict_pattern (subset_union_left (s₁ := a.scope) (s₂ := b.scope)) X
  have hb := restrict_pattern (subset_union_right (s₁ := a.scope) (s₂ := b.scope)) X
  constructor
  · rintro ⟨h₁, h₂⟩
    have h : ((a.scope ∪ b.scope).filter fun i => X i = true) = a.pattern ∪ b.pattern := by
      rw [filter_union, h₁, h₂]
    rw [h, h₁] at ha
    rw [h, h₂] at hb
    exact ⟨⟨ha, hb⟩, h⟩
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    rw [h, h₁] at ha
    rw [h, h₂] at hb
    exact ⟨ha.symm, hb.symm⟩

theorem merge_iff : Satisfies (merge U V) X ↔ Satisfies U X ∨ Satisfies V X := by
  constructor
  · intro sat
    by_contra! h
    obtain ⟨hu, hv⟩ := h
    unfold Satisfies at hu hv
    push Not at hu hv
    obtain ⟨a, ha, h₁⟩ := hu
    obtain ⟨b, hb, h₂⟩ := hv
    obtain ⟨hc, eq⟩ := (realize_pair a b X).mp ⟨h₁, h₂⟩
    exact sat _ (mem_biUnion.mpr ⟨a, ha,
      mem_image_of_mem _ (mem_filter.mpr ⟨hb, hc⟩)⟩) eq
  · intro sat c hc eq
    obtain ⟨a, ha, h⟩ := mem_biUnion.mp hc
    obtain ⟨b, hb, rfl⟩ := mem_image.mp h
    obtain ⟨hV, comp⟩ := mem_filter.mp hb
    obtain ⟨h₁, h₂⟩ := (realize_pair a b X).mpr ⟨comp, eq⟩
    exact sat.elim (fun hu => hu a ha h₁) (fun hv => hv b hV h₂)

end FourRestricted.TwoSAT
