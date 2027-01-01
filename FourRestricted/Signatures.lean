-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Jump

@[expose] public section

/-!
Signatures in a minimal obstruction. We prescribe the degrees outside a
list of distinct vertices, then retain only the degrees on the list.
The short exchange arguments below are independent of how the signatures
are realized. The witnesses and the exclusions by completion are the
graph-theoretic inputs.
-/
namespace FourRestricted

universe u v
variable {V : Type u} {ι : Type v}

/-- Signatures on the vertices enumerated by `f`, with all other degrees fixed to `b`. -/
def signatures (J : (V → Nat) → Prop) (f : ι → V) (b : V → Nat) (x : ι → Nat) : Prop :=
  ∃ X, J X ∧ (∀ w, (∀ i, f i ≠ w) → X w = b w) ∧ X ∘ f = x

section Projection
variable [DecidableEq V] [DecidableEq ι] {f : ι → V}

private theorem advance_comp (hf : Function.Injective f) (X Y : V → Nat) (i : ι) :
    advance X Y (f i) ∘ f = advance (X ∘ f) (Y ∘ f) i := by
  funext k
  simp only [Function.comp_apply, advance, hf.eq_iff]

/-- Simultaneous exchange survives both prescribing and projecting the other degrees.
The second step must be on the list because the witnesses agree off it. -/
theorem JumpExchange.project {J : (V → Nat) → Prop} (hJ : JumpExchange J)
    (hf : Function.Injective f) (b : V → Nat) : JumpExchange (signatures J f b) := by
  intro x y hx hy i hi
  obtain ⟨X, hX, hXb, rfl⟩ := hx
  obtain ⟨Y, hY, hYb, rfl⟩ := hy
  obtain ⟨w, hw, hX', hY'⟩ := hJ hX hY (f i) hi
  have inside : ∃ j, f j = w := by
    apply Classical.byContradiction
    intro hn
    have out : ∀ k, f k ≠ w := fun k e => hn ⟨k, e⟩
    apply hw
    have ne := Ne.symm (out i)
    simp only [advance, ne, ite_false, hXb w out, hYb w out]
  obtain ⟨j, rfl⟩ := inside
  refine ⟨j, ?_, ⟨_, hX', ?_, ?_⟩, ⟨_, hY', ?_, ?_⟩⟩
  · rw [← advance_comp hf]
    exact hw
  · intro z hz
    simp only [advance, Ne.symm (hz i), Ne.symm (hz j), ite_false, hXb z hz]
  · rw [advance_comp hf, advance_comp hf]
  · intro z hz
    simp only [advance, Ne.symm (hz i), Ne.symm (hz j), ite_false, hYb z hz]
  · rw [advance_comp hf, advance_comp hf]

end Projection

namespace Signature

def two (a b : Nat) (i : Fin 2) : Nat := if i = 0 then a else b

def three (a b c : Nat) (i : Fin 3) : Nat :=
  if i = 0 then a else if i = 1 then b else c

def four (a b c d : Nat) (i : Fin 4) : Nat :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private theorem readout {S : (ι → Nat) → Prop} {x y : ι → Nat}
    (h : S x) (eq : ∀ i, x i = y i) : S y :=
  (funext eq) ▸ h

/-- Two triangles sharing an edge, or two squares with five vertices and
just one shared edge. The first step is negative at the second vertex. -/
theorem two_private {S : (Fin 2 → Nat) → Prop} (ex : JumpExchange S)
    (h02 : S (two 0 2)) (h20 : S (two 2 0)) :
    S (two 1 1) ∨ S (two 0 0) := by
  obtain ⟨j, _, hx, _⟩ := ex h02 h20 1 (by decide)
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
  · exact .inl (readout hx (by decide))
  · exact .inr (readout hx (by decide))

/-- A triangle and a square sharing an edge on five vertices.
Repeating the first step produces the all-zero signature on the other side. -/
theorem triangle_square_five {S : (Fin 3 → Nat) → Prop} (ex : JumpExchange S)
    (h022 : S (three 0 2 2)) (h200 : S (three 2 0 0)) :
    S (three 0 0 0) ∨ S (three 1 1 2) ∨ S (three 1 2 1) := by
  obtain ⟨j, _, hx, hy⟩ := ex h022 h200 0 (by decide)
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
  · exact .inl (readout hy (by decide))
  · exact .inr (.inl (readout hx (by decide)))
  · exact .inr (.inr (readout hx (by decide)))

private theorem cases_four (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  revert j
  decide

/-- Two squares sharing an edge on six vertices. Among the nine signatures
excluded by completion at least one must occur. The only possible second
steps after the initial positive step are at the four listed coordinates.
Two choices need a further exchange, starting from 0200 and 1021 respectively. -/
theorem squares_six {S : (Fin 4 → Nat) → Prop} (ex : JumpExchange S)
    (h0022 : S (four 0 0 2 2)) (h2200 : S (four 2 2 0 0))
    (h0000 : ¬ S (four 0 0 0 0)) (h1122 : ¬ S (four 1 1 2 2))
    (h1012 : ¬ S (four 1 0 1 2)) (h0110 : ¬ S (four 0 1 1 0))
    (h0121 : ¬ S (four 0 1 2 1)) (h1210 : ¬ S (four 1 2 1 0))
    (h1001 : ¬ S (four 1 0 0 1)) (h2211 : ¬ S (four 2 2 1 1))
    (h1111 : ¬ S (four 1 1 1 1)) : False := by
  obtain ⟨j, _, hx, hy⟩ := ex h0022 h2200 0 (by decide)
  rcases cases_four j with rfl | rfl | rfl | rfl
  · have h0200 : S (four 0 2 0 0) := readout hy (by decide)
    obtain ⟨k, hk, hu, hv⟩ := ex h0200 h0022 1 (by decide)
    rcases cases_four k with rfl | rfl | rfl | rfl
    · exact hk (by decide)
    · exact h0000 (readout hu (by decide))
    · exact h0110 (readout hu (by decide))
    · exact h0121 (readout hv (by decide))
  · exact h1122 (readout hx (by decide))
  · exact h1012 (readout hx (by decide))
  · have h1021 : S (four 1 0 2 1) := readout hx (by decide)
    obtain ⟨k, _, hu, hv⟩ := ex h1021 h2200 2 (by decide)
    rcases cases_four k with rfl | rfl | rfl | rfl
    · exact h1210 (readout hv (by decide))
    · exact h1111 (readout hu (by decide))
    · exact h1001 (readout hu (by decide))
    · exact h2211 (readout hv (by decide))

end Signature
end FourRestricted
