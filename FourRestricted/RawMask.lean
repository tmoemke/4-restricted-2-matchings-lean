-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Raw
public import FourRestricted.Mask
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! Transform a masked query into a shorter edge list. Deleting positions
from the endpoints, incidence vectors and incumbent in the same order
implements the pullback of a graph along its list of surviving edges. -/
namespace FourRestricted.Raw
open TriangleFree

variable {α : Type} {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {cs : Family}
    {M : Word m} {b : Fin n → ℕ} {D : Finset (Fin m)}

theorem range_fin (m : ℕ) : List.range m = (List.finRange m).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i h k
  simp

theorem at_ofFn (f : Fin m → α) (i : Fin m) (a : α) : (List.ofFn f).getD i.val a = f i := by
  simp [List.getD_eq_getElem?_getD]

def thin (a : α) (p : List α × List Bool) : List α :=
  ((List.range p.2.length).filter fun i => p.2.getD i false).map fun i => p.1.getD i a

theorem thin_eq (a : α) (f : Fin m → α) (D : Finset (Fin m)) :
    thin a (List.ofFn f, bits D) = List.ofFn (f ∘ Mask.edge D) := by
  have eq : List.ofFn (f ∘ Mask.edge D) = (Mask.indices D).map f := by
    rw [← List.map_ofFn]
    exact congrArg (List.map f) (List.ofFn_get _)
  rw [eq]
  simp only [thin, bits, List.length_ofFn, range_fin m, List.filter_map, List.map_map,
    Function.comp_def, at_ofFn]
  rfl

def kept (p : List Bool × List Bool) : Bool :=
  (List.range p.2.length).all fun i => !(p.1.getD i false) || p.2.getD i false

theorem kept_iff (C D : Finset (Fin m)) : kept (bits C, bits D) = true ↔ C ⊆ D := by
  simp only [kept, bits, List.length_ofFn, range_fin m, List.all_map, List.all_eq_true,
    List.mem_finRange, true_implies, Function.comp_def, at_ofFn]
  simp [Finset.subset_iff, or_iff_not_imp_left]

def trim (x : Trial) : Near :=
  let d := x.2
  let cs := (x.1.1.2.1.filter fun c => kept (c,d)).map fun c => thin false (c,d)
  ((thin (0,0) (x.1.1.1,d), cs, x.1.1.2.2), thin false (x.1.2,d))

theorem trim_spec (hr : Represents 𝒞 cs) (G : Graph n m) (b : Fin n → ℕ)
    (M : Word m) (D : Finset (Fin m)) :
    ∃ ys, Represents (Mask.cycles D 𝒞) ys ∧
      trim (trial G cs b M D) = near (Mask.graph D G) ys b (Mask.pull D M) := by
  let ys := (cs.filter fun c => kept (c, bits D)).map fun c => thin false (c, bits D)
  have cut (C : Finset (Fin m)) : thin false (bits C, bits D) = bits (Mask.pre D C) := by
    change thin false (List.ofFn (fun e => decide (e ∈ C)), bits D) = _
    rw [thin_eq]
    simp [bits, Function.comp_def]
  refine ⟨ys, ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hc, hd⟩ := List.mem_filter.mp hc
    obtain ⟨C, hC, rfl⟩ := hr.1 c hc
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨hC, (kept_iff C D).mp hd⟩), cut C⟩
  · intro Y hY
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨hc, sub⟩ := Finset.mem_filter.mp hC
    exact List.mem_map.mpr ⟨bits C, List.mem_filter.mpr ⟨hr.2 C hc,
      (kept_iff C D).mpr sub⟩, cut C⟩
  · simp only [trim, trial, near, input, edges, thin_eq]
    rfl

end FourRestricted.Raw
