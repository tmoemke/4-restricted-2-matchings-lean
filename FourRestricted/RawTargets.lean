-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.RawPrune
public import FourRestricted.Obstruction
public import FourRestricted.DegreeExchange

@[expose] public section

/-! The search for a pair of vertices in list form. The target function
ranges over all ordered pairs, allowing the two vertices to coincide. -/
namespace FourRestricted.Raw
open TriangleFree

variable {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {cs : Family}
    {M : Word m} {b : Fin n → ℕ} {test : Near → Bool} {last : Trial → List Bool}

def countAt (p : Near × ℕ) : ℕ :=
  ((List.range p.1.2.length).filter fun i =>
    p.1.2.getD i false && (decide ((p.1.1.1.getD i (0,0)).1 = p.2) ||
      decide ((p.1.1.1.getD i (0,0)).2 = p.2))).length

def deg (x : Near) : List ℕ :=
  (List.range x.1.2.2.length).map fun v => countAt (x,v)

def target (p : Near × ℕ × ℕ) : List ℕ :=
  (List.range p.1.1.2.2.length).map fun v =>
    countAt (p.1, v) + (if decide (v = p.2.1) then 1 else 0) +
      (if decide (v = p.2.2) then 1 else 0)

def fits (p : List ℕ × List ℕ) : Bool :=
  (List.range p.2.length).all fun v => decide (p.1.getD v 0 ≤ p.2.getD v 0)

def replace (p : Near × List ℕ) : Near :=
  ((p.1.1.1, p.1.1.2.1, p.2), p.1.2)

def targets (test : Near → Bool) (x : Near) : List (List ℕ) :=
  let vs := List.range x.1.2.2.length
  (vs.flatMap fun s => vs.map fun t => target (x,s,t)).filter fun a =>
    fits (a,x.1.2.2) && test (replace (x,a))

theorem countAt_eq (G : Graph n m) (cs : Family) (b : Fin n → ℕ)
    (M : Word m) (v : Fin n) : countAt (near G cs b M,v.val) = degree G M v := by
  simp only [countAt, near, input, edges, List.length_ofFn, range_fin m, List.filter_map,
    Function.comp_def, at_ofFn, List.length_map]
  rw [← card_selectedStar, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1
  ext i
  simp [Fin.val_inj]

theorem deg_eq (G : Graph n m) (cs : Family) (b : Fin n → ℕ) (M : Word m) :
    deg (near G cs b M) = List.ofFn (degree G M) := by
  have len : (near G cs b M).1.2.2.length = n := List.length_ofFn
  rw [deg, len, range_fin, List.map_map, List.ofFn_eq_map]
  exact List.map_congr_left fun v _ => countAt_eq G cs b M v

theorem target_eq (G : Graph n m) (cs : Family) (b : Fin n → ℕ)
    (M : Word m) (s t : Fin n) :
    target (near G cs b M,s.val,t.val) = List.ofFn (augment (degree G M) s t) := by
  have len : (near G cs b M).1.2.2.length = n := List.length_ofFn
  simp only [target, len, range_fin n, List.map_map, Function.comp_def, countAt_eq,
    Fin.val_inj, decide_eq_true_eq]
  rw [List.ofFn_eq_map]
  rfl

theorem fits_eq (a b : Fin n → ℕ) : fits (List.ofFn a, List.ofFn b) = true ↔ a ≤ b := by
  simp only [fits, List.length_ofFn, range_fin n, List.all_map, List.all_eq_true,
    List.mem_finRange, true_implies, Function.comp_def, at_ofFn, decide_eq_true_eq]
  rfl

theorem mem_targets (test : Near → Bool) (G : Graph n m) (cs : Family) (b : Fin n → ℕ)
    (M : Word m) (z : List ℕ) :
    z ∈ targets test (near G cs b M) ↔
    ∃ s t : Fin n, let a := augment (degree G M) s t
                  z = List.ofFn a ∧ a ≤ b ∧ test (near G cs a M) = true := by
  have len : (near G cs b M).1.2.2.length = n := List.length_ofFn
  simp only [targets, len, range_fin n, List.flatMap_map, List.map_map, Function.comp_def,
    target_eq, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨s,t,rfl⟩, le, yes⟩
    exact ⟨s,t,rfl,(fits_eq _ _).mp le,yes⟩
  · rintro ⟨s,t,rfl,le,yes⟩
    exact ⟨⟨s,t,rfl⟩,(fits_eq _ _).mpr le,yes⟩

end FourRestricted.Raw
