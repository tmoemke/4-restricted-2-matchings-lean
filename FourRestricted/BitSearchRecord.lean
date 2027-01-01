-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSearchLists

@[expose] public section

/-! Local record tests and restriction on lists of bits. -/
namespace FourRestricted.Raw.BitSearch
open TriangleFree Finset

def sees (p : Edges × List Bool × ℕ) : Bool :=
  p.2.1.getD (p.1.getD p.2.2 (0,0)).1 false ||
  p.2.1.getD (p.1.getD p.2.2 (0,0)).2 false

def touches (p : Edges × ℕ × ℕ) : Bool :=
  decide ((p.1.getD p.2.1 (0,0)).1 = p.2.2) ||
  decide ((p.1.getD p.2.1 (0,0)).2 = p.2.2)

def deg (p : Edges × List Bool × ℕ) : ℕ :=
  ((List.range p.1.length).filter fun i => p.2.1.getD i false && touches (p.1,i,p.2.2)).length

def sub (p : List Bool × List Bool) : Bool :=
  (List.range p.1.length).all fun i => !(p.1.getD i false) || p.2.getD i false

def avoids (p : Family × List Bool) : Bool :=
  p.1.all fun c => !(sub (c,p.2))

def total (d : List ℕ) : ℤ := (d.map fun (v : ℕ) => (v : ℤ)).sum

def meets (p : Input × Obs × ℕ) : ℕ :=
  deg (p.1.1,p.2.1.1,p.2.2) + p.2.1.2.getD p.2.2 0

def legal (p : Input × List Bool × Obs) : Bool :=
  ((List.range p.1.1.length).all fun e => !(p.2.2.1.getD e false) || sees (p.1.1,p.2.1,e)) &&
  (((List.range p.1.2.2.length).all fun v => !(p.2.1.getD v false) ||
    decide (meets (p.1,p.2.2,v) = p.1.2.2.getD v 0)) &&
  (((List.range p.1.2.2.length).all fun v =>
    decide (meets (p.1,p.2.2,v) ≤ p.1.2.2.getD v 0)) &&
    (avoids (p.1.2.1,p.2.2.1) &&
      (decide (total p.2.2.2 = 2) || decide (total p.2.2.2 = 0)))))

def restrict (p : Edges × List Bool × Obs) : Obs :=
  ((List.range p.1.length).map fun i =>
    if sees (p.1,p.2.1,i) then p.2.2.1.getD i false else false, p.2.2.2)

def diff (p : ℕ × ℕ) : ℕ := p.1 - p.2

def start (p : Near) : Obs :=
  (p.2, (List.range p.1.2.2.length).map fun i =>
    diff (p.1.2.2.getD i 0, deg (p.1.1,p.2,i)))

variable {n m : ℕ} (G : Graph n m) (b : Fin n → ℕ)
    (U : Finset (Fin n)) (x : Record n m) {cs : Family} {𝒞 : Cycles m}

theorem imp (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> simp

theorem neg (x : Bool) : (!x) = true ↔ ¬x = true := by cases x <;> decide

theorem get_edge (e : Fin m) :
    (edges G).getD e.val (0,0) = ((G.edge e).1.val, (G.edge e).2.val) := get_at _ _ _

theorem sees_iff (e : Fin m) :
    sees (edges G,bits U,e.val) = true ↔ Record.Visible G U e := by
  simp only [sees, get_edge, get_bits, Bool.or_eq_true, decide_eq_true_eq, Record.Visible]

theorem touches_iff (e : Fin m) (v : Fin n) :
    touches (edges G,e.val,v.val) = true ↔ (G.edge e).1 = v ∨ (G.edge e).2 = v := by
  simp only [touches, get_edge, Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj]

@[simp] theorem length_edges : (edges G).length = m := List.length_ofFn

@[simp] theorem length_bits : (bits U).length = n := List.length_ofFn

theorem deg_eq (M : Word m) (v : Fin n) :
    deg (edges G,List.ofFn M,v.val) = degree G M v := by
  simp only [deg, length_edges, count_idx, Bool.and_eq_true, get_at, touches_iff]
  exact card_selectedStar G M v

theorem sub_word (S : Finset (Fin m)) (M : Word m) :
    sub (bits S,List.ofFn M) = true ↔ Contains M S := by
  simp only [sub, length_bits, all_idx, imp, get_bits, get_at, decide_eq_true_eq, Contains]

theorem sub_sets (V : Finset (Fin n)) : sub (bits U,bits V) = true ↔ U ⊆ V := by
  simp only [sub, length_bits, all_idx, imp, get_bits, decide_eq_true_eq, subset_iff]

theorem avoids_iff (hc : Represents 𝒞 cs) (M : Word m) :
    avoids (cs,List.ofFn M) = true ↔ Avoids 𝒞 M := by
  simp only [avoids, List.all_eq_true, neg]
  constructor
  · intro h C hC
    exact mt (sub_word C M).mpr (h _ (hc.2 C hC))
  · intro h c hmem
    obtain ⟨C,hC,rfl⟩ := hc.1 c hmem
    exact mt (sub_word C M).mp (h C hC)

theorem total_eq (z : Fin n → ℕ) :
    total (List.ofFn z) = ((∑ i, z i : ℕ) : ℤ) := by
  simp only [total, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Nat.cast_sum]

theorem meets_eq (cs : Family) (v : Fin n) :
    meets (input G cs b,rep x,v.val) = degree G x.bits v + x.missing v := by
  simp only [meets, input, rep, deg_eq, get_at]

theorem legal_iff (hc : Represents 𝒞 cs) :
    legal (input G cs b,bits U,rep x) = true ↔ x.Legal G 𝒞 b U := by
  simp only [legal, Bool.and_eq_true, meets, input, rep, length_edges, List.length_ofFn,
    all_idx, get_at, get_bits, sees_iff, deg_eq, decide_eq_true_eq, avoids_iff hc,
    total_eq, imp]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a,c,d,e,t⟩
    exact ⟨a,c,d,e,by omega⟩
  · intro h
    have ht := h.total
    exact ⟨h.reported,h.observed,h.bound,h.avoids,by omega⟩

theorem restrict_eq : restrict (edges G,bits U,rep x) = rep (x.restrict G U) := by
  simp only [restrict, rep, length_edges, map_range, sees_iff, get_at, Record.restrict]

theorem start_eq (cs : Family) (M : Word m) :
    start (near G cs b M) = rep (Record.start b G M) := by
  simp only [start, rep, near, input, List.length_ofFn, map_range, diff, get_at, deg_eq, Record.start]

end FourRestricted.Raw.BitSearch
