-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! # Maximum matchings and prescribed factors without selected short cycles

The vertices and edges are numbered from zero. The endpoints of each
edge are in increasing order and no two edge indices have the same pair.
A forbidden cycle is specified by its edges. It need not be induced.
-/
namespace FourRestrictedPublication
variable {n m : ℕ} (e : Fin m → Fin n × Fin n)

/-- An edge set, encoded by one selection bit per edge. -/
abbrev Word (m : ℕ) := Fin m → Bool

/-- The edges ab, ac, bc for three vertices a < b < c. -/
def Triangle (S : Finset (Fin m)) : Prop :=
  ∃ i j k, ((e i).1 = (e j).1 ∧ (e i).2 = (e k).1 ∧ (e j).2 = (e k).2) ∧
    S = {i, j, k}

/-- The undirected edge i has endpoints u and v. -/
def Joins (i : Fin m) (u v : Fin n) : Prop := e i = (u, v) ∨ e i = (v, u)

/-- Four distinct vertices in cyclic order, with all four connecting edges. -/
def Square (S : Finset (Fin m)) : Prop :=
  ∃ (a b c d : Fin n) (i j k l : Fin m),
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    Joins e i a b ∧ Joins e j b c ∧ Joins e k c d ∧ Joins e l d a ∧
    S = {i, j, k, l}

/-- All squares, together with all triangles if the second flag is set.
This set specifies the answer. It is absent from the generated-mode input. -/
noncomputable def forbidden (triangles : Bool) : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.powerset.filter fun S =>
    (triangles = true ∧ Triangle e S) ∨ Square e S

/-- The number of selected edges. -/
def size (M : Word m) : ℕ := ∑ i, if M i then 1 else 0

/-- The number of selected edges incident with v. -/
def degree (M : Word m) (v : Fin n) : ℕ :=
  ∑ i, if M i then
    (if (e i).1 = v then 1 else 0) + (if (e i).2 = v then 1 else 0)
  else 0

variable (F : Finset (Finset (Fin m))) (b : Fin n → ℕ)

/-- No member of F is contained in the selected edge set. -/
def Avoids (M : Word m) : Prop := ∀ S ∈ F, ¬ (∀ i ∈ S, M i = true)

/-- An admissible simple b-matching. The inequality is pointwise. -/
def Matching (M : Word m) : Prop := Avoids F M ∧ degree e M ≤ b

/-- An admissible b-factor attains every prescribed degree. -/
def Factor (M : Word m) : Prop := Avoids F M ∧ degree e M = b

/-- The output gives a maximum-cardinality matching. Its initial bit
reports factor existence. On success the matching itself is a factor. -/
def Answer (out : List Bool) : Prop :=
  ∃ M, (Matching e F b M ∧ ∀ N, Matching e F b N → size N ≤ size M) ∧
    ((out = true :: List.ofFn M ∧ Factor e F b M) ∨
     (out = false :: List.ofFn M ∧ ¬∃ N, Factor e F b N))

/-- Prefix each bit by 1 and end the word with 0. -/
def frame (w : List Bool) : List Bool := w.flatMap (fun x => [true,x]) ++ [false]

/-- The natural number x is represented by x ones. -/
def unary (x : ℕ) : List Bool := List.replicate x true

/-- Two flags followed by endpoint pairs, forbidden incidence vectors,
and the n capacities. Each list item and each nonfinal field is framed.
The first flag requests generation of cycles. In this mode L is empty
and the second flag controls whether triangles are also forbidden. -/
def input (generate triangles : Bool) (L : List (Finset (Fin m))) : List Bool :=
  let edges := List.ofFn fun i => ((e i).1.val, (e i).2.val)
  let cycles := L.map fun S => List.ofFn fun i => decide (i ∈ S)
  frame [generate] ++ (frame [triangles] ++
    (frame (edges.flatMap fun p => frame (frame (unary p.1) ++ unary p.2)) ++
      (frame (cycles.flatMap fun w => frame (w.flatMap fun x => frame [x])) ++
        (List.ofFn b).flatMap fun x => frame (unary x))))

/-- One deterministic finite multitape machine runs in polynomial time
and space on every bit string. For valid inputs it solves both problems.
Graph-size bounds apply to every ordering without duplicates and to both
generated families. With all capacities two, these give the square-free
and 4-restricted 2-matching and 2-factor problems. -/
theorem polynomial_time :
    ∃ (f : List Bool → List Bool) (k C D : ℕ) (Q : Type) (_ : Finite Q)
      (tm : Turing.MultiTapeTM k Bool Q),
      (∀ s : List Bool, tm.ComputesTidilyInTimeAndSpace s (f s)
        (C * (s.length + 1)^D) (C * (s.length + 1)^D)) ∧
      ∀ {n m : ℕ} (e : Fin m → Fin n × Fin n) (b : Fin n → ℕ),
        (∀ i, (e i).1 < (e i).2) → Function.Injective e → (∀ v, b v ≤ 2) →
        (∀ L : List (Finset (Fin m)), (∀ S ∈ L, Triangle e S ∨ Square e S) →
          let s := input e b false false L
          Answer e L.toFinset b (f s) ∧
          (L.Nodup → tm.ComputesTidilyInTimeAndSpace s (f s)
            (C * (n + m + 1)^D) (C * (n + m + 1)^D))) ∧
        (∀ t : Bool,
          let s := input e b true t []
          Answer e (forbidden e t) b (f s) ∧
          tm.ComputesTidilyInTimeAndSpace s (f s)
            (C * (n + m + 1)^D) (C * (n + m + 1)^D)) := by
  obtain ⟨k,C,D,Q,hQ,tm,raw,bound⟩ := FourRestricted.machine_bounds
  refine ⟨FourRestricted.machine,k,C,D,Q,hQ,tm,raw,?_⟩
  intro n m e b ordered simple hb
  let G : TriangleFree.Graph n m := ⟨e,ordered,simple⟩
  constructor
  · intro L short
    have hs : FourRestricted.Short G L.toFinset :=
      fun S hS => short S (List.mem_toFinset.mp hS)
    have rep : FourRestricted.Raw.Represents L.toFinset (L.map FourRestricted.Raw.bits) := by
      constructor
      · intro w hw
        obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hw
        exact ⟨S,List.mem_toFinset.mpr hS,rfl⟩
      · exact fun S hS => List.mem_map.mpr ⟨S,List.mem_toFinset.mp hS,rfl⟩
    have wire : input e b false false L =
        FourRestricted.Raw.explicitInput G (L.map FourRestricted.Raw.bits) b := by rfl
    dsimp only
    rw [wire]
    exact ⟨FourRestricted.machine_correct.1 G _ _ b rep hs hb,
      fun h => bound _ _ (FourRestricted.Raw.list_length_bound L h hs hb)⟩
  · intro t
    have equal : forbidden e t = FourRestricted.enumerate G t := by
      classical
      ext S
      rw [forbidden, Finset.mem_filter, FourRestricted.mem_enumerate]
      exact and_iff_right (Finset.mem_powerset.mpr (Finset.subset_univ S))
    have wire : input e b true t [] = FourRestricted.Raw.generatedInput G t b := by rfl
    dsimp only
    rw [equal, wire]
    exact ⟨FourRestricted.machine_correct.2 G t b hb,
      bound _ _ (FourRestricted.Raw.generated_length G t hb)⟩

end FourRestrictedPublication
