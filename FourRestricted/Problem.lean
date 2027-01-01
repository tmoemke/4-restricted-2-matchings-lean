-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Graph
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
The graph has numbered vertices and edges. The endpoints of every edge
are strictly ordered, and different numbers represent different edges.
A word selects an edge exactly when its bit is true. Forbidden cycles are
specified by their edge sets, so chords in the input graph are immaterial.
-/
namespace FourRestricted
open TriangleFree

variable {n m : ℕ}

abbrev Cycles (m : ℕ) := Finset (Finset (Fin m))

def Joins (G : Graph n m) (e : Fin m) (u v : Fin n) : Prop :=
  G.edge e = (u, v) ∨ G.edge e = (v, u)

def IsTriangle (G : Graph n m) (C : Finset (Fin m)) : Prop :=
  ∃ i j k, G.Triangle i j k ∧ C = {i, j, k}

def IsSquare (G : Graph n m) (C : Finset (Fin m)) : Prop :=
  ∃ (a b c d : Fin n) (i j k l : Fin m),
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    Joins G i a b ∧ Joins G j b c ∧ Joins G k c d ∧ Joins G l d a ∧
    C = {i, j, k, l}

def Short (G : Graph n m) (𝒞 : Cycles m) : Prop :=
  ∀ C ∈ 𝒞, IsTriangle G C ∨ IsSquare G C

/-- All short cycles, for the special case of the 4-restricted problem.
This finite set is a specification. The algorithm takes a prescribed family. -/
noncomputable def allShort (G : Graph n m) : Cycles m := by
  classical
  exact Finset.univ.powerset.filter fun C => IsTriangle G C ∨ IsSquare G C

@[simp] theorem mem_allShort (G : Graph n m) (C : Finset (Fin m)) :
    C ∈ allShort G ↔ IsTriangle G C ∨ IsSquare G C := by
  classical
  simp [allShort]

theorem short_allShort (G : Graph n m) : Short G (allShort G) :=
  fun C h => (mem_allShort G C).mp h

def Contains (M : Word m) (C : Finset (Fin m)) : Prop :=
  ∀ e ∈ C, M e = true

def Avoids (𝒞 : Cycles m) (M : Word m) : Prop :=
  ∀ C ∈ 𝒞, ¬ Contains M C

def size (M : Word m) : ℕ := ∑ e, if M e then 1 else 0

def degree (G : Graph n m) (M : Word m) (v : Fin n) : ℕ :=
  ∑ e, if M e then
    (if (G.edge e).1 = v then 1 else 0) + (if (G.edge e).2 = v then 1 else 0)
  else 0

def Matching (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m) : Prop :=
  Avoids 𝒞 M ∧ degree G M ≤ b

def Factor (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m) : Prop :=
  Avoids 𝒞 M ∧ degree G M = b

def Maximum (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m) : Prop :=
  Matching G 𝒞 b M ∧ ∀ N, Matching G 𝒞 b N → size N ≤ size M

def FourRestrictedMatching (G : Graph n m) (M : Word m) : Prop :=
  Matching G (allShort G) (fun _ => 2) M

variable {G : Graph n m} {𝒞 ℱ : Cycles m} {b : Fin n → ℕ} {M N : Word m}

theorem Short.mono (h : Short G 𝒞) (sub : ℱ ⊆ 𝒞) : Short G ℱ :=
  fun C hC => h C (sub hC)

theorem Avoids.mono (h : Avoids 𝒞 M) (sub : ℱ ⊆ 𝒞) : Avoids ℱ M :=
  fun C hC => h C (sub hC)

theorem Short.empty_matching (h : Short G 𝒞) (b : Fin n → ℕ) :
    Matching G 𝒞 b Graph.emptyWord := by
  constructor
  · intro C hC bad
    rcases h C hC with ⟨i, j, k, _, rfl⟩ | ⟨a, b', c, d, i, j, k, l, _, _, _, _, _, _, _, _, _, _, rfl⟩
    · exact Bool.false_ne_true (bad i (by simp))
    · exact Bool.false_ne_true (bad i (by simp))
  · intro v
    simp [degree, Graph.emptyWord]

theorem Factor.matching (h : Factor G 𝒞 b M) : Matching G 𝒞 b M :=
  ⟨h.1, h.2.le⟩

/-- Agreement with the rational degree in the weighted triangle-free proof. -/
theorem degree_cast (G : Graph n m) (M : Word m) (v : Fin n) :
    (degree G M v : ℚ) = G.degree M v := by
  unfold degree Graph.degree value
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have ne := (G.ordered e).ne
  by_cases a : (G.edge e).1 = v
  · have b' : (G.edge e).2 ≠ v := fun h => ne (a.trans h.symm)
    cases M e <;> simp [a, b', Graph.incidence, bit]
  · cases M e <;> simp [a, Graph.incidence, bit]

theorem handshaking (G : Graph n m) (M : Word m) :
    (∑ v, degree G M v) = 2 * size M := by
  unfold degree size
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases M e <;> simp [Finset.sum_add_distrib]

theorem Matching.degree_sum_le (h : Matching G 𝒞 b M) :
    2 * size M ≤ ∑ v, b v := by
  rw [← handshaking G]
  exact Finset.sum_le_sum fun v _ => h.2 v

theorem Matching.size_le (h : Matching G 𝒞 b M) (hb : ∀ v, b v ≤ 2) : size M ≤ n := by
  have upper := h.degree_sum_le.trans (Finset.sum_le_sum (fun v _ => hb v))
  simp at upper
  omega

theorem Matching.factor_iff (h : Matching G 𝒞 b M) :
    Factor G 𝒞 b M ↔ 2 * size M = ∑ v, b v := by
  rw [← handshaking G]
  constructor
  · intro f
    rw [f.2]
  · intro eq
    refine ⟨h.1, funext fun v => le_antisymm (h.2 v) ?_⟩
    by_contra! hlt
    exact (Finset.sum_lt_sum (fun i _ => h.2 i) ⟨v, Finset.mem_univ _, hlt⟩).ne eq

/-- A maximum-cardinality solution decides feasibility for prescribed degrees. -/
theorem Maximum.factor_iff (h : Maximum G 𝒞 b M) :
    (∃ N, Factor G 𝒞 b N) ↔ Factor G 𝒞 b M := by
  refine ⟨?_, fun f => ⟨M, f⟩⟩
  rintro ⟨N, f⟩
  apply h.1.factor_iff.mpr
  refine le_antisymm h.1.degree_sum_le ?_
  rw [← f.matching.factor_iff.mp f]
  exact Nat.mul_le_mul_left 2 (h.2 N f.matching)

/-- The selected word, viewed in the original triangle-free development. -/
theorem FourRestrictedMatching.triangleFree (h : FourRestrictedMatching G M) :
    G.Feasible M := by
  constructor
  · intro v
    rw [← degree_cast]
    exact_mod_cast (show degree G M v ≤ 2 from h.2 v)
  · intro i j k ht hi hj
    have hc : ({i, j, k} : Finset (Fin m)) ∈ allShort G :=
      (mem_allShort _ _).mpr (.inl ⟨i, j, k, ht, rfl⟩)
    cases hk : M k with
    | false => rfl
    | true =>
      apply False.elim
      apply h.1 _ hc
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption

end FourRestricted
