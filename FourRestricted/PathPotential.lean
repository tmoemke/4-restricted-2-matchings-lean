-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.PathBasic

@[expose] public section

namespace FourRestricted.Path
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M O : Word m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {u v w a : Fin n} {e f g i j : Fin m}


private theorem common_star_sub (O M : Word m) (G : Graph n m) (x : Fin n) :
    selectedStar G (common O M) x ⊆ selectedStar G M x := by
  intro k hk
  obtain ⟨sel, inc⟩ := mem_selectedStar.mp hk
  exact mem_selectedStar.mpr ⟨(Bool.and_eq_true _ _).mp sel |>.2, inc⟩

theorem common_degree_le (O M : Word m) (G : Graph n m) (x : Fin n) :
    degree G (common O M) x ≤ degree G M x := by
  rw [← card_selectedStar, ← card_selectedStar]
  exact card_le_card (common_star_sub O M G x)

theorem common_degree_lt (hj : Joins G j a w) (mj : M j = true)
    (oj : O j = false) : degree G (common O M) w < degree G M w := by
  rw [← card_selectedStar, ← card_selectedStar]
  apply card_lt_card
  refine ⟨common_star_sub O M G w, fun sub => ?_⟩
  have eq := (mem_selectedStar.mp (sub (star hj.symm mj))).1
  simp [common, oj] at eq

theorem common_degree_pos (hi : Joins G i u a) (mi : M i = true)
    (oi : O i = true) : 0 < degree G (common O M) u := by
  rw [← card_selectedStar]
  exact card_pos.mpr ⟨i, star hi (by simp [common, mi, oi])⟩

private theorem common_gain (oe : O e = true) (og : O g = false) :
    common O (swap M e g) = add (common O M) e := by
  have ne := different og oe
  funext k
  by_cases he : k = e
  · subst k
    simp [common, ne.symm, oe]
  by_cases hg : k = g
  · subst k
    simp [common, ne, og]
  simp [common, he, hg]

private theorem common_replace (oe : O e = true) (og : O g = true) (ne : e ≠ g) :
    common O (swap M e g) = swap (common O M) e g := by
  funext k
  by_cases he : k = e
  · subst k
    simp [common, ne, oe]
  by_cases hg : k = g
  · subst k
    simp [common, og]
  simp [common, he, hg]

/-- Exchanging a non-common edge for a common one strictly improves the
first summand of the potential and never decreases the second. -/
theorem gain_potential (edge : Joins G e u v) (me : M e = false)
    (oe : O e = true) (og : O g = false) :
    potential G O M < potential G O (swap M e g) := by
  have old : common O M e = false := by simp [common, me]
  unfold potential
  rw [common_gain (M := M) oe og, add_size old]
  have inc : doubled G (common O M) ⊆ doubled G (add (common O M) e) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [add_degree old edge]
    have := (mem_filter.mp hx).2
    omega
  have := card_le_card inc
  omega

/-- A common edge may have to be deleted to open a square. Transferring
its incidence from w to u grows the set of vertices of common degree two. -/
theorem transfer_potential (edge : Joins G e u v) (del : Joins G g w v)
    (me : M e = false) (mg : M g = true) (oe : O e = true) (og : O g = true)
    (du : degree G (common O M) u = 1) (dw : degree G (common O M) w < 2) :
    potential G O M < potential G O (swap M e g) := by
  have old : common O M e = false := by simp [common, me]
  have new : common O M g = true := by simp [common, mg, og]
  have uw : u ≠ w := fun eq =>
    different me mg (eq_edge edge (eq.symm ▸ del : Joins G g u v))
  unfold potential
  rw [common_replace oe og (different me mg), swap_size old new]
  apply Nat.add_lt_add_left
  apply card_lt_card
  constructor
  · intro x hx
    have d := (mem_filter.mp hx).2
    have ne : x ≠ w := fun h => (h ▸ d : 2 ≤ degree G (common O M) w).not_gt dw
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hx' := swap_degree old new edge del x
    rw [ite_eq_right ne] at hx'
    omega
  · intro sub
    have hu : u ∈ doubled G (swap (common O M) e g) := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hx := swap_degree old new edge del u
      rw [ite_eq_right uw, ite_eq_left rfl] at hx
      omega
    exact (by omega : ¬ 2 ≤ degree G (common O M) u) (mem_filter.mp (sub hu)).2

end FourRestricted.Path
