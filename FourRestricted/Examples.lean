-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Problem

@[expose] public section

/-! Regression examples on a square with the diagonal from 0 to 2. -/
namespace FourRestricted.Examples
open TriangleFree

def chorded : Graph 4 5 where
  edge e := match e.val with
    | 0 => (0, 1)
    | 1 => (1, 2)
    | 2 => (2, 3)
    | 3 => (0, 3)
    | _ => (0, 2)
  ordered := by decide
  simple := by unfold Function.Injective; decide

def rim : Finset (Fin 5) := {0, 1, 2, 3}
def boundary : Word 5 := fun e => decide (e ≠ 4)
def triangle : Word 5 := fun e => decide (e = 0 ∨ e = 1 ∨ e = 4)
def path : Word 5 := fun e => decide (e < 3)

theorem rim_square : IsSquare chorded rim := by
  refine ⟨0, 1, 2, 3, 0, 1, 2, 3, ?_⟩
  unfold Joins
  decide

/-- The diagonal is unused. It does not prevent the selected square from
being a forbidden cycle, despite the degree vector being exactly two. -/
theorem boundary_status :
    Factor chorded ∅ (fun _ => 2) boundary ∧ ¬ FourRestrictedMatching chorded boundary := by
  constructor
  · exact ⟨by simp [Avoids], funext (by decide)⟩
  · intro h
    apply h.1 rim ((mem_allShort _ _).mpr (.inr rim_square))
    unfold Contains
    decide

/-- Forbidding the rim alone allows the triangle through the chord, even
as a factor for the prescribed degrees (2,2,2,0). -/
theorem triangle_status :
    Short chorded {rim} ∧
    Factor chorded {rim} (fun v => if v = 3 then 0 else 2) triangle ∧
    ¬ FourRestrictedMatching chorded triangle := by
  refine ⟨?_, ⟨?_, funext (by decide)⟩, ?_⟩
  · intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact .inr rim_square
  · intro C hC hc
    rw [Finset.mem_singleton.mp hC] at hc
    exact Bool.false_ne_true (hc 2 (by decide))
  · intro h
    have ht : IsTriangle chorded {0, 4, 1} :=
      ⟨0, 4, 1, by unfold Graph.Triangle; decide, rfl⟩
    apply h.1 _ ((mem_allShort _ _).mpr (.inl ht))
    unfold Contains
    decide

private def nextTo (a b : Fin 4) : Prop := a.val + 1 = b.val ∨ b.val + 1 = a.val

private theorem next_of_path : ∀ (e : Fin 5) (a b : Fin 4),
    path e = true → Joins chorded e a b → nextTo a b := by
  unfold Joins nextTo
  decide

private theorem path_matching : FourRestrictedMatching chorded path := by
  refine ⟨?_, ?_⟩
  · intro C hC hc
    rcases (mem_allShort _ _).mp hC with
      ⟨i, j, k, ht, rfl⟩ | ⟨a, b, c, d, i, j, k, l, _, ac, _, _, bd, _, hi, hj, hk, hl, rfl⟩
    · have no_triangle : ∀ i j k, chorded.Triangle i j k →
          path i = true → path j = true → path k = true → False := by
        unfold Graph.Triangle
        decide
      exact no_triangle i j k ht (hc i (by simp)) (hc j (by simp)) (hc k (by simp))
    · have no_square : ∀ a b c d, a ≠ c → b ≠ d →
          nextTo a b → nextTo b c → nextTo c d → nextTo d a → False := by
        unfold nextTo
        decide
      exact no_square a b c d ac bd
        (next_of_path i a b (hc i (by simp)) hi) (next_of_path j b c (hc j (by simp)) hj)
        (next_of_path k c d (hc k (by simp)) hk) (next_of_path l d a (hc l (by simp)) hl)
  · change ∀ v, degree chorded path v ≤ 2
    decide

private theorem no_factor (M : Word 5) (h : Factor chorded (allShort chorded) (fun _ => 2) M) :
    False := by
  have one : degree chorded M 1 = 2 := congrFun h.2 1
  have three : degree chorded M 3 = 2 := congrFun h.2 3
  have edges : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  simp [degree, edges, chorded] at one three
  apply h.1 rim ((mem_allShort _ _).mpr (.inr rim_square))
  simp [Contains, rim]
  have both : ∀ x y : Bool, (if x then 1 else 0) + (if y then 1 else 0) = 2 →
      x = true ∧ y = true := by decide
  exact ⟨(both _ _ one).1, (both _ _ one).2, both _ _ three⟩

/-- Deleting the closing edge gives an optimum of cardinality three.
A fourth edge would force both incident edges at each of 1 and 3. -/
theorem path_maximum :
    Maximum chorded (allShort chorded) (fun _ => 2) path ∧ size path = 3 := by
  have hp : size path = 3 := by decide
  refine ⟨⟨path_matching, ?_⟩, hp⟩
  intro M h
  have small := h.size_le (fun _ => le_rfl)
  have ne : size M ≠ 4 := by
    intro eq
    exact no_factor M (h.factor_iff.mpr (by simp [eq]))
  omega

end FourRestricted.Examples
