-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.PathClosure

@[expose] public section

namespace FourRestricted.Path
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M O : Word m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {u v w a : Fin n} {e f g i j : Fin m}

variable {C D : Finset (Fin m)} {v' : Fin n} {g' : Fin m}

/-- If two length-three return paths have the same first two edges,
their final edges also agree. -/
private theorem last_eq (s : Stem G M u a w i j) (small : degree G M w ≤ 2)
    (va : v ≠ a) (vg : Joins G g w v) (mg : M g = true)
    (va' : v' ≠ a) (vg' : Joins G g' w v') (mg' : M g' = true) : g = g' :=
  other_eq (star s.second.symm s.inSecond) (star vg mg) (star vg' mg')
    (s.second.symm.ne_of_ne vg va.symm) (s.second.symm.ne_of_ne vg' va'.symm) small

theorem Tail.predecessor (s : Stem G M u a w i j) (t : Tail G M e v a w i j g C) :
    M g = true ∧ g ∈ C ∧ ∃ x, Joins G g x v := by
  cases t with
  | triangle eq =>
    subst v
    exact ⟨s.inSecond, by simp, a, s.second⟩
  | square _ h sel => exact ⟨sel, by simp, w, h⟩

private theorem same_last (s : Stem G M u a w i j) (small : degree G M w ≤ 2)
    (t : Tail G M e v a w i j g C) (t' : Tail G M e v a w i j g' D) : g = g' := by
  cases t with
  | triangle eq =>
    cases t' with
    | triangle => rfl
    | square _ h _ => exact ((distinct h) eq.symm).elim
  | square va h sel =>
    cases t' with
    | triangle eq => exact ((distinct h) eq.symm).elim
    | square va' h' sel' => exact last_eq s small va h sel va' h' sel'

theorem newly_closed (avoid : Avoids 𝒞 M) (hs : Short G 𝒞) (edge : Joins G e u v)
    (hC : C ∈ 𝒞) (sel : Contains (add M e) C) : Closed G M e u v C := by
  refine closed_of_contains (hs C hC) edge ?_ sel
  by_contra miss
  apply avoid C hC
  intro k hk
  have ne : k ≠ e := fun eq => miss (eq ▸ hk)
  exact (add_of_ne ne).symm.trans (sel k hk)

/-- Any new forbidden cycle must use the same predecessor of v. Removing it
therefore suffices, even if v had two old edges. -/
theorem break_cycle (avoid : Avoids 𝒞 M) (hs : Short G 𝒞)
    (low : degree G M u ≤ 1) (bound : ∀ x, degree G M x ≤ 2)
    (edge : Joins G e u v) (s : Stem G M u a w i j) (t : Tail G M e v a w i j g C) :
    Avoids 𝒞 (swap M e g) := by
  intro D hD bad
  have notin : g ∉ D := by
    intro hg
    simpa using bad g hg
  have sel : Contains (add M e) D := by
    intro k hk
    have ne : k ≠ g := fun eq => notin (eq ▸ hk)
    simpa only [swap, cut_of_ne ne] using bad k hk
  obtain ⟨a', w', i', j', g', s', t'⟩ := newly_closed avoid hs edge hD sel
  obtain ⟨rfl, rfl, rfl, rfl⟩ := s.unique s' low bound
  obtain rfl := same_last s (bound w) t t'
  exact notin (t'.predecessor s').2.1

/-- An edge whose insertion closes a forbidden cycle with its
predecessor at v also selected by the comparison solution. -/
def Blocked (G : Graph n m) (𝒞 : Cycles m) (O M : Word m)
    (e : Fin m) (u v : Fin n) : Prop :=
  ∃ C ∈ 𝒞, ∃ (a w : Fin n) (i j g : Fin m),
    Stem G M u a w i j ∧ Tail G M e v a w i j g C ∧ O g = true

private theorem mixed_impossible (s : Stem G M u a w i j)
    (eu : Joins G e u w) (fv : Joins G f u v) (gv : Joins G g w v) (va : v ≠ a)
    (oe : O e = true) (oj : O j = true) (og : O g = true) (small : degree G O w ≤ 2) :
    False := by
  have eq := other_eq (star eu.symm oe) (star s.second.symm oj) (star gv og)
    (eu.symm.ne_of_ne s.second.symm (distinct s.first))
    (eu.symm.ne_of_ne gv (distinct fv)) small
  exact s.second.symm.ne_of_ne gv va.symm eq

/-- Two distinct blocked edges at u would require three edges of O at
the end of the common two-edge prefix. -/
theorem blocked_unique (low : degree G M u ≤ 1) (bound : ∀ x, degree G M x ≤ 2)
    (boundO : ∀ x, degree G O x ≤ 2) (eu : Joins G e u v) (fu : Joins G f u v')
    (oe : O e = true) (of' : O f = true)
    (be : Blocked G 𝒞 O M e u v) (bf : Blocked G 𝒞 O M f u v') : e = f := by
  obtain ⟨C, _, a, w, i, j, g, s, t, og⟩ := be
  obtain ⟨D, _, a', w', i', j', g', s', t', og'⟩ := bf
  obtain ⟨rfl, rfl, rfl, rfl⟩ := s.unique s' low bound
  cases t with
  | triangle eq =>
    subst v
    cases t' with
    | triangle eq' => subst v'; exact eq_edge eu fu
    | square va' h' _ =>
      exact (mixed_impossible s eu fu h' va' oe og og' (boundO w)).elim
  | square va h sel =>
    cases t' with
    | triangle eq' =>
      subst v'
      exact (mixed_impossible s fu eu h va of' og' og (boundO w)).elim
    | square va' h' sel' =>
      obtain rfl := last_eq s (bound w) va h sel va' h' sel'
      obtain rfl := target h h'
      exact eq_edge eu fu

end FourRestricted.Path
