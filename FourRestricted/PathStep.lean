-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.PathBlocked
public import FourRestricted.PathPotential

@[expose] public section

namespace FourRestricted.Path
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M O : Word m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {u v w a : Fin n} {e f g i j : Fin m}

/-- An insertion at two deficient vertices, or an exchange at the other
endpoint of an insertion that strictly increases the potential. -/
def Improves (G : Graph n m) (𝒞 : Cycles m) (O M : Word m) (u : Fin n) : Prop :=
  (∃ (e : Fin m) (v : Fin n), Joins G e u v ∧ M e = false ∧ O e = true ∧
    degree G M v < degree G O v ∧ Avoids 𝒞 (add M e)) ∨
  (∃ (e g : Fin m) (v w : Fin n), Joins G e u v ∧ Joins G g w v ∧ M e = false ∧
    O e = true ∧ M g = true ∧ Avoids 𝒞 (swap M e g) ∧
    potential G O M < potential G O (swap M e g))

theorem avoids_cut (h : Avoids 𝒞 M) (g : Fin m) : Avoids 𝒞 (cut M g) := by
  intro C hC bad
  apply h C hC
  intro f hf
  by_cases eq : f = g
  · subst f
    simpa using bad g hf
  · simpa only [cut_of_ne eq] using bad f hf

private theorem all_blocked (hs : Short G 𝒞) (bound : ∀ i, degree G M i ≤ 2)
    (hm : Avoids 𝒞 M) (low : degree G M u ≤ 1) (fail : ¬ Improves G 𝒞 O M u)
    (he : Joins G e u v) (me : M e = false) (oe : O e = true) :
    Blocked G 𝒞 O M e u v := by
  by_cases ok : Avoids 𝒞 (add M e)
  · by_cases hv : degree G M v < degree G O v
    · exact (fail (.inl ⟨e, v, he, me, oe, hv, ok⟩)).elim
    obtain ⟨g, w, hg, mg, og⟩ := find_drop he me oe (le_of_not_gt hv)
    exact (fail (.inr ⟨e, g, v, w, he, hg, me, oe, mg, avoids_cut ok g,
      gain_potential he me oe og⟩)).elim
  unfold Avoids at ok
  push Not at ok
  obtain ⟨C, hC, sel⟩ := ok
  obtain ⟨a, w, i, j, g, s, t⟩ := newly_closed hm hs he hC sel
  obtain ⟨mg, _, x, del⟩ := t.predecessor s
  refine ⟨C, hC, a, w, i, j, g, s, t, ?_⟩
  by_contra bad
  exact fail (.inr ⟨e, g, v, x, he, del, me, oe, mg, break_cycle hm hs low bound he s t,
    gain_potential he me oe (Bool.eq_false_of_not_eq_true bad)⟩)

/-- When every candidate is blocked, the common stem must start with
an edge in O. Otherwise O has two distinct blocked candidates. -/
private theorem common_first (low : degree G M u ≤ 1)
    (bound : ∀ x, degree G M x ≤ 2) (boundO : ∀ x, degree G O x ≤ 2)
    (hu : degree G M u < degree G O u) (s : Stem G M u a w i j)
    (blocks : ∀ ⦃e v⦄, Joins G e u v → M e = false → O e = true → Blocked G 𝒞 O M e u v) :
    O i = true := by
  by_contra bad
  have pos : 0 < degree G M u := by
    rw [← card_selectedStar]
    exact card_pos.mpr ⟨i, star s.first s.inFirst⟩
  have miss : ∀ f ∈ selectedStar G O u, M f = false := by
    intro f hf
    obtain ⟨of', x, join⟩ := from_star hf
    apply Bool.eq_false_of_not_eq_true
    intro mf
    rw [← card_selectedStar] at low
    have eq := card_le_one.mp low f (star join mf) i (star s.first s.inFirst)
    exact bad (eq ▸ of')
  have small : degree G O u ≤ 1 := by
    rw [← card_selectedStar]
    refine card_le_one.mpr ?_
    intro e he f hf
    obtain ⟨oe, v, eu⟩ := from_star he
    obtain ⟨of', v', fu⟩ := from_star hf
    exact blocked_unique low bound boundO eu fu oe of'
      (blocks eu (miss e he) oe) (blocks fu (miss f hf) of')
  omega

theorem improving_edge (hs : Short G 𝒞) (bound : ∀ i, degree G M i ≤ 2)
    (boundO : ∀ i, degree G O i ≤ 2) (hm : Avoids 𝒞 M) (ho : Avoids 𝒞 O)
    (hu : degree G M u < degree G O u) : Improves G 𝒞 O M u := by
  have low : degree G M u ≤ 1 := by have := boundO u; omega
  by_contra fail
  obtain ⟨e, v, he, me, oe⟩ := find_edge hu
  obtain ⟨C, hC, a, w, i, j, g, s, t, og⟩ := all_blocked hs bound hm low fail he me oe
  have oi := common_first low bound boundO hu s (fun {_ _} => all_blocked hs bound hm low fail)
  have ok := break_cycle hm hs low bound he s t
  cases t with
  | triangle eq =>
    apply ho _ hC
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  | square ne del mg =>
    have oj : O j = false := by
      apply Bool.eq_false_of_not_eq_true
      intro bad
      apply ho _ hC
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> assumption
    have du := Nat.le_antisymm ((common_degree_le O M G u).trans low)
      (common_degree_pos s.first s.inFirst oi)
    have dw := (common_degree_lt s.second s.inSecond oj).trans_le (bound w)
    exact fail (.inr ⟨e, g, v, w, he, del, me, oe, mg, ok,
      transfer_potential he del me mg oe og du dw⟩)

theorem add_matching (hm : Matching G 𝒞 b M) (ho : Matching G 𝒞 b O)
    (hu : degree G M u < degree G O u) (hv : degree G M v < degree G O v)
    (edge : Joins G e u v) (me : M e = false) (ok : Avoids 𝒞 (add M e)) :
    Matching G 𝒞 b (add M e) := by
  refine ⟨ok, fun x => ?_⟩
  rw [add_degree me edge]
  by_cases xu : x = u
  · subst x
    simpa [distinct edge] using Nat.succ_le_of_lt (hu.trans_le (ho.2 u))
  by_cases xv : x = v
  · subst x
    simpa [xu] using Nat.succ_le_of_lt (hv.trans_le (ho.2 v))
  simpa [xu, xv] using hm.2 x

theorem swap_matching (hm : Matching G 𝒞 b M) (ho : Matching G 𝒞 b O)
    (hu : degree G M u < degree G O u) (edge : Joins G e u v) (del : Joins G g w v)
    (me : M e = false) (mg : M g = true) (ok : Avoids 𝒞 (swap M e g)) :
    Matching G 𝒞 b (swap M e g) := by
  refine ⟨ok, fun x => ?_⟩
  have eq := swap_degree me mg edge del x
  apply (Nat.le_add_right _ _).trans (eq.le.trans ?_)
  by_cases xu : x = u
  · subst x
    simpa using Nat.succ_le_of_lt (hu.trans_le (ho.2 u))
  simpa [xu] using hm.2 x

/-- Single-edge exchange for arbitrary prescribed triangles and squares,
relative to any feasible comparison matching. -/
theorem one_step (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2) : HasStep G 𝒞 b := by
  intro M O u hm ho hu
  rcases improving_edge hs (fun x => (hm.2 x).trans (hb x)) (fun x => (ho.2 x).trans (hb x))
    hm.1 ho.1 hu with ⟨e, v, edge, me, _, hv, ok⟩ | ⟨e, g, v, w, edge, del, me, _, mg, ok, gain⟩
  · exact .inl ⟨v, _, hv, (distinct edge).symm, add_matching hm ho hu hv edge me ok,
      add_degree me edge⟩
  · exact .inr ⟨w, _, swap_matching hm ho hu edge del me mg ok, gain,
      swap_degree me mg edge del⟩

end FourRestricted.Path
