-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Augment
public import FourRestricted.DegreeJump
public import FourRestricted.PathBasic

@[expose] public section

/-!
Derive two-sided exchange from the local moves increasing the common-edge
potential. For either sign of the first step, the intermediate vector z can
be written as a matching's degree vector plus one unit. Maintaining this
invariant lets us find the second step without fixing its sign in advance.
-/
namespace FourRestricted
open TriangleFree

variable {n m : ℕ} {G : Graph n m} {M O : Word m} {𝒞 : Cycles m} {b : Fin n → ℕ}

namespace DegreePath
open Path

private theorem up {x y : Fin n → ℕ} {u : Fin n} (hu : x u < y u) (t : Fin n) :
    advance x y u t = x t + (if t = u then 1 else 0) := by
  by_cases h : t = u
  · subst t
    simp [advance, hu]
  · simp [advance, h]

private theorem down {x y : Fin n → ℕ} {u : Fin n} (hu : y u < x u) (t : Fin n) :
    advance x y u t + (if t = u then 1 else 0) = x t := by
  by_cases h : t = u
  · subst t
    simp only [advance, ↓reduceIte, ite_eq_right hu.not_gt]
    omega
  · simp [advance, h]

/-- At each transfer the potential improves and the intermediate vector
stays fixed. If u has reached the target degree, a downward step at u
already suffices. -/
private theorem finish (hs : HasStep G 𝒞 b) (hb : ∀ i, b i ≤ 2)
    (ho : Matching G 𝒞 b O) {z : Fin n → ℕ} {M : Word m} {u : Fin n}
    (hm : Matching G 𝒞 b M) (hz : ∀ t, z t = degree G M t + (if t = u then 1 else 0)) :
    ∃ v, z v ≠ degree G O v ∧ advance z (degree G O) v ∈ degreeSet G 𝒞 b := by
  by_cases hu : degree G M u < degree G O u
  · rcases hs hm ho hu with ⟨v, L, hv, hne, hl, hdeg⟩ | ⟨w, L, hl, hlt, hdeg⟩
    · have hpos : z v < degree G O v := by
        simpa [hz v, hne] using hv
      refine ⟨v, hpos.ne, mem_degreeSet.mpr ⟨L, hl, ?_⟩⟩
      funext t
      rw [up hpos, hz, hdeg]
    · exact finish hs hb ho (u := w) hl (fun t => (hz t).trans (hdeg t).symm)
  · have hneg : degree G O u < z u := by
      rw [hz, ite_eq_left rfl]
      omega
    refine ⟨u, hneg.ne', mem_degreeSet.mpr ⟨M, hm, ?_⟩⟩
    funext t
    exact Nat.add_right_cancel ((hz t).symm.trans (down hneg t).symm)
termination_by 2 * n - potential G O M
decreasing_by
  have h := potential_le G O L ho hb
  omega

/-- Deleting an edge on a surplus vertex supplies the invariant for
a negative first step. -/
private theorem start_down (hm : Matching G 𝒞 b M) {u : Fin n}
    (hu : degree G O u < degree G M u) :
    ∃ (L : Word m) (w : Fin n), Matching G 𝒞 b L ∧
      ∀ t, advance (degree G M) (degree G O) u t =
        degree G L t + (if t = w then 1 else 0) := by
  obtain ⟨e, w, hj, _, he⟩ := find_edge hu
  have hd (t : Fin n) := add_degree (cut_self M e) hj.symm t
  simp only [cut_add he] at hd
  refine ⟨cut M e, w, ⟨?_, ?_⟩, ?_⟩
  · intro C hC hc
    apply hm.1 C hC
    intro f hf
    by_cases h : f = e
    · exact h.symm ▸ he
    · simpa [h] using hc f hf
  · intro t
    refine Nat.le_trans ?_ (hm.2 t)
    rw [hd t]
    omega
  · intro t
    exact Nat.add_right_cancel ((down hu t).trans (hd t))

end DegreePath

theorem Path.HasStep.weakExchange (hs : Path.HasStep G 𝒞 b) (hb : ∀ i, b i ≤ 2) :
    WeakExchange (fun x => x ∈ degreeSet G 𝒞 b) := by
  intro x y hx hy u hu
  obtain ⟨M, hm, rfl⟩ := mem_degreeSet.mp hx
  obtain ⟨O, ho, rfl⟩ := mem_degreeSet.mp hy
  rcases Nat.lt_or_gt_of_ne hu with h | h
  · exact DegreePath.finish hs hb ho hm (DegreePath.up h)
  · obtain ⟨L, w, hl, hz⟩ := DegreePath.start_down hm h
    exact DegreePath.finish hs hb ho hl hz

theorem Path.HasStep.degree_exchange (hs : Path.HasStep G 𝒞 b) (hb : ∀ i, b i ≤ 2) :
    DegreeExchange G 𝒞 b :=
  (hs.weakExchange hb).jump

end FourRestricted
