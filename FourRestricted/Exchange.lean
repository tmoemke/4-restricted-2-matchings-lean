-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Jump
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Monotone augmentation for a constant-parity jump system. -/

namespace FourRestricted
open Finset

/-- Add two units of degree. The two vertices need not be distinct. -/
def augment {n : ℕ} (x : Fin n → ℕ) (s t : Fin n) : Fin n → ℕ :=
  fun i => x i + (if i = s then 1 else 0) + (if i = t then 1 else 0)

theorem sum_augment {n : ℕ} (x : Fin n → ℕ) (s t : Fin n) :
    (∑ i, augment x s t i) = (∑ i, x i) + 2 := by
  simp [augment, sum_add_distrib, sum_ite_eq', Nat.add_assoc]

variable {n : ℕ} {x y : Fin n → ℕ} {s : Fin n}

private theorem advance_up (hs : x s < y s) (i : Fin n) :
    advance x y s i = x i + (if i = s then 1 else 0) := by
  by_cases h : i = s
  · subst i
    simp [advance, hs]
  · simp [advance, h]

private theorem advance_loss (x y : Fin n → ℕ) (t i : Fin n) :
    x i ≤ advance x y t i + (if i = t then 1 else 0) := by
  by_cases h : i = t
  · subst i
    simp only [advance, ↓reduceIte]
    split <;> omega
  · simp [advance, h]

private theorem two_step_sum (hs : x s < y s) (t : Fin n) :
    (∑ i, x i) ≤ ∑ i, advance (advance x y s) y t i := by
  have h := sum_le_sum (s := univ) (fun i _ => advance_loss (advance x y s) y t i)
  simpa [advance_up hs, sum_add_distrib, sum_ite_eq'] using h

private theorem deficit_le {t : Fin n} (ht : x t ≠ y t) (i : Fin n) :
    y i - advance x y t i ≤ y i - x i := by
  by_cases h : i = t
  · subst i
    simp only [advance, ↓reduceIte]
    split <;> omega
  · simp [advance, h]

private theorem two_step_deficit (hs : x s < y s) {t : Fin n} (ht : advance x y s t ≠ y t) :
    (∑ i, (y i - advance (advance x y s) y t i)) < ∑ i, (y i - x i) := by
  refine lt_of_le_of_lt (sum_le_sum (fun i _ => deficit_le ht i)) ?_
  refine sum_lt_sum (fun i _ => deficit_le hs.ne i) ⟨s, mem_univ _, ?_⟩
  rw [advance_up hs, ite_eq_left rfl]
  omega

/-- Move the larger vector towards the smaller one wherever it has a deficit.
Each exchange preserves or increases the degree sum and reduces total deficit. -/
private theorem dominating_vector {J : (Fin n → ℕ) → Prop} (hex : JumpExchange J) {x y : Fin n → ℕ}
    (hx : J x) (hy : J y) (hlt : (∑ i, x i) < ∑ i, y i) :
    ∃ z, J z ∧ (∑ i, x i) < (∑ i, z i) ∧ ∀ i, x i ≤ z i := by
  by_cases h : ∀ i, x i ≤ y i
  · exact ⟨y, hy, hlt, h⟩
  obtain ⟨s, hs⟩ := not_forall.mp h
  have hsy : y s < x s := Nat.lt_of_not_ge hs
  obtain ⟨t, ht, hz, _⟩ := hex hy hx s hsy.ne
  exact dominating_vector hex hx hz (lt_of_lt_of_le hlt (two_step_sum hsy t))
termination_by ∑ i, (x i - y i)
decreasing_by exact two_step_deficit hsy ht

/-- If a feasible vector has larger sum than x, adding two units to x
is feasible for some choice of their coordinates. -/
theorem monotone_augmentation {n : ℕ} {J : Finset (Fin n → ℕ)}
    (hex : JumpExchange (fun z => z ∈ J)) {x y : Fin n → ℕ} (hx : x ∈ J) (hy : y ∈ J)
    (hlt : (∑ i, x i) < ∑ i, y i) : ∃ s t : Fin n, augment x s t ∈ J := by
  obtain ⟨z, hz, hsum, hle⟩ := dominating_vector hex hx hy hlt
  have up : ∃ i, x i < z i := by
    by_contra h
    exact hsum.not_ge (sum_le_sum (fun i _ => Nat.le_of_not_gt (fun hi => h ⟨i, hi⟩)))
  obtain ⟨s, hs⟩ := up
  obtain ⟨t, ht, hmem, _⟩ := hex hx hz s hs.ne
  have hpos : advance x z s t < z t := by
    refine lt_of_le_of_ne ?_ ht
    rw [advance_up hs]
    by_cases h : t = s
    · subst t
      simpa using Nat.succ_le_of_lt hs
    · simpa [h] using hle t
  have eq : advance (advance x z s) z t = augment x s t := by
    funext i
    rw [advance_up hpos, advance_up hs]
    rfl
  exact ⟨s, t, eq ▸ hmem⟩

end FourRestricted
