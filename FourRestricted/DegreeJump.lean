-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Exchange

@[expose] public section

/-!
The one-sided two-step axiom implies simultaneous exchange.
This proves the implication needed from the characterization of
constant-parity jump systems (Murota, 2006, Lemma 2.1).
The argument counts each possible unit step separately, so a coordinate
may serve as its own second step.
-/
namespace FourRestricted

variable {n : ℕ}

def WeakExchange (J : (Fin n → ℕ) → Prop) : Prop :=
  ∀ ⦃x y⦄, J x → J y → ∀ i, x i ≠ y i →
    ∃ j, advance x y i j ≠ y j ∧ J (advance (advance x y i) y j)

namespace DegreeJump
open Finset
variable {x y z u : Fin n → ℕ} {i j : Fin n}

private def Between (x z y : Fin n → ℕ) : Prop :=
  ∀ t, (x t ≤ z t ∧ z t ≤ y t) ∨ (y t ≤ z t ∧ z t ≤ x t)

private theorem Between.symm (h : Between x z y) : Between y z x := by
  intro t
  specialize h t
  omega

private theorem Between.left (h : Between x z y) (g : Between x u z) : Between x u y := by
  intro t
  specialize h t
  specialize g t
  omega

private theorem Between.right (h : Between x z y) (g : Between z u y) : Between x u y :=
  (h.symm.left g.symm).symm

private theorem adv_between (h : x i ≠ y i) : Between x (advance x y i) y := by
  intro t
  by_cases ht : t = i
  · subst t
    simp only [advance, ↓reduceIte]
    split <;> omega
  · simp only [advance, ite_eq_right ht]
    omega

private theorem Between.ne (h : Between x z y) (hi : x i ≠ z i) : x i ≠ y i := by
  specialize h i
  omega

private theorem Between.adv (h : Between x z y) (hi : x i ≠ z i) :
    advance x z i = advance x y i := by
  specialize h i
  have heq : x i < z i ↔ x i < y i := by omega
  funext t
  simp [advance, heq]

private theorem Between.after (h : Between x z y) (hi : x i ≠ z i) :
    Between (advance x z i) z y := by
  intro t
  have hh := h t
  have hz := adv_between hi t
  omega

private def gap (x y : Fin n → ℕ) (k : Fin n) : ℕ :=
  (x k - y k) + (y k - x k)

private def dist (x y : Fin n → ℕ) : ℕ := ∑ t, gap x y t

private theorem gap_symm (x y : Fin n → ℕ) (t : Fin n) : gap x y t = gap y x t :=
  Nat.add_comm _ _

private theorem dist_symm (x y : Fin n → ℕ) : dist x y = dist y x :=
  sum_congr rfl fun _t _ => gap_symm _ _ _

private theorem gap_adv (h : x i ≠ y i) (t : Fin n) :
    gap x y t = gap (advance x y i) y t + (if t = i then 1 else 0) := by
  by_cases ht : t = i
  · subst t
    simp only [gap, advance, ↓reduceIte]
    split <;> omega
  · simp [gap, advance, ht]

private theorem dist_adv (h : x i ≠ y i) :
    dist x y = dist (advance x y i) y + 1 := by
  have hs := sum_congr (s₁ := univ) rfl (fun t _ => gap_adv h t)
  simpa [dist, sum_add_distrib, sum_ite_eq'] using hs

private theorem dist_two (h : x i ≠ y i) (k : advance x y i j ≠ y j) :
    dist x y = dist (advance (advance x y i) y j) y + 2 := by
  rw [dist_adv h, dist_adv k, Nat.add_assoc]

variable {J : (Fin n → ℕ) → Prop}

private def Partner (J : (Fin n → ℕ) → Prop) (x y : Fin n → ℕ) (i j : Fin n) : Prop :=
  advance x y i j ≠ y j ∧ J (advance (advance x y i) y j)

private theorem Partner.lift (h : Partner J x z i j) (hz : Between x z y) (hi : x i ≠ z i) :
    Partner J x y i j := by
  have ha := hz.after hi
  rw [Partner, ← hz.adv hi]
  exact ⟨ha.ne h.1, (ha.adv h.1) ▸ h.2⟩

private theorem Partner.between (h : Partner J x y i j) (hi : x i ≠ y i) :
    Between x (advance (advance x y i) y j) y :=
  (adv_between hi).right (adv_between h.1)


private def Strong (J : (Fin n → ℕ) → Prop) (x y : Fin n → ℕ) : Prop :=
  ∀ i, x i ≠ y i → ∃ j, Partner J x y i j ∧ Partner J y x i j

private def Smaller (J : (Fin n → ℕ) → Prop) (d : ℕ) : Prop :=
  ∀ ⦃u v⦄, J u → J v → dist u v < d → Strong J u v

/-- If the two ends have disjoint sets of partners for i, every nontrivial
feasible subinterval from x uses a partner, besides the reserved step at i. -/
private theorem uses_partner
    (hw : WeakExchange J) (hs : Smaller J (dist x y)) (hx : J x) (hy : J y)
    (hi : x i ≠ y i) (hd : ∀ a, Partner J x y i a → ¬Partner J y x i a)
    (hz : J z) (hb : Between x z y) (hne : x ≠ z) :
    ∃ a, Partner J x y i a ∧ (if a = i then 1 else 0) < gap z x a := by
  by_cases h : x i = z i
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    obtain ⟨k, hk⟩ : ∃ k, Partner J x z j k := hw hx hz j hj
    let u := advance (advance x z j) z k
    have hu : J u := hk.2
    have huz : Between x u z := hk.between hj
    have huy := hb.left huz
    have hui : u i = x i := by
      specialize huz i
      omega
    have hlt : dist u y < dist x y := by
      have hk' := hk.lift hb hj
      have he := dist_two (hb.ne hj) hk'.1
      unfold u
      rw [(hb.after hj).adv hk.1, hb.adv hj]
      omega
    have hiy : u i ≠ y i := hui ▸ hi
    obtain ⟨l, hl, hr⟩ := hs hu hy hlt i hiy
    have hrl := hr.lift huy.symm hiy.symm
    let v := advance (advance u y i) y l
    have hv : J v := hl.2
    have hvy : Between x v y := huy.right (hl.between hiy)
    have hvi : x i ≠ v i := by
      have hp : Between (advance u y i) v y := adv_between hl.1
      specialize hp i
      simp only [advance, ↓reduceIte] at hp
      split at hp <;> omega
    obtain ⟨a, ha⟩ : ∃ a, Partner J x v i a := hw hx hv i hvi
    have ha' := ha.lift hvy hvi
    have hal : a ≠ l := fun e => hd a ha' (e.symm ▸ hrl)
    have hdiff := ha.1
    rw [hvy.adv hvi, show v a = advance u y i a from ite_eq_right hal] at hdiff
    have hai : a ≠ i := by
      intro e
      subst a
      simp [advance, hui] at hdiff
    simp only [advance, ite_eq_right hai] at hdiff
    specialize huz a
    refine ⟨a, ha', ?_⟩
    rw [ite_eq_right hai, gap]
    omega
  · obtain ⟨a, ha⟩ : ∃ a, Partner J x z i a := hw hx hz i h
    refine ⟨a, ha.lift hb h, ?_⟩
    have hp := gap_adv h a
    have hne' := ha.1
    rw [gap_symm z x a]
    unfold gap at *
    omega

open Classical in
private noncomputable def hits (J : (Fin n → ℕ) → Prop) (x y : Fin n → ℕ)
    (i : Fin n) (z : Fin n → ℕ) : ℕ :=
  ∑ t, if Partner J x y i t then gap z x t - (if t = i then 1 else 0) else 0

private theorem hits_drop {a b : Fin n}
    (ha : Partner J x y i a) (hg : (if a = i then 1 else 0) < gap z x a)
    (h : z a ≠ x a) (k : advance z x a b ≠ x b) :
    hits J x y i (advance (advance z x a) x b) < hits J x y i z := by
  classical
  refine sum_lt_sum (fun t _ => ?_) ⟨a, mem_univ _, ?_⟩
  · have h₁ := gap_adv h t
    have h₂ := gap_adv k t
    by_cases hp : Partner J x y i t <;> simp only [hp, ↓reduceIte] <;> omega
  · have h₁ := gap_adv h a
    have h₂ := gap_adv k a
    simp only [ha, ↓reduceIte] at *
    omega

/-- Starting at z, undo two steps toward x, the first of which uses a
partner. The number of available partner steps drops by at least one. -/
private theorem half {z : Fin n → ℕ}
    (hw : WeakExchange J) (hs : Smaller J (dist x y)) (hx : J x) (hy : J y)
    (hi : x i ≠ y i) (hd : ∀ a, Partner J x y i a → ¬Partner J y x i a)
    (hz : J z) (hb : Between x z y) :
    dist z x ≤ 2 * hits J x y i z := by
  by_cases h : x = z
  · subst z
    simp [dist, gap]
  obtain ⟨a, ha, hg⟩ := uses_partner hw hs hx hy hi hd hz hb h
  have hax : z a ≠ x a := by
    unfold gap at hg
    omega
  obtain ⟨b, hk⟩ : ∃ b, Partner J z x a b := hw hz hx a hax
  have hlt := hits_drop ha hg hax hk.1
  have ih := half hw hs hx hy hi hd hk.2 (hb.left (hk.between hax).symm)
  rw [dist_two hax hk.1]
  omega
termination_by dist z x
decreasing_by
  rw [dist_two hax hk.1]
  omega

/-- Disjoint sets of partners together use strictly fewer units than the
distance between the two vectors. One unit at i is always reserved. -/
private theorem hits_lt (hi : x i ≠ y i)
    (hd : ∀ a, Partner J x y i a → ¬Partner J y x i a) :
    hits J x y i y + hits J y x i x < dist x y := by
  classical
  unfold hits dist
  rw [← sum_add_distrib]
  refine sum_lt_sum (fun t _ => ?_) ⟨i, mem_univ _, ?_⟩
  · rw [gap_symm y x]
    by_cases h : Partner J x y i t
    · simp [h, hd t h]
    · simp only [h, ↓reduceIte, Nat.zero_add]
      split <;> omega
  · rw [gap_symm y x]
    have hg : 0 < gap x y i := by
      unfold gap
      omega
    by_cases h : Partner J x y i i
    · simp only [h, hd i h, ↓reduceIte]
      omega
    · simp only [h, ↓reduceIte, Nat.zero_add]
      split <;> omega

private theorem strong {x y : Fin n → ℕ} (hw : WeakExchange J) (hx : J x) (hy : J y) : Strong J x y := by
  have hs : Smaller J (dist x y) := by
    intro u v hu hv hlt
    exact strong hw hu hv
  intro i hi
  by_contra h
  have hd : ∀ a, Partner J x y i a → ¬Partner J y x i a :=
    fun a ha hb => h ⟨a, ha, hb⟩
  have hl := half hw hs hx hy hi hd hy (fun t => by omega)
  rw [dist_symm x y] at hs
  have hr := half hw hs hy hx hi.symm (fun a ha hb => hd a hb ha) hx (fun t => by omega)
  have hlt := hits_lt hi hd
  rw [dist_symm y x] at hl
  omega
termination_by dist x y
decreasing_by exact hlt

end DegreeJump

theorem WeakExchange.jump {J : (Fin n → ℕ) → Prop} (hw : WeakExchange J) : JumpExchange J := by
  intro x y hx hy i hi
  obtain ⟨j, hl, hr⟩ := DegreeJump.strong hw hx hy i hi
  exact ⟨j, hl.1, hl.2, hr.2⟩

end FourRestricted
