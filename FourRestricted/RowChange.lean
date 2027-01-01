-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DualBounds

@[expose] public section

/-! Local changes to words at a set of gates. No agreement or feasibility
assumptions are imposed outside the observed gates, or on unchanged wires. -/

namespace FourRestricted
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Finset (Fin n)} {A B : Assignment n m}

/-- A changed terminal at a gate of D has its mate in D, with matching
bits before and after the change. -/
def PairedChange (W : Wires n m) (D : Finset (Fin n)) (A B : Assignment n m) : Prop :=
  ∀ p : Port n m, p.1 ∈ D → A p.1 p.2 ≠ B p.1 p.2 →
    (W.rev p).1 ∈ D ∧ A p.1 p.2 = A (W.rev p).1 (W.rev p).2 ∧
      B p.1 p.2 = B (W.rev p).1 (W.rev p).2

/-- Count true tests at gates of D, including distinct tests of one gate. -/
def localRowCount (D : Finset (Fin n)) (A : Assignment n m) (r : Row n m) : ℕ :=
  ∑ t ∈ r, if t.1 ∈ D then (result t (A t.1)).val else 0

private def bitChange {L : Type*} [Ring L] (b : Bool → L)
    (D : Finset (Fin n)) (A B : Assignment n m) (p : Port n m) : L :=
  if p.1 ∈ D then b (B p.1 p.2) - b (A p.1 p.2) else 0

private theorem bitChange_paired {L : Type*} [Ring L] (b : Bool → L)
    (h : PairedChange W D A B) (p : Port n m) :
    bitChange b D A B p = bitChange b D A B (W.rev p) := by
  have aux : ∀ q : Port n m, bitChange b D A B q ≠ 0 →
      bitChange b D A B q = bitChange b D A B (W.rev q) := by
    intro q hq
    by_cases hD : q.1 ∈ D
    · have hne : A q.1 q.2 ≠ B q.1 q.2 := by
        intro he
        exact hq (by simp [bitChange, he])
      obtain ⟨hD', ha, hb⟩ := h q hD hne
      simp only [bitChange, ite_eq_left hD, ite_eq_left hD', ha, hb]
    · exact (hq (by simp [bitChange, hD])).elim
  by_cases hp : bitChange b D A B p = 0
  · by_cases hr : bitChange b D A B (W.rev p) = 0
    · exact hp.trans hr.symm
    · simpa only [W.inv p] using (aux (W.rev p) hr).symm
  · exact aux p hp

private theorem localRowCount_mod (D : Finset (Fin n)) (A : Assignment n m)
    (r : Row n m) :
    (localRowCount D A r : ZMod 2) =
      ∑ t ∈ r, if t.1 ∈ D then result t (A t.1) else 0 := by
  unfold localRowCount
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t.1 ∈ D
  · rw [ite_eq_left ht, ite_eq_left ht]
    rcases result_zero_or_one (result t (A t.1)) with hh | hh <;> simp [hh]
  · simp [ht]

/-- Every changed wire contributes twice or zero times to the change in
the parity of a row. The count outside D need not be defined by the record. -/
theorem localRowCount_parity (h : PairedChange W D A B) {r : Row n m}
    (hr : IsRow W r) :
    (localRowCount D B r : ZMod 2) = (localRowCount D A r : ZMod 2) := by
  let b : Bool → ZMod 2 := fun x => if x then 1 else 0
  rw [localRowCount_mod, localRowCount_mod, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ t ∈ r, ∑ i ∈ t.2.1, bitChange b D A B (t.1, i) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t.1 ∈ D
      · simp [bitChange, b, ht, result, parity, Finset.sum_sub_distrib]
      · simp [bitChange, ht]
    _ = 0 := by
      rw [sum_tests]
      refine Finset.sum_ninvolution W.rev ?_ ?_ (fun _ => Finset.mem_univ _) W.inv
      · intro p
        rw [hr.paired p, bitChange_paired b h p]
        exact (by decide : ∀ a : ZMod 2, a + a = 0) _
      · intro p hne he
        exact hne (by rw [hr.unused p he, Nat.cast_zero, zero_mul])

theorem localRowCount_le (h : PairedChange W D A B) {r : Row n m}
    (hr : IsRow W r) (ha : localRowCount D A r ≤ 1) :
    localRowCount D A r ≤ localRowCount D B r := by
  by_contra! hlt
  have ha' : localRowCount D A r = 1 := by omega
  have hb' : localRowCount D B r = 0 := by omega
  have hp := localRowCount_parity h hr
  rw [ha', hb', Nat.cast_zero, Nat.cast_one] at hp
  exact zero_ne_one hp

variable {K : Type*} [Field K]

theorem localRowCount_cast (D : Finset (Fin n)) (A : Assignment n m) (r : Row n m) :
    (localRowCount D A r : K) = ∑ v ∈ D, rowScore r v (A v) := by
  unfold localRowCount rowScore
  rw [Finset.sum_comm, Nat.cast_sum]
  simp [test]

/-- Only changed wires need to agree to cancel the change in prices. -/
theorem local_price_eq [LinearOrder K] [IsStrictOrderedRing K]
    (h : PairedChange W D A B) {π : Port n m → K}
    (anti : ∀ p, π (W.rev p) = -π p) :
    ∑ v ∈ D, priceScore π v (B v) = ∑ v ∈ D, priceScore π v (A v) := by
  let b : Bool → K := indicator
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ p : Port n m, π p * bitChange b D A B p := by
      rw [Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ)]
      simp only [bitChange, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      rw [Finset.sum_comm]
      simp only [priceScore, b, mul_sub, Finset.sum_sub_distrib]
    _ = 0 := by
      refine Finset.sum_ninvolution W.rev ?_ ?_ (fun _ => Finset.mem_univ _) W.inv
      · intro p
        rw [anti p, bitChange_paired b h p, neg_mul, add_neg_cancel]
      · intro p hne he
        have hn := anti p
        rw [he] at hn
        exact hne (by rw [show π p = 0 by linarith, zero_mul])

end FourRestricted
