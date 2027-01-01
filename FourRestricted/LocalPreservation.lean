-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.RowChange

@[expose] public section

/-! Local preservation for a dual certificate. Only rows with positive
fee matter, as in the draft after discarding all zero multipliers. -/

namespace FourRestricted
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {R : Family n m}
    {K : Type*} [Field K] [LinearOrder K]
    {F : Table n m K} {A B : Assignment n m} {D E : Finset (Fin n)}

/-- Invariant of the words at the gates read from a record. In particular
the words need not extend to an assignment agreeing on all wires. -/
structure LocalInvariant (C : Certificate W S F R) (D : Finset (Fin n))
    (A : Assignment n m) : Prop where
  accepted : ∀ v ∈ D, A v ∈ S v
  gates : ∀ v ∈ D, priced F R C.price C.fee v (A v) = C.cap v
  rows : ∀ r ∈ R, 0 < C.fee r → localRowCount D A r ≤ 1

variable {C : Certificate W S F R}

theorem localRowCount_mono (h : D ⊆ E) (A : Assignment n m) (r : Row n m) :
    localRowCount D A r ≤ localRowCount E A r := by
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases ht : t.1 ∈ D
  · simp [ht, h ht]
  · simp [ht]

theorem LocalInvariant.restrict (ha : LocalInvariant C E A) (h : D ⊆ E) :
    LocalInvariant C D A :=
  ⟨fun v hv => ha.accepted v (h hv), fun v hv => ha.gates v (h hv),
    fun r hr hp => (localRowCount_mono h A r).trans (ha.rows r hr hp)⟩

/-- The value of the invariant is independent of every unobserved word. -/
theorem LocalInvariant.congr (ha : LocalInvariant C D A) (he : ∀ v ∈ D, A v = B v) :
    LocalInvariant C D B := by
  refine ⟨fun v hv => (he v hv) ▸ ha.accepted v hv,
    fun v hv => (he v hv) ▸ ha.gates v hv, fun r hr hp => ?_⟩
  have hc : localRowCount D B r = localRowCount D A r := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t.1 ∈ D
    · simp [ht, he t.1 ht]
    · simp [ht]
  exact hc.trans_le (ha.rows r hr hp)

theorem localRowCount_sum (D : Finset (Fin n)) (A : Assignment n m) (r : Row n m) :
    localRowCount D A r = ∑ v ∈ D, localRowCount {v} A r := by
  unfold localRowCount
  rw [Finset.sum_comm]
  simp

/-- Two gates suffice to detect a violation, allowing both tests at one
gate. This is the step that lets a record on six stars check two blocks. -/
theorem localInvariant_of_pairs
    (h : ∀ v ∈ D, ∀ w ∈ D, LocalInvariant C {v, w} A) : LocalInvariant C D A := by
  refine ⟨fun v hv => (h v hv v hv).accepted v (by simp),
    fun v hv => (h v hv v hv).gates v (by simp), fun r hr hp => ?_⟩
  rw [localRowCount_sum]
  by_cases hz : ∀ v ∈ D, localRowCount {v} A r = 0
  · rw [Finset.sum_eq_zero hz]
    exact Nat.zero_le _
  push Not at hz
  obtain ⟨v, hv, hne⟩ := hz
  have rest : ∀ w ∈ D, w ≠ v → localRowCount {w} A r = 0 := by
    intro w hw hne'
    have hpair := (h v hv w hw).rows r hr hp
    have hmem : v ∉ ({w} : Finset (Fin n)) := by simpa using hne'.symm
    rw [localRowCount_sum, Finset.sum_insert hmem, Finset.sum_singleton] at hpair
    omega
  rw [Finset.sum_eq_single_of_mem v hv rest]
  simpa using (h v hv v hv).rows r hr hp

variable [IsStrictOrderedRing K]

/-- The initial invariant follows directly from a tight certificate. -/
theorem localInvariant_of_tight (ha : Tight C A) (D : Finset (Fin n)) :
    LocalInvariant C D A := by
  refine ⟨fun v _ => ha.feasible.1 v, fun v _ => ha.gates v, fun r hr _ => ?_⟩
  have he : (localRowCount Finset.univ A r : K) = 1 :=
    (localRowCount_cast Finset.univ A r).trans (ha.rows r hr)
  have he' : localRowCount Finset.univ A r = 1 := by exact_mod_cast he
  exact (localRowCount_mono (Finset.subset_univ D) A r).trans_eq he'

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_local_priced (D : Finset (Fin n)) (A : Assignment n m)
    (F : Table n m K) (R : Family n m) (π : Port n m → K) (fee : Row n m → K) :
    ∑ v ∈ D, priced F R π fee v (A v) =
      (∑ v ∈ D, F v (A v)) + (∑ v ∈ D, priceScore π v (A v)) +
      ∑ r ∈ R, fee r * (localRowCount D A r : K) := by
  simp only [priced, Finset.sum_add_distrib, localRowCount_cast, Finset.mul_sum]
  rw [Finset.sum_comm (s := R)]

/-- A paired change from locally tight words cannot increase the sum of
gate values. If it preserves the value, every gate remains tight and each
positive-fee row keeps exactly its previous number of true tests. -/
theorem local_preservation (C : Certificate W S F R)
    (rows : ∀ r ∈ R, IsRow W r) (h : PairedChange W D A B)
    (ha : LocalInvariant C D A) (hb : ∀ v ∈ D, B v ∈ S v) :
    (∑ v ∈ D, F v (B v)) ≤ (∑ v ∈ D, F v (A v)) ∧
    ((∑ v ∈ D, F v (B v)) = (∑ v ∈ D, F v (A v)) →
      LocalInvariant C D B ∧
      ∀ r ∈ R, 0 < C.fee r → localRowCount D B r = localRowCount D A r) := by
  let gateGap (v : Fin n) := C.cap v - priced F R C.price C.fee v (B v)
  let rowGap (r : Row n m) :=
    C.fee r * ((localRowCount D B r : K) - (localRowCount D A r : K))
  have hg : ∀ v ∈ D, 0 ≤ gateGap v :=
    fun v hv => sub_nonneg.mpr (C.localBound v _ (hb v hv))
  have hr : ∀ r ∈ R, 0 ≤ rowGap r := by
    intro r hr
    rcases (C.nonneg r hr).eq_or_lt with hz | hp
    · simp [rowGap, ← hz]
    · exact mul_nonneg hp.le (sub_nonneg.mpr
        (Nat.cast_le.mpr (localRowCount_le h (rows r hr) (ha.rows r hr hp))))
  have balance : (∑ v ∈ D, F v (A v)) - (∑ v ∈ D, F v (B v)) =
      (∑ v ∈ D, gateGap v) + ∑ r ∈ R, rowGap r := by
    have hc : (∑ v ∈ D, priced F R C.price C.fee v (A v)) =
        ∑ v ∈ D, C.cap v := Finset.sum_congr rfl ha.gates
    simp only [gateGap, rowGap, mul_sub, Finset.sum_sub_distrib]
    rw [← hc, sum_local_priced, sum_local_priced, local_price_eq h C.anti]
    ring
  refine ⟨sub_nonneg.mp (balance.symm ▸ add_nonneg
      (Finset.sum_nonneg hg) (Finset.sum_nonneg hr)), ?_⟩
  intro he
  have hz := balance.symm.trans (sub_eq_zero.mpr he.symm)
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hg) (Finset.sum_nonneg hr),
    Finset.sum_eq_zero_iff_of_nonneg hg, Finset.sum_eq_zero_iff_of_nonneg hr] at hz
  have heq : ∀ r ∈ R, 0 < C.fee r → localRowCount D B r = localRowCount D A r := by
    intro r hR hp
    have he' := hz.2 r hR
    unfold rowGap at he'
    rw [mul_eq_zero, sub_eq_zero] at he'
    exact_mod_cast he'.resolve_left hp.ne'
  exact ⟨⟨hb, fun v hv => (sub_eq_zero.mp (hz.1 v hv)).symm,
    fun r hR hp => (heq r hR hp).trans_le (ha.rows r hR hp)⟩, heq⟩

end FourRestricted
