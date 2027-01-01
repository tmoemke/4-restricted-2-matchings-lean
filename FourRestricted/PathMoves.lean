-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.PathStep
public import FourRestricted.Moves

@[expose] public section

namespace FourRestricted.Path
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M O : Word m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {u v w a : Fin n} {e f g i j : Fin m}

private theorem endpoints_eq (edge : Joins G e u v) : endpoints G e = {u, v} := by
  rcases edge with eq | eq
  · simp [endpoints, eq]
  · simp [endpoints, eq, pair_comm]

private theorem missing_two (hm : Matching G 𝒞 b M)
    (gap : (∑ i, b i) = 2 * size M + 2) : (∑ i, (Record.start b G M).missing i) = 2 := by
  have eq := sum_congr (s₁ := univ) rfl (Record.legal_start hm gap).observed
  rw [sum_add_distrib, handshaking] at eq
  exact Nat.add_left_cancel (eq.trans gap)

private theorem full_record (hf : Factor G 𝒞 b M) :
    Record.Legal G 𝒞 b univ (Record.start b G M) ∧
    (∑ i, (Record.start b G M).missing i) = 0 := by
  have eq : ∀ i, degree G M i + (Record.start b G M).missing i = b i :=
    fun i => Nat.add_sub_of_le (hf.matching.2 i)
  have zero : (∑ i, (Record.start b G M).missing i) = 0 := by simp [Record.start, hf.2]
  exact ⟨⟨fun _ _ => Or.inl (mem_univ _), fun i _ => eq i, fun i => (eq i).le,
    hf.1, .inr zero⟩, zero⟩

/-- An insertion into a matching two units short of b realizes a
final proposal and has no remaining deficit. -/
theorem insert_step (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2)
    (edge : Joins G e u v) (me : M e = false) (next : Matching G 𝒞 b (add M e)) :
    ∃ p : Proposal G .final, Proposal.Step 𝒞 b p univ
      (Record.start b G M) (Record.start b G (add M e)) := by
  have hf := next.factor_iff.mpr (by rw [add_size me, gap]; omega)
  obtain ⟨legal, zero⟩ := full_record hf
  have small : (endpoints G e ∪ (∅ : Finset (Fin n))).card ≤ 3 := by
    rw [union_empty, endpoints_eq edge, card_pair (distinct edge)]
    decide
  let p : Proposal G .final := ⟨(Record.start b G M).missing, e, none, rfl, small⟩
  refine ⟨p, Record.legal_start hm gap, legal, rfl, missing_two hm gap, zero, ?_,
    ⟨me, add_self M e⟩, ?_, ?_⟩
  · intro x hx
    have ne : x ≠ u ∧ x ≠ v := by simpa [p, Proposal.points, endpoints_eq edge] using hx
    simp [Record.start, add_degree me edge, ne.1, ne.2]
  · intro f hf
    cases hf
  · intro f ne _
    exact (add_of_ne ne).symm

/-- The dropped edge and added edge share an endpoint, so three
observed stars suffice to specify a neutral exchange. -/
theorem exchange_step (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2)
    (edge : Joins G e u v) (del : Joins G g w v) (me : M e = false) (mg : M g = true)
    (next : Matching G 𝒞 b (swap M e g)) :
    ∃ p : Proposal G .neutral, Proposal.Step 𝒞 b p univ
      (Record.start b G M) (Record.start b G (swap M e g)) := by
  have gap' : (∑ i, b i) = 2 * size (swap M e g) + 2 := by rwa [swap_size me mg]
  have small : (endpoints G e ∪ endpoints G g).card ≤ 3 := by
    rw [endpoints_eq edge, endpoints_eq del]
    have sub : ({u, v} ∪ {w, v} : Finset (Fin n)) ⊆ {u, w, v} := by
      intro x hx
      simp only [mem_union, mem_insert, mem_singleton] at hx ⊢
      tauto
    apply (card_le_card sub).trans
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1
  let p : Proposal G .neutral :=
    ⟨(Record.start b G M).missing, e, some g, ⟨g, rfl, (different me mg).symm⟩, small⟩
  refine ⟨p, Record.legal_start hm gap, Record.legal_start next gap', rfl,
    missing_two hm gap, missing_two next gap', ?_, ⟨me, swap_self (different me mg)⟩, ?_, ?_⟩
  · intro x hx
    have xu : x ≠ u := fun h => hx (mem_union.mpr (.inl (by simp [p, endpoints_eq edge, h])))
    have xw : x ≠ w := fun h => hx (mem_union.mpr (.inr (by simp [p, endpoints_eq del, h])))
    have eq := swap_degree me mg edge del x
    simp only [ite_eq_right xu, ite_eq_right xw, add_zero] at eq
    simp [Record.start, eq]
  · intro f hf
    obtain rfl := Option.some.inj (show some g = some f from hf)
    exact ⟨mg, swap_drop _ _ _⟩
  · intro f ne hn
    exact (swap_of_ne ne (fun h => hn (congrArg some h.symm))).symm

end FourRestricted.Path
