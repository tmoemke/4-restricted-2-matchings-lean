-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Gates

@[expose] public section

/-! A record sets the first slots in each pair at both ends of a wire.
The assignment is defined at every gate. Only gates whose support is
observed by the record need to accept their words. -/
noncomputable section
namespace FourRestricted.Gates
open TriangleFree TriangleFree.Dual Finset

variable {n m : ℕ} (G : Graph n m) (ℱ : Cycles m) (x : Record n m)

def load (v : Fin n) : Option (Fin m) → ℕ
  | none => x.missing v
  | some e => degree G (pick ℱ e x.bits) v

def readBit (s : Slot n m) (g : Fin (gates n m)) : Bool :=
  if g = code (.inl s.1) ∨ g = code (.inr s.2.1) then
    decide (s.2.2.val < load G ℱ x s.1 s.2.1)
  else false

def words : Assignment (gates n m) (arity n m) := fun g i =>
  readBit G ℱ x (pos.symm i) g

theorem agrees : Agrees wires (words G ℱ x) := by
  rintro ⟨g, i⟩
  let v : Fin (gates n m) := code (.inl (pos.symm i).1)
  let q : Fin (gates n m) := code (.inr (pos.symm i).2.1)
  change readBit G ℱ x (pos.symm i) g =
    readBit G ℱ x (pos.symm i) (Equiv.swap v q g)
  by_cases hv : g = v
  · rw [hv, Equiv.swap_apply_left]
    simp [readBit, v, q]
  by_cases hq : g = q
  · rw [hq, Equiv.swap_apply_right]
    simp [readBit, v, q]
  rw [Equiv.swap_apply_of_ne_of_ne hv hq]

theorem active_vertex (v : Fin n) :
    (vertex v).Active (words G ℱ x (code (.inl v))) := by
  intro i hi
  obtain ⟨⟨w, q, c⟩, rfl⟩ := pos.surjective i
  simp [words, readBit] at hi
  rcases hi with ⟨rfl, _⟩
  exact ⟨(), mem_image.mpr ⟨(q,c), mem_univ _, rfl⟩⟩

theorem active_block (e : Fin m) :
    (block e).Active (words G ℱ x (code (.inr (some e)))) := by
  intro i hi
  obtain ⟨⟨w, q, c⟩, rfl⟩ := pos.surjective i
  simp [words, readBit] at hi
  rcases hi with ⟨rfl, _⟩
  exact ⟨w, mem_image.mpr ⟨c, mem_univ _, rfl⟩⟩

theorem active_slack : slack.Active (words G ℱ x z) := by
  intro i hi
  obtain ⟨⟨w, q, c⟩, rfl⟩ := pos.surjective i
  simp [words, readBit, z] at hi
  rcases hi with ⟨rfl, _⟩
  exact ⟨(), mem_image.mpr ⟨(w,c), mem_univ _, rfl⟩⟩

variable {G ℱ x} {𝒞 : Cycles m} {b : Fin n → ℕ} {U T : Finset (Fin n)}

theorem count_pair (hb : ∀ i, b i ≤ 2) (hx : x.Legal G 𝒞 b U)
    (ℱ : Cycles m) (v : Fin n) (q : Option (Fin m)) :
    pairCount (words G ℱ x (code (.inl v))) v q = load G ℱ x v q := by
  have small : load G ℱ x v q ≤ 2 := by
    have bd := (hx.bound v).trans (hb v)
    cases q with
    | none => exact (Nat.le_add_left _ _).trans bd
    | some e => exact (degree_pick_le G ℱ e x.bits v).trans ((Nat.le_add_right _ _).trans bd)
  simp [pairCount, Fin.sum_univ_two, words, readBit]
  generalize load G ℱ x v q = a at small ⊢
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> decide

theorem count_slack (hb : ∀ i, b i ≤ 2) (hx : x.Legal G 𝒞 b U) (ℱ : Cycles m) :
    slack.counts (words G ℱ x z) () = ∑ v, x.missing v := by
  rw [slack_count]
  apply sum_congr rfl
  intro v _
  rw [z, ← agrees_pairs (agrees G ℱ x) v none, count_pair hb hx]
  rfl

theorem accept_slack (hb : ∀ i, b i ≤ 2) (hx : x.Legal G 𝒞 b U) (ℱ : Cycles m) :
    words G ℱ x z ∈ domains G ℱ b z := by
  unfold domains
  rw [show (code.symm (z : Fin (gates n m))) = .inr none by simp [z]]
  exact Layout.mem_domain.mpr ⟨active_slack _ _ _, by rw [count_slack hb hx]; exact hx.total⟩

theorem accept_vertex (hb : ∀ i, b i ≤ 2) (hx : x.Legal G 𝒞 b U) (ℱ : Cycles m)
    {v : Fin n} (hv : v ∈ U) :
    words G ℱ x (code (.inl v)) ∈ domains G ℱ b (code (.inl v)) := by
  simp only [domains, Equiv.symm_apply_apply, Layout.mem_domain]
  refine ⟨active_vertex G ℱ x v, ?_⟩
  rw [vertex_count]
  simp_rw [count_pair hb hx, load]
  rw [← degree_pick_sum G ℱ x.bits v, Nat.add_comm]
  exact hx.observed v hv

theorem accept_block (hb : ∀ i, b i ≤ 2) (hx : x.Legal G 𝒞 b U) (sub : ℱ ⊆ 𝒞)
    (e : Fin m) :
    words G ℱ x (code (.inr (some e))) ∈ domains G ℱ b (code (.inr (some e))) := by
  have hm : Matching G ℱ b x.bits :=
    ⟨hx.avoids.mono sub, fun v => (Nat.le_add_right _ _).trans (hx.bound v)⟩
  simp only [domains, Equiv.symm_apply_apply, Layout.mem_domain]
  refine ⟨active_block G ℱ x e, _, hm.pick e, pick_allowed _ _ _, funext fun v => ?_⟩
  rw [block_count, ← agrees_pairs (agrees G ℱ x), count_pair hb hx]
  rfl

theorem feasible (hb : ∀ i, b i ≤ 2) (hx : x.Legal G 𝒞 b univ) (sub : ℱ ⊆ 𝒞) :
    Feasible wires (domains G ℱ b) (words G ℱ x) := by
  refine ⟨?_, agrees _ _ _⟩
  intro g
  obtain ⟨v|(_|e), rfl⟩ := code.surjective g
  · exact accept_vertex hb hx ℱ (mem_univ _)
  · exact accept_slack hb hx ℱ
  · exact accept_block hb hx sub e

/-- Agreement on every edge of a cell meeting v suffices for agreement
of the slot count at v. -/
theorem degree_eq {X Y : Word m} {v : Fin n} {e : Fin m}
    (eq : ∀ f ∈ cell ℱ e, v ∈ endpoints G f → X f = Y f) :
    degree G (pick ℱ e X) v = degree G (pick ℱ e Y) v := by
  rw [← card_selectedStar, ← card_selectedStar]
  congr 1
  ext f
  simp only [mem_selectedStar, pick_eq_true]
  by_cases a : label ℱ f = e
  · by_cases d : (G.edge f).1 = v ∨ (G.edge f).2 = v
    · rw [eq f (mem_cell.mpr a) (by simpa [endpoints, eq_comm] using d)]
    · simp [d]
  · simp [a]

theorem load_restrict (G : Graph n m) (ℱ : Cycles m) (x : Record n m)
    (v : Fin n) (e : Fin m)
    (seen : ∀ f ∈ cell ℱ e, v ∈ endpoints G f → Record.Visible G T f) :
    load G ℱ (x.restrict G T) v (some e) = load G ℱ x v (some e) := by
  apply degree_eq
  intro f h hf
  simp [Record.restrict, seen f h hf]

end FourRestricted.Gates
