-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Readout

@[expose] public section

/-! Interpretation of sparse records on a smaller family of cycles.
Only the proof uses the covers and the labels of its blocks. -/
noncomputable section
namespace FourRestricted.Gates
open TriangleFree TriangleFree.Dual Finset
variable {n m : ℕ} {G : Graph n m} {ℱ 𝒞 : Cycles m} {b : Fin n → ℕ}
    {U T : Finset (Fin n)} {k : MoveKind} {x y : Record n m}

def support (hc : BlockCover G ℱ) (g : Fin (gates n m)) : Finset (Fin n) :=
  match code.symm g with
  | .inl v => {v}
  | .inr (some e) => (hc.cell_cover e).choose
  | .inr none => ∅

theorem small (hc : BlockCover G ℱ) (g) : (support hc g).card ≤ 3 := by
  obtain ⟨v|(_|e), rfl⟩ := code.surjective g
  · simp [support]
  · simp [support]
  · simpa only [support, Equiv.symm_apply_apply] using (hc.cell_cover e).choose_spec.1

theorem at_vertex {hc : BlockCover G ℱ} {v : Fin n} :
    support hc (code (.inl v)) ⊆ T ↔ v ∈ T := by simp [support]

theorem visible {hc : BlockCover G ℱ} {e : Fin m}
    (h : support hc (code (.inr (some e))) ⊆ T) {f : Fin m} (hf : f ∈ cell ℱ e) :
    Record.Visible G T f := by
  simp only [support, Equiv.symm_apply_apply] at h
  exact ((hc.cell_cover e).choose_spec.2 f hf).imp (fun a => h a) (fun a => h a)

theorem stable {hc : BlockCover G ℱ} (x : Record n m) {g}
    (h : support hc g ⊆ T) :
    words G ℱ (x.restrict G T) g = words G ℱ x g := by
  funext i
  obtain ⟨⟨v, q, c⟩, rfl⟩ := pos.surjective i
  simp only [words, Equiv.symm_apply_apply, readBit]
  split
  · next a =>
      suffices eq : load G ℱ (x.restrict G T) v q = load G ℱ x v q by rw [eq]
      cases q with
      | none => rfl
      | some e =>
        apply load_restrict
        intro f hf hv
        rcases a with rfl|rfl
        · have mem := at_vertex.mp h
          simp [endpoints] at hv
          rcases hv with rfl|rfl
          · exact Or.inl mem
          · exact Or.inr mem
        · exact visible h hf
  · rfl

def gateOf (ℱ : Cycles m) (f : Fin m) : Fin (gates n m) :=
  code (.inr (some (label ℱ f)))

def blocks (ℱ : Cycles m) (p : Proposal G k) : Finset (Fin (gates n m)) :=
  insert (gateOf ℱ p.add) (p.drop.elim ∅ fun f => {gateOf ℱ f})

theorem few (ℱ : Cycles m) (p : Proposal G k) : (blocks ℱ p).card ≤ 2 := by
  unfold blocks
  apply (card_insert_le _ _).trans
  cases p.drop <;> simp

def reading (hc : BlockCover G ℱ) (𝒞 : Cycles m) (b : Fin n → ℕ) :
    (graphTables G 𝒞 b).Reading (gates n m) (arity n m) where
  support := support hc
  small := small hc
  words := fun {_} x => words G ℱ x
  stable := fun _ x _ h => stable x h
  blocks := blocks ℱ
  few := few ℱ

variable {p : Proposal G k} {hc : BlockCover G ℱ}

theorem changed_ends (hp : p.points ⊆ U)
    (hbl : ∀ g ∈ blocks ℱ p, support hc g ⊆ U) (h : Proposal.Step 𝒞 b p U x y)
    (v : Fin n) (q : Option (Fin m)) (ne : load G ℱ x v q ≠ load G ℱ y v q) :
    support hc (code (.inl v)) ⊆ U ∧ support hc (code (.inr q)) ⊆ U := by
  rw [at_vertex]
  cases q with
  | none =>
    exact ⟨hp (by by_contra hn; exact ne (h.outside _ hn)), by simp [support]⟩
  | some e =>
    by_contra bad
    apply ne
    apply degree_eq
    intro f hf hv
    have lab := mem_cell.mp hf
    apply h.unchanged
    · intro he
      subst f
      apply bad
      refine ⟨hp (mem_union.mpr (.inl hv)), hbl _ ?_⟩
      simp [blocks, gateOf, lab]
    · intro he
      apply bad
      refine ⟨hp (mem_union.mpr (.inr (by simpa [he] using hv))), hbl _ ?_⟩
      simp [blocks, he, gateOf, lab]

theorem paired (hp : p.points ⊆ U)
    (hbl : ∀ g ∈ blocks ℱ p, support hc g ⊆ U) (h : Proposal.Step 𝒞 b p U x y) :
    PairedChange wires ((reading hc 𝒞 b).read U) (words G ℱ x) (words G ℱ y) := by
  rintro ⟨g,i⟩ _ hd
  refine ⟨?_, agrees _ _ _ _, agrees _ _ _ _⟩
  obtain ⟨⟨v,q,c⟩, rfl⟩ := pos.surjective i
  simp only [words, Equiv.symm_apply_apply, readBit] at hd
  have ne : load G ℱ x v q ≠ load G ℱ y v q := fun e => hd (by rw [e])
  obtain ⟨hv, hq⟩ := changed_ends hp hbl h v q ne
  have live : g = code (.inl v) ∨ g = code (.inr q) := by
    by_contra hn
    simp [hn] at hd
  rw [SparseTables.Reading.mem_read]
  rcases live with rfl|rfl
  · simpa only [wires, reading, Equiv.symm_apply_apply, Equiv.swap_apply_left] using hq
  · simpa only [wires, reading, Equiv.symm_apply_apply, Equiv.swap_apply_right] using hv

def interpretation (hc : BlockCover G ℱ) (sub : ℱ ⊆ 𝒞) (hb : ∀ v, b v ≤ 2) :
    SparseTables.Interpretation (reading hc 𝒞 b) wires (domains G ℱ b) value where
  z := z
  empty := by simp [reading, support, z]
  zero := fun _ h _ => by simp [value, h]
  effect := by
    intro k p U x y hp hbl h
    change Proposal.Step 𝒞 b p U x y at h
    refine ⟨paired (hc := hc) hp hbl h, ?_, ?_⟩
    · intro g hg
      rw [SparseTables.Reading.mem_read] at hg
      obtain ⟨v|(_|e), rfl⟩ := code.surjective g
      · exact accept_vertex hb h.after ℱ ((at_vertex (hc := hc)).mp hg)
      · exact accept_slack hb h.after ℱ
      · exact accept_block hb h.after sub e
    · simp only [reading, value_z, count_slack hb h.before, count_slack hb h.after, h.two, h.total]
      cases k <;> simp [MoveKind.remaining]

end FourRestricted.Gates
