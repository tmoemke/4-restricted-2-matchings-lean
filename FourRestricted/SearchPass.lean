-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.SearchStep

@[expose] public section

/-!
The finite test for one entry. The proposal and its old deficits are
fixed before ranging over extensions. Each extension enumerates only old
edge sets, with at most two edges per observed vertex. The resulting new
bits and all deficits are then known.
-/
namespace FourRestricted.Search
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {k : MoveKind} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {U T : Finset (Fin n)} {x y : Record n m} {p : Proposal G k}

/- For a bounded quantifier over sets of vertices or edges, force Lean
   to scan the supplied finset. The generic Fintype instance would first
   enumerate an entire powerset. -/
local instance (priority := high) {α : Type} {S : Finset α} {P : α → Prop} [DecidablePred P] :
    Decidable (∀ a ∈ S, P a) := decidableDforallFinset

instance legalDec (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (U : Finset (Fin n)) (x : Record n m) : Decidable (Record.Legal G 𝒞 b U x) := by
  refine decidable_of_iff
    ((∀ e, x.bits e = true → Record.Visible G U e) ∧
     (∀ v ∈ U, degree G x.bits v + x.missing v = b v) ∧
     (∀ v, degree G x.bits v + x.missing v ≤ b v) ∧
     (∀ C ∈ 𝒞, ¬∀ e ∈ C, x.bits e = true) ∧
     ((∑ v, x.missing v) = 2 ∨ (∑ v, x.missing v) = 0)) ?_
  exact ⟨fun ⟨a, c, d, e, f⟩ => ⟨a, c, d, e, f⟩,
    fun h => ⟨h.reported, h.observed, h.bound, h.avoids, h.total⟩⟩

instance stepDec (𝒞 : Cycles m) (b : Fin n → ℕ) (p : Proposal G k)
    (U : Finset (Fin n)) (x y : Record n m) : Decidable (Proposal.Step 𝒞 b p U x y) := by
  refine decidable_of_iff
    (x.missing = p.old ∧
     (∑ v, x.missing v) = 2 ∧
     (∑ v, y.missing v) = k.remaining ∧
     (x.bits p.add = false ∧ y.bits p.add = true) ∧
     (∀ e, p.drop = some e → x.bits e = true ∧ y.bits e = false) ∧
     (∀ v ∉ p.points, x.missing v = y.missing v) ∧
     (∀ e, e ≠ p.add → p.drop ≠ some e → x.bits e = y.bits e) ∧
     x.Legal G 𝒞 b U ∧ y.Legal G 𝒞 b U) ?_
  exact ⟨fun ⟨a, c, d, e, f, g, i, j, l⟩ => ⟨j, l, a, c, d, g, e, f, i⟩,
    fun h => ⟨h.fixed, h.two, h.total, h.insert, h.erase, h.outside,
      h.unchanged, h.before, h.after⟩⟩

abbrev Entries (n m : ℕ) := Finset (Finset (Fin n) × Record n m)

def layer (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (L : Entries n m) :
    (graphTables G 𝒞 b).Layer := fun T x => (T, x) ∈ L

def Consistent (G : Graph n m) (L : Entries n m) (U : Finset (Fin n)) (x : Record n m) :
    Prop := ∀ T ∈ small U 6, (T, x.restrict G T) ∈ L

instance (G : Graph n m) (L : Entries n m) (U : Finset (Fin n)) (x : Record n m) :
    Decidable (Consistent G L U x) := by
  unfold Consistent
  exact decidableDforallFinset

theorem consistent_iff (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (L : Entries n m) (U : Finset (Fin n)) (x : Record n m) :
    Consistent G L U x ↔ (graphTables G 𝒞 b).Consistent (layer G 𝒞 b L) (U := U) x := by
  constructor
  · exact fun h V hv hs => h V (mem_small.mpr ⟨hv, hs⟩)
  · intro h V hv
    exact h V (mem_small.mp hv).1 (mem_small.mp hv).2

def oldRecords (p : Proposal G k) (U : Finset (Fin n)) : Finset (Record n m) :=
  (small (visibleEdges G U) (2 * U.card)).image
    fun E => ⟨fun e => decide (e ∈ E), p.old⟩

theorem mem_oldRecords (hb : ∀ i, b i ≤ 2) (h : Proposal.Step 𝒞 b p U x y) :
    x ∈ oldRecords p U := by
  obtain ⟨⟨E, z⟩, hprod, eq⟩ := mem_image.mp (mem_records hb h.before)
  refine mem_image.mpr ⟨E, (mem_product.mp hprod).1, ?_⟩
  have ez := congrArg Record.missing eq
  change z = x.missing at ez
  rw [← h.fixed, ← ez]
  exact eq

theorem card_oldRecords (p : Proposal G k) (hu : U.card ≤ 15) :
    (oldRecords p U).card ≤ (15 * n + 1) ^ 30 := by
  have hv := (card_visibleEdges G U).trans (Nat.mul_le_mul_right n hu)
  exact card_image_le.trans ((card_small _ _).trans
    ((Nat.pow_le_pow_left (Nat.succ_le_succ hv) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left 2 hu))))

def Witness (𝒞 : Cycles m) (b : Fin n → ℕ) (L : Entries n m) (p : Proposal G k)
    (T : Finset (Fin n)) (y : Record n m) (U : Finset (Fin n)) : Prop :=
  ∃ x ∈ oldRecords p U,
    (applyMove p x y.missing).restrict G T = y ∧
    Proposal.Step 𝒞 b p U x (applyMove p x y.missing) ∧ Consistent G L U x

instance (𝒞 : Cycles m) (b : Fin n → ℕ) (L : Entries n m) (p : Proposal G k)
    (T : Finset (Fin n)) (y : Record n m) (U : Finset (Fin n)) :
    Decidable (Witness 𝒞 b L p T y U) := by
  unfold Witness
  exact decidableExistsAndFinset

def Pass (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (L : Entries n m) (k : MoveKind)
    (T : Finset (Fin n)) (y : Record n m) : Prop :=
  ∃ p ∈ proposals G k y.missing, ∀ U ∈ small univ 15, T ⊆ U → p.points ⊆ U →
    Witness 𝒞 b L p T y U

instance (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (L : Entries n m) (k : MoveKind)
    (T : Finset (Fin n)) (y : Record n m) : Decidable (Pass G 𝒞 b L k T y) := by
  unfold Pass
  exact decidableExistsAndFinset

private theorem union_small (p : Proposal G k) (ht : T.card ≤ 6) :
    (T ∪ p.points).card ≤ 15 :=
  (card_union_le _ _).trans ((Nat.add_le_add ht p.small).trans (by decide))

/-- A successful entry necessarily passes legality on its own support.
There is always at least one extension because the proposal touches at
most three vertices. -/
theorem pass_legal {L : Entries n m} (ht : T.card ≤ 6) (h : Pass G 𝒞 b L k T y) :
    y.Legal G 𝒞 b T ∧ (∑ i, y.missing i) = k.remaining := by
  obtain ⟨p, _, hw⟩ := h
  obtain ⟨x, _, he, hs, _⟩ := hw (T ∪ p.points)
    (mem_small.mpr ⟨subset_univ _, union_small p ht⟩) subset_union_left subset_union_right
  have hl := hs.after.restrict_to (T := T) subset_union_left
  rw [he] at hl
  exact ⟨hl, hs.total⟩

theorem pass_iff (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (L : Entries n m)
    (k : MoveKind) (hb : ∀ i, b i ≤ 2) (ht : T.card ≤ 6) (y : Record n m) :
    Pass G 𝒞 b L k T y ↔
      (graphTables G 𝒞 b).Pass (layer G 𝒞 b L) k (T := T) y := by
  constructor
  · rintro ⟨q, _, hw⟩
    refine ⟨q, ?_⟩
    intro V htv hp hv
    obtain ⟨w, _, he, hs, hc⟩ := hw V (mem_small.mpr ⟨subset_univ _, hv⟩) htv hp
    exact ⟨w, applyMove q w y.missing, (consistent_iff G 𝒞 b L V w).mp hc, hs, he⟩
  · rintro ⟨q, hw⟩
    change Proposal G k at q
    obtain ⟨w, z, _, hs, he⟩ := hw (T ∪ q.points) subset_union_left subset_union_right
      (union_small q ht)
    change Proposal.Step 𝒞 b q (T ∪ q.points) w z at hs
    have hz := congrArg Record.missing he
    change z.missing = y.missing at hz
    have hm := mem_proposals subset_union_right hs
    rw [hz] at hm
    refine ⟨q, hm, ?_⟩
    intro V hv htv hp
    obtain ⟨w', z', hc, hs', he'⟩ := hw V htv hp (mem_small.mp hv).2
    change Proposal.Step 𝒞 b q V w' z' at hs'
    have hz' := congrArg Record.missing he'
    change z'.missing = y.missing at hz'
    refine ⟨w', mem_oldRecords hb hs', ?_⟩
    rw [← hz', applyMove_eq hs']
    exact ⟨he', hs', (consistent_iff G 𝒞 b L V w').mpr hc⟩

end FourRestricted.Search
