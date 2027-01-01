-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.LocalPreservation

@[expose] public section

/-! Soundness of the six-star tables. The algorithm refers only to the
records and moves. A reading by gates and a dual certificate enter the
proof for a no-instance, but are never queried in the table test. -/

namespace FourRestricted
open TriangleFree.Dual

inductive MoveKind where
  | neutral
  | final

/-- A proposal includes the move and the old deficit vector. Records are
indexed by their observed stars. The relation `step` checks legality of
both records and the specified change on their common set of stars. -/
structure SparseTables (ι : Type*) where
  Record : Finset ι → Type*
  restrict : ∀ {U T : Finset ι}, T ⊆ U → Record U → Record T
  Proposal : MoveKind → Type*
  points : ∀ {k}, Proposal k → Finset ι
  small : ∀ {k} (p : Proposal k), (points p).card ≤ 3
  step : ∀ {k}, Proposal k → ∀ {U}, Record U → Record U → Prop

namespace SparseTables
variable {ι : Type*} (P : SparseTables ι)

abbrev Layer := ∀ U, P.Record U → Prop

/-- All small restrictions of an old record must occur at the same level. -/
def Consistent (L : P.Layer) {U} (x : P.Record U) : Prop :=
  ∀ T, ∀ h : T ⊆ U, T.card ≤ 6 → L T (P.restrict h x)

/-- Choose the proposal *before* testing every extension U. The witnesses
on different extensions are not required to agree with one another. -/
def Pass (L : P.Layer) (k : MoveKind) {T} (y : P.Record T) : Prop :=
  ∃ p : P.Proposal k, ∀ U, ∀ h : T ⊆ U, P.points p ⊆ U → U.card ≤ 15 →
    ∃ x' y' : P.Record U,
      P.Consistent L x' ∧ P.step p x' y' ∧ P.restrict h y' = y

/-- The neutral levels start with all restrictions of the given matching. -/
def level [Fintype ι] (M : P.Record Finset.univ) : ℕ → P.Layer
  | 0 => fun T x => T.card ≤ 6 ∧ x = P.restrict (Finset.subset_univ T) M
  | i + 1 => fun T y => T.card ≤ 6 ∧ P.Pass (level M i) .neutral y

/-- The decision test up to a given number of neutral moves. -/
def Accepts [Fintype ι] (M : P.Record Finset.univ) (limit : ℕ) : Prop :=
  ∃ i ≤ limit, ∃ y : P.Record ∅, P.Pass (P.level M i) .final y

/-- Two restriction properties suffice for completeness. They are
independent of the dual certificate used for soundness. -/
structure Hereditary : Prop where
  comp : ∀ {U T V : Finset ι} (h : T ⊆ U) (g : U ⊆ V) (x : P.Record V),
    P.restrict h (P.restrict g x) = P.restrict (h.trans g) x
  step : ∀ {k} {p : P.Proposal k} {V} {x y : P.Record V}, P.step p x y →
    ∀ {U} (h : U ⊆ V), P.points p ⊆ U →
      P.step p (P.restrict h x) (P.restrict h y)

section Completeness
variable {P} [Fintype ι]

theorem pass_of_step (h : P.Hereditary) {L : P.Layer} {x y : P.Record Finset.univ}
    (hx : P.Consistent L x) {k} {p : P.Proposal k} (hxy : P.step p x y) (T : Finset ι) :
    P.Pass L k (P.restrict (Finset.subset_univ T) y) := by
  refine ⟨p, fun U ht hp _ => ?_⟩
  let hu := Finset.subset_univ U
  refine ⟨P.restrict hu x, P.restrict hu y, ?_, h.step hxy hu hp, h.comp ht hu y⟩
  intro V hv hc
  rw [h.comp hv hu x]
  exact hx V (hv.trans hu) hc

/-- Any genuine run of neutral moves followed by an insertion supplies
positive witnesses for the tables, regardless of the choice of supports. -/
theorem accepts_of_run (h : P.Hereditary) (x : ℕ → P.Record Finset.univ)
    {limit i : ℕ} (hi : i ≤ limit)
    (neutral : ∀ j < i, ∃ p : P.Proposal .neutral, P.step p (x j) (x (j + 1)))
    {p : P.Proposal .final} {y : P.Record Finset.univ} (last : P.step p (x i) y) :
    P.Accepts (x 0) limit := by
  have invariant : ∀ j ≤ i, P.Consistent (P.level (x 0) j) (x j) := by
    intro j
    induction j with
    | zero => exact fun _ _ _ hc => ⟨hc, rfl⟩
    | succ j ih =>
      intro hj T _ hc
      obtain ⟨q, hq⟩ := neutral j hj
      exact ⟨hc, pass_of_step h (ih (Nat.le_of_succ_le hj)) hq T⟩
  exact ⟨i, hi, _, pass_of_step h (invariant i le_rfl) last ∅⟩

end Completeness

variable [DecidableEq ι] {n m : ℕ}

/-- An arbitrary assignment outside the gates read by a record is harmless.
The words on the gates read must be invariant under restrictions that
retain the entire support of the gate. -/
structure Reading (n m : ℕ) where
  support : Fin n → Finset ι
  small : ∀ v, (support v).card ≤ 3
  words : ∀ {U}, P.Record U → Assignment n m
  stable : ∀ {U T} (h : T ⊆ U) (x : P.Record U) (v), support v ⊆ T →
    words (P.restrict h x) v = words x v
  blocks : ∀ {k}, P.Proposal k → Finset (Fin n)
  few : ∀ {k} (p : P.Proposal k), (blocks p).card ≤ 2

variable {P} (G : P.Reading n m)

def Reading.read (U : Finset ι) : Finset (Fin n) :=
  Finset.univ.filter fun v => G.support v ⊆ U

@[simp] theorem Reading.mem_read {U : Finset ι} {v : Fin n} :
    v ∈ G.read U ↔ G.support v ⊆ U := by simp [Reading.read]

theorem Reading.read_mono {T U : Finset ι} (h : T ⊆ U) : G.read T ⊆ G.read U :=
  fun _ hv => G.mem_read.mpr ((G.mem_read.mp hv).trans h)

variable {K : Type*} [Field K] [LinearOrder K]
    {W : Wires n m} {S : Domain n m} {F : Table n m K} {R : Family n m}

/-- Graph-specific obligations for the interpretation of a move. Only
the slack gate z carries a value. The checked transition needs to induce
paired changes only when all affected block supports are present. -/
structure Interpretation (W : Wires n m) (S : Domain n m) (F : Table n m K) where
  z : Fin n
  empty : G.support z = ∅
  zero : ∀ v, v ≠ z → ∀ X, F v X = 0
  effect : ∀ {k} (p : P.Proposal k) {U} {x y : P.Record U},
    P.points p ⊆ U → (∀ v ∈ G.blocks p, G.support v ⊆ U) → P.step p x y →
    PairedChange W (G.read U) (G.words x) (G.words y) ∧
    (∀ v ∈ G.read U, G.words y v ∈ S v) ∧
    ((k = .neutral ∧ F z (G.words y z) = F z (G.words x z)) ∨
     (k = .final ∧ F z (G.words x z) < F z (G.words y z)))

variable {G} {C : Certificate W S F R} {L : P.Layer}

/-- Every entry of a layer satisfies the two local certificate conditions. -/
def Sound (G : P.Reading n m) (C : Certificate W S F R) (L : P.Layer) : Prop :=
  ∀ T x, L T x → LocalInvariant C (G.read T) (G.words x)

theorem restrict_invariant {U T} (h : T ⊆ U) {x : P.Record U}
    (hx : LocalInvariant C (G.read U) (G.words x)) :
    LocalInvariant C (G.read T) (G.words (P.restrict h x)) :=
  (hx.restrict (G.read_mono h)).congr fun v hv =>
    (G.stable h x v (G.mem_read.mp hv)).symm

/-- A single old witness on U satisfies the invariant simultaneously on
all its gates, even when U has more than six stars. -/
theorem invariant_of_consistent (hl : Sound G C L) {U} {x : P.Record U}
    (hx : P.Consistent L x) : LocalInvariant C (G.read U) (G.words x) := by
  apply localInvariant_of_pairs
  intro v hv w hw
  let T := G.support v ∪ G.support w
  have ht : T ⊆ U := Finset.union_subset (G.mem_read.mp hv) (G.mem_read.mp hw)
  have hc : T.card ≤ 6 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (G.small v) (G.small w))
  have hi := hl T _ (hx T ht hc)
  have hi' : LocalInvariant C (G.read T) (G.words x) :=
    hi.congr fun g hg => G.stable ht x g (G.mem_read.mp hg)
  have hv' : v ∈ G.read T := G.mem_read.mpr Finset.subset_union_left
  have hw' : w ∈ G.read T := G.mem_read.mpr Finset.subset_union_right
  exact hi'.restrict (Finset.insert_subset_iff.mpr ⟨hv', Finset.singleton_subset_iff.mpr hw'⟩)

/-- For a fixed proposal we can cover the two queried gates, all incident
vertices and the two affected blocks using at most 6 + 3 + 2·3 stars. -/
theorem Reading.extension (G : P.Reading n m) {T : Finset ι} (ht : T.card ≤ 6)
    {k} (p : P.Proposal k) :
    ∃ U : Finset ι, T ⊆ U ∧ P.points p ⊆ U ∧ U.card ≤ 15 ∧
      ∀ v ∈ G.blocks p, G.support v ⊆ U := by
  let X := (G.blocks p).biUnion G.support
  let V := T ∪ P.points p
  have hx : X.card ≤ 6 := (Finset.card_biUnion_le_card_mul (G.blocks p)
    G.support 3 (fun v _ => G.small v)).trans (Nat.mul_le_mul_right 3 (G.few p))
  have hv : V.card ≤ 9 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ht (P.small p))
  have hV : V ⊆ V ∪ X := Finset.subset_union_left
  refine ⟨V ∪ X, Finset.subset_union_left.trans hV, Finset.subset_union_right.trans hV,
    (Finset.card_union_le _ _).trans (Nat.add_le_add hv hx), ?_⟩
  intro v hmem i hi
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨v, hmem, hi⟩))

theorem Interpretation.value (I : Interpretation G W S F) {U} (x : P.Record U) :
    ∑ v ∈ G.read U, F v (G.words x v) = F I.z (G.words x I.z) := by
  have hz : I.z ∈ G.read U := G.mem_read.mpr (by rw [I.empty]; exact Finset.empty_subset _)
  exact Finset.sum_eq_single_of_mem I.z hz (fun v _ hv => I.zero v hv _)

variable [IsStrictOrderedRing K]

/-- Every passing move is neutral and preserves the invariant. The
extension used in this proof depends on the proposal chosen by Pass. -/
theorem pass_sound (I : Interpretation G W S F) (rows : ∀ r ∈ R, IsRow W r)
    (hl : Sound G C L) {T} (ht : T.card ≤ 6) {k} {y : P.Record T}
    (hy : P.Pass L k y) :
    k = .neutral ∧ LocalInvariant C (G.read T) (G.words y) := by
  obtain ⟨p, hp⟩ := hy
  obtain ⟨U, hT, hP, hsize, hblocks⟩ := G.extension ht p
  obtain ⟨a, b, hold, hstep, rfl⟩ := hp U hT hP hsize
  obtain ⟨paired, accepted, change⟩ := I.effect p hP hblocks hstep
  obtain ⟨hne, heq⟩ := local_preservation C rows paired
    (invariant_of_consistent hl hold) accepted
  rw [I.value b, I.value a] at hne heq
  have neutral := change.resolve_right (fun hf => hf.2.not_ge hne)
  exact ⟨neutral.1, restrict_invariant hT (heq neutral.2).1⟩

variable [Fintype ι] {M : P.Record Finset.univ}

theorem level_sound (I : Interpretation G W S F) (rows : ∀ r ∈ R, IsRow W r)
    (hm : Tight C (G.words M)) (i : ℕ) : Sound G C (P.level M i) := by
  induction i with
  | zero =>
    intro T x hx
    obtain ⟨_, rfl⟩ := hx
    exact restrict_invariant _ (localInvariant_of_tight hm _)
  | succ i ih =>
    intro T y hy
    exact (pass_sound I rows ih hy.1 hy.2).2

/-- No final test can succeed at any level, even beyond the 2n levels
used by the decision algorithm. -/
theorem no_final_insertion (I : Interpretation G W S F) (rows : ∀ r ∈ R, IsRow W r)
    (hm : Tight C (G.words M)) (i : ℕ) (y : P.Record ∅) :
    ¬ P.Pass (P.level M i) .final y := by
  intro hy
  have he := (pass_sound I rows (level_sound I rows hm i)
    (by simp : (∅ : Finset ι).card ≤ 6) hy).1
  cases he

/-- The given certificate precludes acceptance for every time bound. -/
theorem rejects (I : Interpretation G W S F) (rows : ∀ r ∈ R, IsRow W r)
    (hm : Tight C (G.words M)) (limit : ℕ) : ¬ P.Accepts M limit := by
  rintro ⟨i, _, y, hy⟩
  exact no_final_insertion I rows hm i y hy

end SparseTables
end FourRestricted
