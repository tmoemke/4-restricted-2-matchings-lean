-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.SearchPass

@[expose] public section

/-!
Executable six-star table algorithm. At each iteration there is one
materialized finset of entries. A new level scans the previous one for
membership, so a restriction lookup never reruns an earlier level.
-/
namespace FourRestricted.Search
open TriangleFree Finset

variable {n m : ℕ}

def init (G : Graph n m) (x : Record n m) : Entries n m :=
  (small univ 6).image fun T => (T, x.restrict G T)

def updateAt (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (L : Entries n m)
    (T : Finset (Fin n)) : Entries n m :=
  ((records G T).filter fun y =>
    (∑ i, y.missing i) = 2 ∧ y.Legal G 𝒞 b T ∧ Pass G 𝒞 b L .neutral T y).image
      (Prod.mk T)

def update (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (L : Entries n m) : Entries n m :=
  (small univ 6).biUnion (updateAt G 𝒞 b L)

def close (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (L : Entries n m) : Bool :=
  decide (∃ y ∈ records G ∅, (∑ i, y.missing i) = 0 ∧ Pass G 𝒞 b L .final ∅ y)

/-- One initial scan for final insertions, then at most i neutral updates.
Once a final insertion succeeds the state stays fixed. -/
def scan (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (x : Record n m) :
    ℕ → Entries n m × Bool
  | 0 =>
    let L := init G x
    (L, close G 𝒞 b L)
  | i + 1 =>
    let state := scan G 𝒞 b x i
    if state.2 then state else
      let L := update G 𝒞 b state.1
      (L, close G 𝒞 b L)

def run (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m) : Bool :=
  (scan G 𝒞 b (Record.start b G M) (2 * n)).2

variable (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)

theorem init_eq (x : Record n m) :
    layer G 𝒞 b (init G x) = (graphTables G 𝒞 b).level x 0 := by
  funext T y
  change Record n m at y
  apply propext
  change (T, y) ∈ init G x ↔ T.card ≤ 6 ∧ y = x.restrict G T
  constructor
  · intro hm
    obtain ⟨U, hu, eq⟩ := mem_image.mp hm
    obtain ⟨rfl, e⟩ := Prod.mk.inj eq
    exact ⟨(mem_small.mp hu).2, e.symm⟩
  · rintro ⟨ht, rfl⟩
    exact mem_image.mpr ⟨T, mem_small.mpr ⟨subset_univ _, ht⟩, rfl⟩

theorem update_eq (hb : ∀ i, b i ≤ 2) (L : Entries n m) (T : Finset (Fin n)) (y : Record n m) :
    (T, y) ∈ update G 𝒞 b L ↔ T.card ≤ 6 ∧
      (graphTables G 𝒞 b).Pass (layer G 𝒞 b L) .neutral (T := T) y := by
  constructor
  · intro hm
    obtain ⟨U, hu, he⟩ := mem_biUnion.mp hm
    obtain ⟨w, hw, eq⟩ := mem_image.mp he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have ht := (mem_small.mp hu).2
    exact ⟨ht, (pass_iff G 𝒞 b L .neutral hb ht w).mp (mem_filter.mp hw).2.2.2⟩
  · rintro ⟨ht, hp⟩
    have pass := (pass_iff G 𝒞 b L .neutral hb ht y).mpr hp
    obtain ⟨hl, hm⟩ := pass_legal ht pass
    refine mem_biUnion.mpr ⟨T, mem_small.mpr ⟨subset_univ _, ht⟩, ?_⟩
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_records hb hl, hm, hl, pass⟩, rfl⟩

theorem close_iff (hb : ∀ i, b i ≤ 2) (L : Entries n m) :
    close G 𝒞 b L = true ↔
      ∃ y : Record n m, (graphTables G 𝒞 b).Pass (layer G 𝒞 b L) .final (T := ∅) y := by
  have ht : (∅ : Finset (Fin n)).card ≤ 6 := by simp
  rw [close, decide_eq_true_eq]
  constructor
  · rintro ⟨y, _, _, hp⟩
    exact ⟨y, (pass_iff G 𝒞 b L .final hb ht y).mp hp⟩
  · rintro ⟨y, hy⟩
    have hp := (pass_iff G 𝒞 b L .final hb ht y).mpr hy
    obtain ⟨hl, hm⟩ := pass_legal ht hp
    exact ⟨y, mem_records hb hl, hm, hp⟩

private theorem update_level (hb : ∀ i, b i ≤ 2) (x : Record n m) {i : ℕ} {L : Entries n m}
    (h : layer G 𝒞 b L = (graphTables G 𝒞 b).level x i) :
    layer G 𝒞 b (update G 𝒞 b L) = (graphTables G 𝒞 b).level x (i + 1) := by
  funext T y
  apply propext
  have eq := update_eq G 𝒞 b hb L T y
  rw [h] at eq
  exact eq

private theorem accepts_succ (x : Record n m) (i : ℕ) :
    (graphTables G 𝒞 b).Accepts x (i + 1) ↔
    (graphTables G 𝒞 b).Accepts x i ∨
    ∃ y : Record n m, (graphTables G 𝒞 b).Pass
      ((graphTables G 𝒞 b).level x (i + 1)) .final (T := ∅) y := by
  constructor
  · rintro ⟨j, hj, h⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · exact .inr h
    · exact .inl ⟨j, Nat.le_of_lt_succ lt, h⟩
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, Nat.le.step hj, h⟩
    · exact ⟨i + 1, le_rfl, h⟩

theorem scan_spec (hb : ∀ i, b i ≤ 2) (x : Record n m) (i : ℕ) :
    ((scan G 𝒞 b x i).2 = true ↔ (graphTables G 𝒞 b).Accepts x i) ∧
    ((scan G 𝒞 b x i).2 = false →
      layer G 𝒞 b (scan G 𝒞 b x i).1 = (graphTables G 𝒞 b).level x i) := by
  induction i with
  | zero =>
    rw [scan]
    refine ⟨?_, fun _ => init_eq G 𝒞 b x⟩
    change close G 𝒞 b (init G x) = true ↔ _
    rw [close_iff G 𝒞 b hb, init_eq]
    constructor
    · exact fun h => ⟨0, le_rfl, h⟩
    · rintro ⟨i, hi, h⟩
      have e := Nat.eq_zero_of_le_zero hi
      subst i
      exact h
  | succ i ih =>
    rw [scan, accepts_succ]
    dsimp only
    by_cases h : (scan G 𝒞 b x i).2 = true
    · rw [ite_eq_left h]
      exact ⟨iff_of_true h (.inl (ih.1.mp h)), fun hf => (Bool.false_ne_true (hf.symm.trans h)).elim⟩
    rw [ite_eq_right h]
    have hn := mt ih.1.mpr h
    have hu := update_level G 𝒞 b hb x (ih.2 (Bool.eq_false_of_not_eq_true h))
    refine ⟨?_, fun _ => hu⟩
    dsimp only
    rw [close_iff G 𝒞 b hb, hu, or_iff_right hn]

theorem run_iff (M : Word m) (hb : ∀ i, b i ≤ 2) :
    run G 𝒞 b M = true ↔
      (graphTables G 𝒞 b).Accepts (Record.start b G M) (2 * n) :=
  (scan_spec G 𝒞 b hb (Record.start b G M) (2 * n)).1

end FourRestricted.Search
