-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Search

@[expose] public section

/-!
Explicit polynomial bounds for the table algorithm.

We count iterations of the finite searches at every level of nesting,
including a full linear scan of the old table for each restriction.
A successful lookup or an early rejection can only shorten these scans.
The counts concern candidates and table comparisons, not bit operations.
-/
namespace FourRestricted.Search
open TriangleFree Finset

variable {n m : ℕ} (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)

def tableBound (n : ℕ) := (n + 1) ^ 6 * recordBound n 6

theorem card_supports (n k : ℕ) :
    (small (univ : Finset (Fin n)) k).card ≤ (n + 1) ^ k := by
  simpa using card_small (univ : Finset (Fin n)) k

theorem card_init (x : Record n m) : (init G x).card ≤ (n + 1) ^ 6 :=
  card_image_le.trans (card_supports n 6)

theorem card_update (L : Entries n m) :
    (update G 𝒞 b L).card ≤ tableBound n := by
  refine le_trans (card_biUnion_le_card_mul _ _ (recordBound n 6) ?_)
    (Nat.mul_le_mul_right _ (card_supports n 6))
  intro T ht
  exact card_image_le.trans ((card_filter_le _ _).trans (card_records G (mem_small.mp ht).2))

theorem card_scan (x : Record n m) (i : ℕ) :
    (scan G 𝒞 b x i).1.card ≤ tableBound n := by
  induction i with
  | zero =>
    rw [scan]
    refine (card_init G x).trans ?_
    have hpos : 0 < recordBound n 6 := Nat.mul_pos
      (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
    exact Nat.le_mul_of_pos_right _ hpos
  | succ i ih =>
    rw [scan]
    dsimp only
    split
    · exact ih
    · exact card_update G 𝒞 b _

/-- Count a visit to each entry of a finite search and the cost of all
subordinate loops at this entry. -/
def visits {α : Type} (S : Finset α) (f : α → ℕ) : ℕ :=
  ∑ x ∈ S, (1 + f x)

theorem visits_le {α : Type} {S : Finset α} {f : α → ℕ} {a c : ℕ}
    (hs : S.card ≤ a) (hf : ∀ x ∈ S, f x ≤ c) :
    visits S f ≤ a * (1 + c) := by
  have h := sum_le_card_nsmul S (fun x => 1 + f x) (1 + c)
    (fun x hx => Nat.add_le_add_left (hf x hx) _)
  rw [smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ hs)

/-- For each proposal, visit every extension support. For each old edge
candidate visit all small restrictions and compare each with every old
table entry. Even supports that fail the containment test are charged. -/
def passVisits (L : Entries n m) (k : MoveKind) (y : Record n m) : ℕ :=
  visits (proposals G k y.missing) fun p =>
    visits (small univ 15) fun U =>
      visits (oldRecords p U) fun _ =>
        visits (small U 6) fun _ => L.card

def passBound (n m : ℕ) : ℕ :=
  m * (m + 1) * (1 + (n + 1) ^ 15 * (1 + (15 * n + 1) ^ 30 *
    (1 + 16 ^ 6 * (1 + tableBound n))))

theorem passVisits_le {L : Entries n m} (hl : L.card ≤ tableBound n)
    (k : MoveKind) (y : Record n m) :
    passVisits G L k y ≤ passBound n m := by
  refine visits_le (card_proposals G k y.missing) fun p _ => ?_
  refine visits_le (card_supports n 15) fun U hu => ?_
  have h := (mem_small.mp hu).2
  refine visits_le (card_oldRecords p h) fun _ _ => ?_
  exact visits_le ((card_small U 6).trans (Nat.pow_le_pow_left (Nat.succ_le_succ h) 6))
    (fun _ _ => hl)

def closeVisits (L : Entries n m) : ℕ :=
  visits (records G ∅) (passVisits G L .final)

def updateVisits (L : Entries n m) : ℕ :=
  visits (small univ 6) fun T =>
    visits (records G T) (passVisits G L .neutral)

def closeBound (n m : ℕ) := recordBound n 0 * (1 + passBound n m)

def updateBound (n m : ℕ) :=
  (n + 1) ^ 6 * (1 + recordBound n 6 * (1 + passBound n m))

theorem closeVisits_le {L : Entries n m} (hl : L.card ≤ tableBound n) :
    closeVisits G L ≤ closeBound n m :=
  visits_le (card_records G (U := ∅) (k := 0) le_rfl) fun y _ => passVisits_le G hl .final y

theorem updateVisits_le {L : Entries n m} (hl : L.card ≤ tableBound n) :
    updateVisits G L ≤ updateBound n m :=
  visits_le (card_supports n 6) fun _ ht =>
    visits_le (card_records G (mem_small.mp ht).2) fun y _ => passVisits_le G hl .neutral y

def scanVisits (x : Record n m) : ℕ → ℕ
  | 0 => (small (univ : Finset (Fin n)) 6).card + closeVisits G (init G x)
  | i + 1 =>
    let state := scan G 𝒞 b x i
    scanVisits x i + if state.2 then 0 else
      updateVisits G state.1 + closeVisits G (update G 𝒞 b state.1)

def scanBound (n m i : ℕ) :=
  (n + 1) ^ 6 + closeBound n m + i * (updateBound n m + closeBound n m)

theorem scanVisits_le (x : Record n m) (i : ℕ) :
    scanVisits G 𝒞 b x i ≤ scanBound n m i := by
  induction i with
  | zero =>
    rw [scanVisits, scanBound, Nat.zero_mul, Nat.add_zero]
    exact Nat.add_le_add (card_supports n 6) (closeVisits_le G (card_scan G 𝒞 b x 0))
  | succ i ih =>
    rw [scanVisits, scanBound, Nat.succ_mul, ← Nat.add_assoc]
    refine Nat.add_le_add ih ?_
    split
    · exact Nat.zero_le _
    · exact Nat.add_le_add (updateVisits_le G (card_scan G 𝒞 b x i))
        (closeVisits_le G (card_update G 𝒞 b _))

theorem runVisits_le (M : Word m) :
    scanVisits G 𝒞 b (Record.start b G M) (2 * n) ≤ scanBound n m (2 * n) :=
  scanVisits_le G 𝒞 b _ _

end FourRestricted.Search
