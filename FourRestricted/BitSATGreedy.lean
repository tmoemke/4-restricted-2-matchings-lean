-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSATPrune

@[expose] public section

/-! A path-consistent nonempty Boolean table allows greedy extension.
If each bit were ruled out, a position ruling out false and a position
ruling out true would form a pair with no support. -/
namespace FourRestricted.Raw.BitSAT

def accept (R : Table) (xs : List Bool) (b : Bool) : Bool :=
  let z := (xs.length,b)
  decide ((z,z) ∈ R) && (List.range xs.length).all (fun i => agrees R (lit xs i) z)

def grow (R : Table) (xs : List Bool) : List Bool :=
  xs ++ [accept R xs true]

def greedy (n : ℕ) (R : Table) : List Bool := (grow R)^[n] []

def solve (n : ℕ) (R : Table) : List Bool := greedy n (close n R)

variable {n : ℕ} {R : Table} {xs : List Bool} {i : ℕ} {b : Bool}

theorem accept_iff : accept R xs b = true ↔
    ((xs.length,b),(xs.length,b)) ∈ R ∧
      ∀ i < xs.length, agrees R (lit xs i) (xs.length,b) = true := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]

theorem reject (pos : 0 < xs.length) (h : accept R xs b ≠ true) :
    ∃ i < xs.length, agrees R (lit xs i) (xs.length,b) ≠ true := by
  by_contra! hno
  exact h (accept_iff.mpr ⟨(agrees_iff.mp (hno 0 pos)).2.2,hno⟩)

theorem Valid.extend (h : Valid R xs) (fixed : BitSAT.prune n R = R) (room : xs.length < n)
    (sat : ∃ ys, Valid R ys ∧ ys.length = n) : ∃ b, accept R xs b = true := by
  by_cases pos : 0 < xs.length
  · by_contra! no
    obtain ⟨i,hi,neg⟩ := reject pos (no false)
    obtain ⟨j,hj,pos'⟩ := reject pos (no true)
    have pair : (lit xs i,lit xs j) ∈ BitSAT.prune n R := fixed.symm ▸ h i hi j hj
    obtain ⟨b,hb⟩ := (mem_prune.mp pair).2 xs.length room
    have both := Bool.and_eq_true_iff.mp hb
    cases b
    · exact neg both.1
    · exact pos' both.2
  obtain ⟨ys,hy,len⟩ := sat
  have inside : xs.length < ys.length := len.symm ▸ room
  exact ⟨ys.getD xs.length false,accept_iff.mpr
    ⟨hy _ inside _ inside,fun i hi => (pos (Nat.zero_lt_of_lt hi)).elim⟩⟩

private theorem lit_append (hi : i < xs.length) : lit (xs ++ [b]) i = lit xs i := by
  simp only [lit,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

private theorem lit_last : lit (xs ++ [b]) xs.length = (xs.length,b) := by
  simp [lit,List.getD_eq_getElem?_getD]

theorem Valid.append (h : Valid R xs) (yes : accept R xs b = true) :
    Valid R (xs ++ [b]) := by
  obtain ⟨self,all⟩ := accept_iff.mp yes
  intro i hi j hj
  simp only [List.length_append,List.length_cons,List.length_nil] at hi hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with i'|rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with j'|rfl
  · rw [lit_append i',lit_append j']
    exact h i i' j j'
  · rw [lit_append i',lit_last]
    exact (agrees_iff.mp (all i i')).1
  · rw [lit_append j',lit_last]
    exact (agrees_iff.mp (all j j')).2.1
  · rw [lit_last]
    exact self

theorem Valid.grow (h : Valid R xs) (fixed : BitSAT.prune n R = R) (room : xs.length < n)
    (sat : ∃ ys, Valid R ys ∧ ys.length = n) : Valid R (BitSAT.grow R xs) := by
  apply h.append
  obtain ⟨b,hb⟩ := h.extend fixed room sat
  cases b
  · cases e : accept R xs true <;> assumption
  · rwa [hb]

theorem greedy_length (n : ℕ) (R : Table) : (greedy n R).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold greedy at *
    rw [Function.iterate_succ_apply']
    simp [grow,ih]

theorem greedy_valid (fixed : BitSAT.prune n R = R) (sat : ∃ ys, Valid R ys ∧ ys.length = n)
    (k : ℕ) (bound : k ≤ n) : Valid R (greedy k R) := by
  induction k with
  | zero =>
    intro i hi
    exact (Nat.not_lt_zero i hi).elim
  | succ k ih =>
    unfold greedy
    rw [Function.iterate_succ_apply']
    exact (ih (by omega)).grow fixed (by rw [greedy_length]; exact bound) sat

theorem solve_spec (sat : ∃ ys, Valid R ys ∧ ys.length = n) :
    Valid R (solve n R) ∧ (solve n R).length = n := by
  obtain ⟨ys,h,len⟩ := sat
  exact ⟨(greedy_valid (close_fixed n R) ⟨ys,h.close len,len⟩ n le_rfl).of_close,
    greedy_length _ _⟩

end FourRestricted.Raw.BitSAT
