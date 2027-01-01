-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Raw

@[expose] public section

/-! Path consistency for binary constraints over Bool. We keep a table
of compatible ordered pairs. A pair is removed if for some third
position neither bit supports it. Every solution survives each round. -/
namespace FourRestricted.Raw.BitSAT

abbrev Lit := ℕ × Bool
abbrev Entry := Lit × Lit
abbrev Table := List Entry

def lit (xs : List Bool) (i : ℕ) : Lit := (i, xs.getD i false)

def Valid (R : Table) (xs : List Bool) : Prop :=
  ∀ i < xs.length, ∀ j < xs.length, (lit xs i,lit xs j) ∈ R

def agrees (R : Table) (x z : Lit) : Bool :=
  decide ((x,z) ∈ R) && decide ((z,x) ∈ R) && decide ((z,z) ∈ R)

def fits (R : Table) (p : Entry) (z : Lit) : Bool :=
  agrees R p.1 z && agrees R p.2 z

def prune (n : ℕ) (R : Table) : Table :=
  R.filter fun p => (List.range n).all fun k =>
    fits R p (k,false) || fits R p (k,true)

def close (n : ℕ) (R : Table) : Table :=
  (prune n)^[R.length] R

variable {n : ℕ} {R : Table} {xs : List Bool} {i j : ℕ}

theorem agrees_iff {x z : Lit} :
    agrees R x z = true ↔ (x,z) ∈ R ∧ (z,x) ∈ R ∧ (z,z) ∈ R := by
  simp [agrees,and_assoc]

theorem Valid.agrees (h : Valid R xs) (hi : i < xs.length) (hj : j < xs.length) :
    agrees R (lit xs i) (lit xs j) = true :=
  agrees_iff.mpr ⟨h i hi j hj,h j hj i hi,h j hj j hj⟩

theorem mem_prune {p : Entry} :
    p ∈ prune n R ↔ p ∈ R ∧ ∀ k < n, ∃ b, fits R p (k,b) = true := by
  simp only [prune,List.mem_filter,List.all_eq_true,List.mem_range,Bool.or_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro h k hk
    rcases h k hk with a|a
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
  · intro h k hk
    obtain ⟨b,hb⟩ := h k hk
    cases b
    · exact .inl hb
    · exact .inr hb

theorem Valid.prune (h : Valid R xs) (len : xs.length = n) :
    Valid (BitSAT.prune n R) xs := by
  intro i hi j hj
  refine mem_prune.mpr ⟨h i hi j hj,?_⟩
  intro k hk
  have hk' : k < xs.length := len.symm ▸ hk
  exact ⟨xs.getD k false,Bool.and_eq_true_iff.mpr ⟨h.agrees hi hk',h.agrees hj hk'⟩⟩

theorem Valid.close (h : Valid R xs) (len : xs.length = n) :
    Valid (BitSAT.close n R) xs := by
  unfold BitSAT.close
  generalize R.length = k
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.prune len

theorem prune_sublist (n : ℕ) (R : Table) (k : ℕ) :
    ((prune n)^[k] R).Sublist R := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist.trans ih

theorem Valid.of_close (h : Valid (BitSAT.close n R) xs) : Valid R xs :=
  fun i hi j hj => (prune_sublist _ _ _).subset (h i hi j hj)

private theorem stationary (n : ℕ) (R : Table) (k : ℕ) (bound : R.length ≤ k) :
    prune n ((prune n)^[k] R) = (prune n)^[k] R := by
  induction k generalizing R with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
    subst R
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have sub : (prune n R).Sublist R := List.filter_sublist
    by_cases small : (prune n R).length ≤ k
    · exact ih _ small
    have eq := sub.eq_of_length_le (by omega)
    rw [eq,Function.iterate_fixed eq,eq]

theorem close_fixed (n : ℕ) (R : Table) : prune n (close n R) = close n R :=
  stationary n R _ le_rfl

end FourRestricted.Raw.BitSAT
