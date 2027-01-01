-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.LPJoint

@[expose] public section

namespace FourRestricted.LP
open TriangleFree Finset

variable {n m ℓ t : ℕ} {G : Graph n m} {b : Fin n → ℕ} {𝒞 : Cycles m} {M : Word m}
    {U T : Finset (Fin n)}

open scoped Classical

/-- The checks use just the reported names. A move can be checked on
any common set of stars containing its endpoints. This includes the
endpoint check itself. Stars off the move must be unchanged whenever
both are present, even if neither deficit vector has been reported. -/
structure Valid (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m)
    (ℓ : ℕ) {I : Finset (Name n)} (a : Joint G b ℓ I) : Prop where
  initialDeficit : Name.deficit 0 ∈ I → Has a (.deficit 0) (Record.start b G M).missing
  initialStar : ∀ v, Name.star 0 v ∈ I → Has a (.star 0 v) (selectedStar G M v)
  legal : ∀ t U, frame t U ⊆ I → ∃ x, Reports a t U x ∧ Record.Legal G 𝒞 b U x
  step : ∀ t U, pair t U ⊆ I → ∀ p : Proposal G (phase ℓ t), Specifies a t p → p.points ⊆ U →
    ∃ x y, Reports a t U x ∧ Reports a (t + 1) U y ∧ Proposal.Step 𝒞 b p U x y
  outside : ∀ (t : ℕ) (v : Fin n) (e : Fin m) (d : Option (Fin m)) (s r : Finset (Fin m)),
    Has a (.move t) (e, d) → Has a (.star t v) s → Has a (.star (t + 1) v) r →
    v ∉ endpoints G e ∪ d.elim ∅ (endpoints G) → s = r

abbrev Mass (G : Graph n m) (b : Fin n → ℕ) (ℓ : ℕ) (K : Type := ℚ) :=
  ∀ I : Row n ℓ, Joint G b ℓ I.val → K

def empty (G : Graph n m) (b : Fin n → ℕ) (ℓ : ℕ) :
    Joint G b ℓ (emptyRow n ℓ).val :=
  fun i => False.elim (notMem_empty i.val i.property)

def weight {K : Type} (μ : Mass G b ℓ K) : K := μ (emptyRow n ℓ) (empty G b ℓ)

variable {K : Type} [Field K] [LinearOrder K]

/-- Homogeneous linear constraints on the finite vector μ. The
predicate excluding a label is independent of every LP variable. -/
structure Law (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m)
    (ℓ : ℕ) (μ : Mass G b ℓ K) : Prop where
  nonneg : ∀ I a, 0 ≤ μ I a
  zero : ∀ I a, ¬ Valid G 𝒞 b M ℓ a → μ I a = 0
  marginal : ∀ (I J : Row n ℓ) (sub : J.val ⊆ I.val) c,
    μ J c = ∑ a, if proj sub a = c then μ I a else 0

def FeasibleOver (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m) (ℓ : ℕ) : Prop :=
  ∃ μ : Mass G b ℓ K, Law G 𝒞 b M ℓ μ ∧ weight μ = 1

abbrev Feasible (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m) (ℓ : ℕ) : Prop :=
  FeasibleOver ℚ G 𝒞 b M ℓ

namespace Law
variable {μ : Mass G b ℓ K} {I J : Row n ℓ} {a : Joint G b ℓ I.val} {c : Joint G b ℓ J.val}

theorem valid (h : Law G 𝒞 b M ℓ μ) (ha : 0 < μ I a) : Valid G 𝒞 b M ℓ a := by
  by_contra bad
  exact ha.ne' (h.zero I a bad)

theorem extend (h : Law G 𝒞 b M ℓ μ) (hc : 0 < μ J c) (sub : J.val ⊆ I.val) :
    ∃ a : Joint G b ℓ I.val, 0 < μ I a ∧ proj sub a = c := by
  rw [h.marginal I J sub c] at hc
  obtain ⟨a, _, ne⟩ := exists_ne_zero_of_sum_ne_zero hc.ne'
  by_cases eq : proj sub a = c
  · rw [ite_eq_left eq] at ne
    exact ⟨a, lt_of_le_of_ne (h.nonneg I a) ne.symm, eq⟩
  simp [eq] at ne

variable [IsStrictOrderedRing K]

theorem restrict (h : Law G 𝒞 b M ℓ μ) (ha : 0 < μ I a) (sub : J.val ⊆ I.val) :
    0 < μ J (proj sub a) := by
  rw [h.marginal I J sub]
  refine lt_of_lt_of_le ha ?_
  let f (z : Joint G b ℓ I.val) := if proj sub z = proj sub a then μ I z else 0
  have hn : ∀ z ∈ univ, 0 ≤ f z := by
    intro z _
    unfold f
    split
    · exact h.nonneg I z
    · exact le_rfl
  have he : f a = μ I a := by simp [f]
  exact he.symm.le.trans (single_le_sum hn (mem_univ a))

theorem scale (h : Law G 𝒞 b M ℓ μ) {r : K} (hr : 0 ≤ r) :
    Law G 𝒞 b M ℓ (fun I a => r * μ I a) where
  nonneg := fun I a => mul_nonneg hr (h.nonneg I a)
  zero := fun I a bad => by rw [h.zero I a bad, mul_zero]
  marginal := by
    intro I J sub c
    rw [h.marginal I J sub c, mul_sum]
    exact sum_congr rfl fun a _ => by split <;> simp_all only [mul_zero]

theorem normalized (h : Law G 𝒞 b M ℓ μ) (hw : 0 < weight μ) : FeasibleOver K G 𝒞 b M ℓ :=
  ⟨_, h.scale (inv_nonneg.mpr hw.le), inv_mul_cancel₀ hw.ne'⟩

end Law

end FourRestricted.LP
