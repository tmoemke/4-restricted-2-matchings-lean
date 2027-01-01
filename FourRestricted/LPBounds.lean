-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.LPMarginals

@[expose] public section

namespace FourRestricted.LP
open TriangleFree Finset

variable {n m ℓ t : ℕ} {G : Graph n m} {b : Fin n → ℕ} {𝒞 : Cycles m} {M : Word m}
    {U T : Finset (Fin n)}

private theorem incident_le (G : Graph n m) (v : Fin n) :
    (Search.visibleEdges G {v}).card ≤ n := by
  simpa using Search.card_visibleEdges G {v}

private theorem incident_mem {v : Fin n} {e : Fin m} (hv : v ∈ endpoints G e) :
    e ∈ Search.visibleEdges G {v} := by
  simpa [Search.visibleEdges, Record.Visible, endpoints, eq_comm] using hv

private theorem card_endpoints (G : Graph n m) (e : Fin m) : (endpoints G e).card = 2 :=
  card_pair (G.ordered e).ne

/-- Two distinct edges in a proposal meet. Choose a common vertex
and then the two incident edges, allowing an absent deletion. -/
theorem card_valid (G : Graph n m) (k : MoveKind) :
    (Search.valid G k).card ≤ (n + 1) ^ 3 := by
  let choices (v : Fin n) := Search.visibleEdges G {v} ×ˢ
    insert none ((Search.visibleEdges G {v}).image some)
  have sub : Search.valid G k ⊆ univ.biUnion choices := by
    rintro ⟨e, d⟩ h
    obtain ⟨_, le⟩ := (mem_filter.mp h).2
    cases d with
    | none =>
      have mem : (G.edge e).1 ∈ endpoints G e := by simp [endpoints]
      exact mem_biUnion.mpr ⟨_, mem_univ _, mem_product.mpr ⟨incident_mem mem, mem_insert_self _ _⟩⟩
    | some g =>
      change (endpoints G e ∪ endpoints G g).card ≤ 3 at le
      have count := card_union_add_card_inter (endpoints G e) (endpoints G g)
      rw [card_endpoints, card_endpoints] at count
      obtain ⟨v, hv⟩ := card_pos.mp
        (show 0 < (endpoints G e ∩ endpoints G g).card by omega)
      obtain ⟨ve, vg⟩ := mem_inter.mp hv
      exact mem_biUnion.mpr ⟨v, mem_univ _, mem_product.mpr ⟨incident_mem ve,
        mem_insert_of_mem (mem_image_of_mem _ (incident_mem vg))⟩⟩
  apply (card_le_card sub).trans
  refine (card_biUnion_le_card_mul _ _ ((n + 1) * (n + 1)) ?_).trans ?_
  · intro v _
    unfold choices
    rw [card_product]
    exact Nat.mul_le_mul (Nat.le.step (incident_le G v))
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (incident_le G v))))
  rw [card_univ, Fintype.card_fin, pow_succ, sq, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_succ n)

theorem card_domain (G : Graph n m) (b : Fin n → ℕ) (ℓ : ℕ) (i : Name n) :
    (domain G b ℓ i).card ≤ (n + 1) ^ 3 := by
  cases i with
  | move t => exact card_valid G (phase ℓ t)
  | deficit t =>
    change (deficits b ℓ t).card ≤ _
    exact (card_filter_le _ _).trans ((Search.card_vectors n 2).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)))
  | star t v =>
    exact (Search.card_small _ _).trans
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (incident_le G v)) 2).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)))

theorem card_names (len : ℓ ≤ 2 * n) : (names n ℓ).card + 1 ≤ 4 * (n + 1) ^ 2 := by
  have main := card_biUnion_le_card_mul (range (ℓ + 2))
    (fun t => frame t (univ : Finset (Fin n))) (n + 1)
    (fun t _ => by simpa using card_frame t (univ : Finset (Fin n)))
  rw [card_range] at main
  have last : ((range (ℓ + 1)).image (Name.move (n := n))).card ≤ ℓ + 1 :=
    card_image_le.trans_eq (card_range _)
  apply (Nat.succ_le_succ ((card_union_le _ _).trans (Nat.add_le_add main last))).trans
  have le := Nat.mul_le_mul_right (n + 1) (show ℓ + 2 ≤ 2 * (n + 1) by omega)
  nlinarith

theorem card_row (len : ℓ ≤ 2 * n) :
    Fintype.card (Row n ℓ) ≤ (4 * (n + 1) ^ 2) ^ 33 := by
  rw [Fintype.card_coe]
  exact (Search.card_small _ _).trans (Nat.pow_le_pow_left (card_names len) _)

theorem card_joint (G : Graph n m) (b : Fin n → ℕ) (ℓ : ℕ)
    (I : Finset (Name n)) (small : I.card ≤ 33) :
    Fintype.card (Joint G b ℓ I) ≤ ((n + 1) ^ 3) ^ 33 := by
  rw [Fintype.card_pi]
  have h : ∀ i : I, Fintype.card ↥(domain G b ℓ i.val) ≤ (n + 1) ^ 3 :=
    fun i => (Fintype.card_coe _).le.trans (card_domain G b ℓ i.val)
  apply (prod_le_prod (s := univ) (fun i _ => h i)).trans
  rw [prod_const, card_univ, Fintype.card_coe]
  exact Nat.pow_le_pow_right (by positivity) small

def variableCount (G : Graph n m) (b : Fin n → ℕ) (ℓ : ℕ) : ℕ :=
  ∑ I : Row n ℓ, Fintype.card (Joint G b ℓ I.val)

private theorem combine (n : ℕ) :
    (4 * (n + 1) ^ 2) ^ 33 * ((n + 1) ^ 3) ^ 33 = 4 ^ 33 * (n + 1) ^ 165 := by
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_assoc, ← pow_add]

theorem variables_le (G : Graph n m) (b : Fin n → ℕ) (len : ℓ ≤ 2 * n) :
    variableCount G b ℓ ≤ 4 ^ 33 * (n + 1) ^ 165 := by
  unfold variableCount
  apply (sum_le_sum (fun I _ => card_joint G b ℓ I.val
    (Search.mem_small.mp I.property).2)).trans
  rw [sum_const, smul_eq_mul, card_univ, ← combine]
  exact Nat.mul_le_mul_right _ (card_row len)

open scoped Classical

/-- Count occurrences on both sides of all the marginal equations
for this pair of name sets. -/
noncomputable def marginalTerms (G : Graph n m) (b : Fin n → ℕ) (ℓ : ℕ)
    (I : Finset (Name n)) (J : ↥I.powerset) : ℕ :=
  ∑ c : Joint G b ℓ J.val, (1 + ∑ a : Joint G b ℓ I,
    if proj (mem_powerset.mp J.property) a = c then 1 else 0)

theorem marginalTerms_eq (G : Graph n m) (b : Fin n → ℕ) (ℓ : ℕ)
    (I : Finset (Name n)) (J : ↥I.powerset) :
    marginalTerms G b ℓ I J =
      Fintype.card (Joint G b ℓ J.val) + Fintype.card (Joint G b ℓ I) := by
  rw [marginalTerms, sum_add_distrib, sum_comm (s := univ) (t := univ)]
  simp

/-- One normalizing equation, nonnegativity, the forced zeros and all
the marginal equations. Repeated terms are counted before cancellation. -/
noncomputable def terms (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (M : Word m) (ℓ : ℕ) : ℕ :=
  1 + ∑ I : Row n ℓ, (Fintype.card (Joint G b ℓ I.val) +
    (univ.filter fun a : Joint G b ℓ I.val => ¬ Valid G 𝒞 b M ℓ a).card +
    ∑ J : ↥I.val.powerset, marginalTerms G b ℓ I.val J)

private theorem row_terms (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (M : Word m) (I : Row n ℓ) :
    Fintype.card (Joint G b ℓ I.val) +
    (univ.filter fun a : Joint G b ℓ I.val => ¬ Valid G 𝒞 b M ℓ a).card +
    (∑ J : ↥I.val.powerset, marginalTerms G b ℓ I.val J) ≤
    (2 + 2 ^ 33 * 2) * ((n + 1) ^ 3) ^ 33 := by
  have sm := (Search.mem_small.mp I.property).2
  have h := card_joint G b ℓ I.val sm
  rw [add_mul, two_mul, mul_assoc]
  refine Nat.add_le_add (Nat.add_le_add h ((card_le_univ _).trans h)) ?_
  have le : ∀ J : ↥I.val.powerset, marginalTerms G b ℓ I.val J ≤ 2 * ((n + 1) ^ 3) ^ 33 := by
    intro J
    rw [marginalTerms_eq, two_mul]
    exact Nat.add_le_add (card_joint G b ℓ J.val
      ((card_le_card (mem_powerset.mp J.property)).trans sm)) h
  apply (sum_le_sum (fun J _ => le J)).trans
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_coe, card_powerset]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) sm)

theorem terms_le (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (M : Word m) (len : ℓ ≤ 2 * n) :
    terms G 𝒞 b M ℓ ≤ 1 + (2 + 2 ^ 33 * 2) * (4 ^ 33 * (n + 1) ^ 165) := by
  unfold terms
  apply Nat.add_le_add_left
  apply (sum_le_sum (fun I _ => row_terms G 𝒞 b M I)).trans
  rw [sum_const, smul_eq_mul, card_univ, ← combine, mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_row len))

end FourRestricted.LP
