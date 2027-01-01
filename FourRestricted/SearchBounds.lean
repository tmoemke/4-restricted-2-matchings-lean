-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Moves
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-!
Bounded enumeration for the sparse table algorithm. Forming a full
powerset and then filtering it by size would destroy the polynomial bound.
Each round of the enumerators below extends an existing entry by at most
one element or unit. In particular there are at most two rounds for the
deficit vectors, even when both units are missing at the same vertex.
-/
namespace FourRestricted.Search
open TriangleFree Finset

section Subsets
variable {α : Type} [DecidableEq α]

def small (S : Finset α) : ℕ → Finset (Finset α)
  | 0 => {∅}
  | k + 1 => (small S k).biUnion fun T => insert T (S.image fun a => insert a T)

@[simp] theorem mem_small {S T : Finset α} {k : ℕ} :
    T ∈ small S k ↔ T ⊆ S ∧ T.card ≤ k := by
  induction k generalizing T with
  | zero =>
    simp only [small, mem_singleton, Nat.le_zero, card_eq_zero]
    constructor
    · rintro rfl
      exact ⟨empty_subset _, rfl⟩
    · exact And.right
  | succ k ih =>
    rw [small, mem_biUnion]
    constructor
    · rintro ⟨U, hu, ht⟩
      obtain ⟨sub, le⟩ := ih.mp hu
      rcases mem_insert.mp ht with rfl | h
      · exact ⟨sub, Nat.le.step le⟩
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact ⟨insert_subset ha sub, (card_insert_le _ _).trans (Nat.succ_le_succ le)⟩
    · rintro ⟨sub, le⟩
      by_cases h : T.card ≤ k
      · exact ⟨T, ih.mpr ⟨sub, h⟩, mem_insert_self _ _⟩
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < T.card by omega)
      have eq := card_erase_add_one ha
      refine ⟨T.erase a, ih.mpr ⟨(erase_subset _ _).trans sub, by omega⟩, ?_⟩
      exact mem_insert_of_mem (mem_image.mpr ⟨a, sub ha, insert_erase ha⟩)

theorem card_small (S : Finset α) (k : ℕ) : (small S k).card ≤ (S.card + 1) ^ k := by
  induction k with
  | zero => simp [small]
  | succ k ih =>
    rw [small, pow_succ]
    refine le_trans (card_biUnion_le_card_mul _ _ (S.card + 1) ?_) (Nat.mul_le_mul_right _ ih)
    intro T _
    exact (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)

end Subsets

variable {n m : ℕ}

def inc (x : Fin n → ℕ) (u : Fin n) : Fin n → ℕ :=
  fun i => x i + (if i = u then 1 else 0)

def vectors (n : ℕ) : ℕ → Finset (Fin n → ℕ)
  | 0 => {fun _ => 0}
  | k + 1 => (vectors n k).biUnion fun x => insert x (univ.image (inc x))

private theorem sum_inc (x : Fin n → ℕ) (u : Fin n) :
    (∑ i, inc x u i) = (∑ i, x i) + 1 := by
  simp [inc, sum_add_distrib, sum_ite_eq']

@[simp] theorem mem_vectors {x : Fin n → ℕ} {k : ℕ} :
    x ∈ vectors n k ↔ (∑ i, x i) ≤ k := by
  induction k generalizing x with
  | zero =>
    simp only [vectors, mem_singleton, Nat.le_zero, sum_eq_zero_iff, mem_univ, forall_const]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  | succ k ih =>
    rw [vectors, mem_biUnion]
    constructor
    · rintro ⟨y, hy, hx⟩
      have le := ih.mp hy
      rcases mem_insert.mp hx with rfl | h
      · exact Nat.le.step le
      obtain ⟨u, _, rfl⟩ := mem_image.mp h
      rw [sum_inc]
      exact Nat.succ_le_succ le
    · intro le
      by_cases h : (∑ i, x i) ≤ k
      · exact ⟨x, ih.mpr h, mem_insert_self _ _⟩
      obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i, x i) ≠ 0 by omega)
      let y : Fin n → ℕ := fun i => x i - (if i = u then 1 else 0)
      have eq : inc y u = x := by
        funext i
        by_cases hi : i = u
        · subst i
          simp only [inc, y, ↓reduceIte]
          omega
        · simp [inc, y, hi]
      have hsum := sum_inc y u
      rw [eq] at hsum
      exact ⟨y, ih.mpr (by omega), mem_insert_of_mem (mem_image.mpr ⟨u, mem_univ _, eq⟩)⟩

theorem card_vectors (n k : ℕ) : (vectors n k).card ≤ (n + 1) ^ k := by
  induction k with
  | zero => simp [vectors]
  | succ k ih =>
    rw [vectors, pow_succ]
    refine le_trans (card_biUnion_le_card_mul _ _ (n + 1) ?_) (Nat.mul_le_mul_right _ ih)
    intro x _
    refine (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans ?_))
    simp

def visibleEdges (G : Graph n m) (U : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter (Record.Visible G U)

/-- A visible edge has an endpoint in U. Put that endpoint first.
Simplicity of the graph makes this an injection into U × V. -/
theorem card_visibleEdges (G : Graph n m) (U : Finset (Fin n)) :
    (visibleEdges G U).card ≤ U.card * n := by
  let encode := fun e => if (G.edge e).1 ∈ U then G.edge e else (G.edge e).swap
  have inj : Function.Injective encode := by
    intro e f h
    apply G.simple
    have le := G.ordered e
    have lf := G.ordered f
    unfold encode at h
    split at h <;> split at h
    · exact h
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      simp only [Prod.fst_swap, Prod.snd_swap] at h₁ h₂
      omega
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      simp only [Prod.fst_swap, Prod.snd_swap] at h₁ h₂
      omega
    · exact Prod.swap_injective h
  have sub : (visibleEdges G U).image encode ⊆ U ×ˢ univ := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    have vis := (mem_filter.mp he).2
    refine mem_product.mpr ⟨?_, mem_univ _⟩
    unfold encode
    split
    · assumption
    next h => exact Or.resolve_left vis h
  rw [← card_image_of_injective _ inj]
  simpa using card_le_card sub

deriving instance DecidableEq for Record

def records (G : Graph n m) (U : Finset (Fin n)) : Finset (Record n m) :=
  ((small (visibleEdges G U) (2 * U.card)) ×ˢ vectors n 2).image
    fun t => ⟨fun e => decide (e ∈ t.1), t.2⟩

theorem mem_records {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {U : Finset (Fin n)} {x : Record n m}
    (hb : ∀ i, b i ≤ 2) (h : x.Legal G 𝒞 b U) : x ∈ records G U := by
  let E := univ.filter (fun e => x.bits e = true)
  have sub : E ⊆ visibleEdges G U := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, h.reported e (mem_filter.mp he).2⟩
  have cover : E ⊆ U.biUnion (selectedStar G x.bits) := by
    intro e he
    have sel := (mem_filter.mp he).2
    rcases h.reported e sel with hl | hr
    · exact mem_biUnion.mpr ⟨_, hl, mem_selectedStar.mpr ⟨sel, .inl rfl⟩⟩
    · exact mem_biUnion.mpr ⟨_, hr, mem_selectedStar.mpr ⟨sel, .inr rfl⟩⟩
  have le : E.card ≤ 2 * U.card := by
    rw [Nat.mul_comm]
    refine (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ ?_)
    intro i _
    rw [card_selectedStar]
    exact (Nat.le_add_right _ _).trans ((h.bound i).trans (hb i))
  have deficit : (∑ i, x.missing i) ≤ 2 := by
    rcases h.total with h | h <;> omega
  refine mem_image.mpr ⟨(E, x.missing), mem_product.mpr
    ⟨mem_small.mpr ⟨sub, le⟩, mem_vectors.mpr deficit⟩, ?_⟩
  have bits : (fun e => decide (e ∈ E)) = x.bits := by
    funext e
    simp [E]
  exact congrArg (fun w => Record.mk w x.missing) bits

def recordBound (n k : ℕ) : ℕ := (k * n + 1) ^ (2 * k) * (n + 1) ^ 2

theorem card_records (G : Graph n m) {U : Finset (Fin n)} {k : ℕ} (h : U.card ≤ k) :
    (records G U).card ≤ recordBound n k := by
  refine card_image_le.trans ?_
  rw [card_product]
  refine Nat.mul_le_mul ((card_small _ _).trans ?_) (card_vectors _ _)
  have hv := (card_visibleEdges G U).trans (Nat.mul_le_mul_right n h)
  exact (Nat.pow_le_pow_left (Nat.succ_le_succ hv) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left 2 h))

end FourRestricted.Search
