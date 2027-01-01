-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Blocks
public import FourRestricted.Recovery

@[expose] public section

/-!
Relabel a subgraph by consecutive edge indices without changing any vertex.
Deletion calls thus use the same decision procedure as the initial instance.
A cycle is retained precisely when every one of its edges survives.
-/
namespace FourRestricted.Mask
open TriangleFree Finset Deletion

variable {n m : ℕ} (D : Finset (Fin m))

def indices := (List.finRange m).filter fun e => e ∈ D

abbrev count := (indices D).length

def edge : Fin (count D) → Fin m := (indices D).get

theorem injective : Function.Injective (edge D) :=
  fun _ _ h => ((List.nodup_finRange m).filter _).get_inj_iff.mp h

theorem mem (i : Fin (count D)) : edge D i ∈ D := by
  have h : edge D i ∈ indices D := List.get_mem _ _
  simpa [indices] using h

theorem onto {e : Fin m} (he : e ∈ D) : ∃ i, edge D i = e :=
  List.mem_iff_get.mp (show e ∈ indices D by simp [indices, he])

theorem count_le : count D ≤ m :=
  (List.length_filter_le _ _).trans_eq List.length_finRange

def graph (G : Graph n m) : Graph n (count D) where
  edge i := G.edge (edge D i)
  ordered i := G.ordered (edge D i)
  simple := G.simple.comp (injective D)

def pull (M : Word m) : Word (count D) := M ∘ edge D

def push (X : Word (count D)) : Word m :=
  fun e => decide (∃ i : Fin (count D), edge D i = e ∧ X i = true)

theorem push_allowed (X : Word (count D)) : Allowed D (push D X) := by
  intro e he
  obtain ⟨i, rfl, _⟩ := of_decide_eq_true he
  exact mem D i

@[simp] theorem pull_push (X : Word (count D)) : pull D (push D X) = X := by
  funext i
  simp [pull, push, (injective D).eq_iff]

def pre (C : Finset (Fin m)) : Finset (Fin (count D)) :=
  univ.filter fun i => edge D i ∈ C

@[simp] theorem mem_pre {i : Fin (count D)} {C : Finset (Fin m)} :
    i ∈ pre D C ↔ edge D i ∈ C := by simp [pre]

theorem image_pre {C : Finset (Fin m)} (sub : C ⊆ D) :
    (pre D C).image (edge D) = C := by
  ext e
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact (mem_pre D).mp hi
  · intro h
    obtain ⟨i, rfl⟩ := onto D (sub h)
    exact mem_image.mpr ⟨i, (mem_pre D).mpr h, rfl⟩

def cycles (𝒞 : Cycles m) : Cycles (count D) :=
  (𝒞.filter fun C => C ⊆ D).image (pre D)

variable {G : Graph n m} {M : Word m} {𝒞 : Cycles m} {b : Fin n → ℕ}

theorem short (hs : Short G 𝒞) : Short (graph D G) (cycles D 𝒞) := by
  intro K hK
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hK
  obtain ⟨hc, sub⟩ := mem_filter.mp hC
  have im := image_pre D sub
  rcases hs C hc with
    ⟨i, j, k, ht, rfl⟩ | ⟨a, b', c, d, i, j, k, l, ab, ac, ad, bc, bd, cd, hi, hj, hk, hl, rfl⟩
  · obtain ⟨i', rfl⟩ := onto D (sub (show i ∈ _ by simp))
    obtain ⟨j', rfl⟩ := onto D (sub (show j ∈ _ by simp))
    obtain ⟨k', rfl⟩ := onto D (sub (show k ∈ _ by simp))
    refine Or.inl ⟨i', j', k', ht, image_injective (injective D) ?_⟩
    rw [im]
    simp
  · obtain ⟨i', rfl⟩ := onto D (sub (show i ∈ _ by simp))
    obtain ⟨j', rfl⟩ := onto D (sub (show j ∈ _ by simp))
    obtain ⟨k', rfl⟩ := onto D (sub (show k ∈ _ by simp))
    obtain ⟨l', rfl⟩ := onto D (sub (show l ∈ _ by simp))
    refine Or.inr ⟨a, b', c, d, i', j', k', l', ab, ac, ad, bc, bd, cd, hi, hj, hk, hl,
      image_injective (injective D) ?_⟩
    rw [im]
    simp

theorem avoids (ok : Allowed D M) :
    Avoids (cycles D 𝒞) (pull D M) ↔ Avoids 𝒞 M := by
  constructor
  · intro h C hc full
    have sub : C ⊆ D := fun e he => ok _ (full e he)
    exact h _ (mem_image_of_mem _ (mem_filter.mpr ⟨hc, sub⟩))
      fun i hi => full _ ((mem_pre D).mp hi)
  · intro h K hk full
    obtain ⟨C, hc, rfl⟩ := mem_image.mp hk
    obtain ⟨hc, sub⟩ := mem_filter.mp hc
    apply h C hc
    intro e he
    obtain ⟨i, rfl⟩ := onto D (sub he)
    exact full i ((mem_pre D).mpr he)

theorem degree_eq (ok : Allowed D M) (G : Graph n m) :
    degree (graph D G) (pull D M) = degree G M := by
  funext v
  rw [← card_selectedStar, ← card_selectedStar, ← card_image_of_injective _ (injective D)]
  congr 1
  ext e
  rw [mem_image]
  constructor
  · rintro ⟨i, h, rfl⟩
    have ht := mem_selectedStar.mp h
    exact mem_selectedStar.mpr ht
  · intro h
    obtain ⟨i, rfl⟩ := onto D (ok _ (mem_selectedStar.mp h).1)
    have ht := mem_selectedStar.mp h
    exact ⟨i, mem_selectedStar.mpr ht, rfl⟩

theorem size_eq (ok : Allowed D M) (G : Graph n m) : size (pull D M) = size M := by
  have h := handshaking (graph D G) (pull D M)
  rw [degree_eq D ok, handshaking] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h.symm

theorem matching (ok : Allowed D M) :
    Matching (graph D G) (cycles D 𝒞) b (pull D M) ↔ Matching G 𝒞 b M := by
  rw [Matching, Matching, degree_eq D ok, avoids D ok]

theorem factor (ok : Allowed D M) :
    Factor (graph D G) (cycles D 𝒞) b (pull D M) ↔ Factor G 𝒞 b M := by
  rw [Factor, Factor, degree_eq D ok, avoids D ok]

theorem hasFactor :
    (∃ X, Factor (graph D G) (cycles D 𝒞) b X) ↔ HasFactor G 𝒞 b D := by
  constructor
  · rintro ⟨X, h⟩
    refine ⟨push D X, (factor D (push_allowed D X)).mp ?_, push_allowed D X⟩
    rwa [pull_push]
  · rintro ⟨M, h, ok⟩
    exact ⟨_, (factor D ok).mpr h⟩

theorem realize (x : Fin n → ℕ) :
    x ∈ degreeSet (graph D G) (cycles D 𝒞) b ↔
      ∃ M, Matching G 𝒞 b M ∧ Allowed D M ∧ degree G M = x := by
  rw [mem_degreeSet]
  constructor
  · rintro ⟨X, h, rfl⟩
    have ok := push_allowed D X
    refine ⟨push D X, (matching D ok).mp ?_, ok, ?_⟩
    · rwa [pull_push]
    · rw [← degree_eq D ok G, pull_push]
  · rintro ⟨M, h, ok, rfl⟩
    exact ⟨_, (matching D ok).mpr h, degree_eq D ok G⟩

end FourRestricted.Mask

namespace FourRestricted
open TriangleFree

def UniversalExchange : Prop :=
  ∀ {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ},
    Short G 𝒞 → (∀ v, b v ≤ 2) → DegreeExchange G 𝒞 b

theorem UniversalExchange.masked (hx : UniversalExchange)
    {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    (hs : Short G 𝒞) (hb : ∀ v, b v ≤ 2) : MaskedExchange G 𝒞 b := by
  intro D
  have h := hx (Mask.short D hs) hb
  unfold DegreeExchange at h
  simp_rw [Mask.realize] at h
  exact h

end FourRestricted
