-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Obstruction
public import FourRestricted.TableSoundness

@[expose] public section

/-!
Concrete records and changes for a prescribed family. A single bit per
edge stores the union of the observed stars. This makes consistency at
both ends of a reported edge automatic. Every unreported bit is zero.
-/
namespace FourRestricted
open TriangleFree
variable {n m : ℕ}

structure Record (n m : ℕ) where
  bits : Word m
  missing : Fin n → ℕ

namespace Record
variable {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ}
  {U T : Finset (Fin n)} {x y : Record n m}

def Visible (G : Graph n m) (U : Finset (Fin n)) (e : Fin m) : Prop :=
  (G.edge e).1 ∈ U ∨ (G.edge e).2 ∈ U

instance (G : Graph n m) (U : Finset (Fin n)) (e : Fin m) : Decidable (Visible G U e) := by
  unfold Visible
  infer_instance

def restrict (G : Graph n m) (U : Finset (Fin n)) (x : Record n m) : Record n m :=
  ⟨fun e => if Visible G U e then x.bits e else false, x.missing⟩

theorem restrict_comp (G : Graph n m) (h : T ⊆ U) (x : Record n m) :
    restrict G T (restrict G U x) = restrict G T x := by
  unfold restrict
  congr 1
  funext e
  by_cases ht : Visible G T e
  · have hu : Visible G U e := ht.imp (fun a => h a) (fun a => h a)
    simp [ht, hu]
  · simp [ht]

/-- At every observed vertex, the entire star survives restriction. -/
theorem restrict_star (G : Graph n m) (x : Record n m) {v : Fin n} (hv : v ∈ T) :
    selectedStar G (restrict G T x).bits v = selectedStar G x.bits v := by
  ext e
  rw [mem_selectedStar, mem_selectedStar]
  by_cases h : (G.edge e).1 = v ∨ (G.edge e).2 = v
  · have seen : Visible G T e := by
      rcases h with a | a
      · exact Or.inl (a.symm ▸ hv)
      · exact Or.inr (a.symm ▸ hv)
    simp [restrict, seen]
  · simp [h]

theorem restrict_sub (G : Graph n m) (T : Finset (Fin n)) (x : Record n m)
    (e : Fin m) (he : (restrict G T x).bits e = true) : x.bits e = true := by
  by_cases h : Visible G T e <;> simp [restrict, h] at he
  exact he

theorem restrict_degree_le (G : Graph n m) (T : Finset (Fin n)) (x : Record n m) (v : Fin n) :
    degree G (restrict G T x).bits v ≤ degree G x.bits v := by
  rw [← card_selectedStar, ← card_selectedStar]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨h, inc⟩ := mem_selectedStar.mp hi
  exact mem_selectedStar.mpr ⟨restrict_sub _ _ _ _ h, inc⟩

structure Legal (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (U : Finset (Fin n)) (x : Record n m) : Prop where
  reported : ∀ e, x.bits e = true → Visible G U e
  observed : ∀ v ∈ U, degree G x.bits v + x.missing v = b v
  bound : ∀ v, degree G x.bits v + x.missing v ≤ b v
  avoids : Avoids 𝒞 x.bits
  total : (∑ v, x.missing v) = 2 ∨ (∑ v, x.missing v) = 0

theorem Legal.restrict_to (h : Legal G 𝒞 b U x) (ht : T ⊆ U) :
    Legal G 𝒞 b T (restrict G T x) := by
  refine ⟨?_, ?_, ?_, ?_, h.total⟩
  · intro e he
    by_contra hn
    simp [restrict, hn] at he
  · intro v hv
    rw [← card_selectedStar, restrict_star G x hv, card_selectedStar]
    exact h.observed v (ht hv)
  · intro v
    exact (Nat.add_le_add_right (restrict_degree_le G T x v) _).trans (h.bound v)
  · intro C hC hc
    exact h.avoids C hC (fun e he => restrict_sub G T x e (hc e he))

/-- The initial record has both missing units specified, even if they
are at the same vertex. -/
def start (b : Fin n → ℕ) (G : Graph n m) (M : Word m) : Record n m :=
  ⟨M, fun v => b v - degree G M v⟩

theorem legal_start {M : Word m} (hm : Matching G 𝒞 b M)
    (gap : (∑ v, b v) = 2 * size M + 2) :
    Legal G 𝒞 b Finset.univ (start b G M) := by
  have h : ∀ v, degree G M v + (start b G M).missing v = b v :=
    fun v => Nat.add_sub_of_le (hm.2 v)
  refine ⟨fun _ _ => Or.inl (Finset.mem_univ _), fun v _ => h v,
    fun v => (h v).le, hm.1, Or.inl ?_⟩
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => h v)
  rw [Finset.sum_add_distrib, handshaking, gap] at eq
  exact Nat.add_left_cancel eq

theorem Legal.factor_of_full (h : Legal G 𝒞 b Finset.univ x)
    (done : (∑ v, x.missing v) = 0) : Factor G 𝒞 b x.bits := by
  refine ⟨h.avoids, funext fun v => ?_⟩
  have he := h.observed v (Finset.mem_univ _)
  have hv := (Finset.single_le_sum (f := x.missing) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)).trans_eq done
  omega

end Record
end FourRestricted
