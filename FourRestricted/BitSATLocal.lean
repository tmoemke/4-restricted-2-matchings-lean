-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Raw
public import FourRestricted.TwoSAT

@[expose] public section

/-! Inspect the residual 2-SAT constraints whose support is contained
in a given pair of edge positions. A repeated position is allowed. -/
namespace FourRestricted.Raw.BitSAT
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M X : Word m} {D : Finset (Fin m)}
    {𝒞 : Cycles m} {b : Fin n → ℕ} {i j : Fin m}

def Local (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (M : Word m)
    (D : Finset (Fin m)) (X : Word m) (i j : Fin m) : Prop :=
  (M i = false → (X i = true ↔ i ∈ D)) ∧
  (∀ v, selectedStar G M v ⊆ {i,j} →
    ((selectedStar G M v).filter fun e => X e = true).card +
      (selectedStar G (maskWord D) v \ selectedStar G M v).card = b v) ∧
  ∀ C ∈ 𝒞, C ⊆ D → freePart G M b D C ⊆ {i,j} → ¬ Contains X (freePart G M b D C)

theorem local_of_factor (keep : Deletion.Allowed D M) (fr : Frozen M D X)
    (hf : Factor G 𝒞 b X) (i j : Fin m) : Local G 𝒞 b M D X i j := by
  refine ⟨fr i,fun v _ => ?_,fun C hc sub _ h => ?_⟩
  · rw [← residual_degree fr,hf.2]
  · exact hf.1 C hc ((contains_free_iff keep fr hf.2 sub).mp h)

private theorem pair_cover (i : Fin m) {S : Finset (Fin m)} (bound : S.card ≤ 2) :
    ∃ a b, S ⊆ ({a,b} : Finset (Fin m)) := by
  by_cases eq : S.card = 2
  · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp eq
    exact ⟨a,b,Subset.rfl⟩
  have one : S.card ≤ 1 := by omega
  by_cases h : S.Nonempty
  · obtain ⟨a,ha⟩ := h
    exact ⟨a,a,fun x hx => mem_insert.mpr (.inl (card_le_one.mp one x hx a ha))⟩
  exact ⟨i,i,fun x hx => (h ⟨x,hx⟩).elim⟩

theorem factor_of_local (hs : Short G 𝒞) (hb : ∀ v, b v ≤ 2) (hm : Matching G 𝒞 b M)
    (pr : Recovery.Pruned G 𝒞 b M D) (loc : ∀ i j, Local G 𝒞 b M D X i j) :
    Factor G 𝒞 b X ∧ Deletion.Allowed D X := by
  obtain ⟨keep,⟨N,hf,ha⟩,_⟩ := pr
  by_cases pos : Nonempty (Fin m)
  · obtain ⟨e⟩ := pos
    have small : ∀ v, degree G M v ≤ 2 := fun v => (hm.2 v).trans (hb v)
    have fr : Frozen M D X := fun i => (loc i i).1
    have allowed := fr.allowed keep
    have deg : degree G X = b := by
      funext v
      obtain ⟨i,j,hsub⟩ := pair_cover e ((card_selectedStar G M v).trans_le (small v))
      exact (residual_degree fr G v).trans ((loc i j).2.1 v hsub)
    refine ⟨⟨?_,deg⟩,allowed⟩
    intro C hc contained
    have sub : C ⊆ D := fun i hi => allowed i (contained i hi)
    have bound := freePart_small_of_contains (hs C hc) keep small fr deg contained
    obtain ⟨i,j,hsub⟩ := pair_cover e bound
    exact (loc i j).2.2 C hc sub hsub ((contains_free_iff keep fr deg sub).mpr contained)
  · have eq : X = N := funext fun i => (pos ⟨i⟩).elim
    exact eq.symm ▸ And.intro hf ha

end FourRestricted.Raw.BitSAT
