-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Encoding
public import FourRestricted.SearchBounds

@[expose] public section

/-! The two input formats have length polynomial in the number of vertices
and edges. For the explicit format, list each forbidden cycle once. -/
namespace FourRestricted.Raw
open Turing.MultiTapeTM TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {b : Fin n → ℕ} {𝒞 : Cycles m}

/-- Every list ordering is acceptable. This witness supplies one without
requiring an ordering of the edge subsets. -/
noncomputable def familyList (𝒞 : Cycles m) : Family := 𝒞.toList.map bits

theorem familyList_rep (𝒞 : Cycles m) : Represents 𝒞 (familyList 𝒞) := by
  constructor
  · intro c hc
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hc
    exact ⟨C,mem_toList.mp hC,rfl⟩
  · exact fun C hC => List.mem_map.mpr ⟨C, mem_toList.mpr hC, rfl⟩

theorem family_card (hs : Short G 𝒞) : 𝒞.card ≤ (m + 1)^4 := by
  have sub : 𝒞 ⊆ Search.small univ 4 := by
    intro C hc
    refine Search.mem_small.mpr ⟨subset_univ _, ?_⟩
    rcases hs C hc with ⟨i,j,k,_,rfl⟩ |
      ⟨_,_,_,_,i,j,k,l,_,_,_,_,_,_,_,_,_,_,rfl⟩
    · exact card_le_three.trans (by decide)
    · exact card_le_four
  exact (card_le_card sub).trans (by simpa using Search.card_small (univ : Finset (Fin m)) 4)

private theorem list_length {α : Type} (e : α ↪ List Bool) (xs : List α)
    (k : ℕ) (h : ∀ a ∈ xs, (e a).length ≤ k) :
    (encList e xs).length ≤ xs.length * (2*k+1) := by
  rw [length_encList]
  have z := List.sum_le_length_nsmul (xs.map (fun a => 2 * (e a).length + 1)) (2*k+1)
    (by intro x hx; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 (h a ha)))
  simpa only [List.length_map, smul_eq_mul] using z

private theorem edge_length (G : Graph n m) :
    (encList (encProd encUnary encUnary) (edges G)).length ≤ m * (2*(3*n+1)+1) := by
  have h := list_length (encProd encUnary encUnary) (edges G) (3*n+1) (by
    intro a ha
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp ha
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega)
  simpa only [edges,List.length_ofFn] using h

private theorem capacity_length (hb : ∀ i, b i ≤ 2) :
    (encList encUnary (List.ofFn b)).length ≤ n * 5 := by
  have h := list_length encUnary (List.ofFn b) 2 (by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    simpa using hb i)
  simpa only [List.length_ofFn] using h

private theorem cycle_length (cs : Family) (hc : cs.length ≤ (m+1)^4)
    (hs : ∀ w ∈ cs, w.length = m) :
    (encList (encList encBool) cs).length ≤ (m+1)^4 * (2*(3*m)+1) := by
  apply (list_length _ _ (3*m) ?_).trans (Nat.mul_le_mul_right _ hc)
  intro w hw
  rw [length_encList_of_forall _ _ (k := 1) (fun _ _ => rfl), hs w hw]
  omega

private theorem request_length (g t : Bool) (G : Graph n m) (cs : Family)
    (hb : ∀ i, b i ≤ 2) (hc : cs.length ≤ (m+1)^4) (hs : ∀ w ∈ cs, w.length = m) :
    (BitMatch.Scan.enc (g,t,input G cs b)).length + 1 ≤ 48 * (n+m+1)^5 := by
  change (encProd encBool (encProd encBool (encProd (encList (encProd encUnary encUnary))
    (encProd (encList (encList encBool)) (encList encUnary)))) (g,t,input G cs b)).length +
      1 ≤ _
  simp only [length_encProd, input]
  have lg : (encBool g).length = 1 := rfl
  have lt : (encBool t).length = 1 := rfl
  let s := n+m+1
  have h4 : 1 ≤ s^4 := Nat.one_le_pow _ _ (by omega)
  have h5 : 1 ≤ s^5 := Nat.one_le_pow _ _ (by omega)
  have hn : n ≤ s^5 := (show n ≤ s by omega).trans
    (by simpa using Nat.pow_le_pow_right (show 0 < s by omega) (show 1 ≤ 5 by decide))
  have hm : m ≤ s^4 := (show m ≤ s by omega).trans
    (by simpa using Nat.pow_le_pow_right (show 0 < s by omega) (show 1 ≤ 4 by decide))
  have le : m * (2*(3*n+1)+1) ≤ 9 * s^5 := by
    apply (Nat.mul_le_mul hm (show 2*(3*n+1)+1 ≤ 9*s by omega)).trans
    exact le_of_eq (by ring)
  have lc : (m+1)^4 * (2*(3*m)+1) ≤ 7 * s^5 := by
    have q := Nat.pow_le_pow_left (show m+1 ≤ s by omega) 4
    apply (Nat.mul_le_mul q (show 2*(3*m)+1 ≤ 7*s by omega)).trans
    exact le_of_eq (by ring)
  have he := (edge_length G).trans le
  have hb' := capacity_length hb
  have hc' := (cycle_length cs hc hs).trans lc
  change _ ≤ 48 * s^5
  omega

/-- Any order works for the size bound when no cycle occurs twice. -/
theorem list_length_bound (L : List (Finset (Fin m))) (h : L.Nodup)
    (hs : Short G L.toFinset) (hb : ∀ i, b i ≤ 2) :
    (explicitInput G (L.map bits) b).length + 1 ≤ 48 * (n+m+1)^5 := by
  refine request_length false false G _ hb ?_ ?_
  · simpa only [List.length_map, List.toFinset_card_of_nodup h] using family_card hs
  · intro w hw
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hw
    exact List.length_ofFn

theorem explicit_length (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2) :
    (explicitInput G (familyList 𝒞) b).length + 1 ≤ 48 * (n+m+1)^5 := by
  refine request_length false false G _ hb ?_ ?_
  · simpa only [familyList,List.length_map,length_toList] using family_card hs
  · intro w hw
    obtain ⟨C,_,rfl⟩ := (familyList_rep 𝒞).1 w hw
    exact List.length_ofFn

theorem generated_length (G : Graph n m) (inc : Bool) (hb : ∀ i, b i ≤ 2) :
    (generatedInput G inc b).length + 1 ≤ 48 * (n+m+1)^5 :=
  request_length true inc G [] hb (Nat.zero_le _) (by simp)

end FourRestricted.Raw
