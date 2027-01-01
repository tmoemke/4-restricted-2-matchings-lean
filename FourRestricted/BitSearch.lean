-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSearchPass
public import FourRestricted.Decision

@[expose] public section

/-!
The bit algorithm maintains a list of observations on at most six stars.
Every updated list is a sublist of the same candidate pool, independently
of how many neutral moves have been made.
-/
namespace FourRestricted.Raw
open TriangleFree Finset

namespace BitSearch

def pool (d : Input) : Table :=
  (masks 6 d.2.2.length).flatMap fun t =>
    (observations 12 d).map fun y => (t,y)

def init (d : Near) : Table :=
  (masks 6 d.1.2.2.length).map fun t => (t,restrict (d.1.1,t,start d))

def update (p : Input × Table) : Table :=
  (pool p.1).filter fun r => pass (p.1,p.2,true,r)

def iterate (p : Near × ℕ) : Table :=
  (fun t => update (p.1.1,t))^[p.2] (init p.1)

def close (p : Input × Table) : Bool :=
  (observations 0 p.1).any fun r =>
    pass (p.1,p.2,false,((List.range p.1.2.2.length).map fun _ => false),r)

variable {n m : ℕ} (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ)
    (M : Word m) (cs : Family) (L : Table)

theorem init_eq :
    layer G 𝒞 b (init (near G cs b M)) =
      (graphTables G 𝒞 b).level (Record.start b G M) 0 := by
  funext T y
  change Record n m at y
  apply propext
  change (bits T,rep y) ∈ init (near G cs b M) ↔
    T.card ≤ 6 ∧ y = (Record.start b G M).restrict G T
  have hn : (near G cs b M).1.2.2.length = n := List.length_ofFn
  simp only [init, hn, List.mem_map, start_eq]
  constructor
  · rintro ⟨t,ht,eq⟩
    obtain ⟨rfl,he⟩ := Prod.mk.inj eq
    obtain ⟨S,hs,h⟩ := (masks_spec _ _ _).mp ht
    have e := bits_inj h
    subst S
    exact ⟨hs, (rep_inj ((restrict_eq _ _ _).symm.trans he)).symm⟩
  · rintro ⟨ht,rfl⟩
    exact ⟨_,(masks_spec _ _ _).mpr ⟨T,ht,rfl⟩,Prod.ext rfl (restrict_eq _ _ _)⟩

private theorem legal_of_pass {k : MoveKind} {T : Finset (Fin n)} {y : Record n m}
    (ht : T.card ≤ 6)
    (h : (graphTables G 𝒞 b).Pass (layer G 𝒞 b L) k (T := T) y) :
    y.Legal G 𝒞 b T := by
  obtain ⟨p,hp⟩ := h
  change Proposal G k at p
  have hu : (T ∪ p.points).card ≤ 15 :=
    (card_union_le _ _).trans ((Nat.add_le_add ht p.small).trans (by decide))
  obtain ⟨w,z,_,hs,he⟩ := hp (T ∪ p.points) subset_union_left subset_union_right hu
  change Proposal.Step 𝒞 b p (T ∪ p.points) w z at hs
  change Record.restrict G T z = y at he
  rw [← he]
  exact hs.after.restrict_to subset_union_left

theorem update_iff (hc : Represents 𝒞 cs) (hb : ∀ i, b i ≤ 2)
    (T : Finset (Fin n)) (y : Record n m) :
    (bits T,rep y) ∈ update (input G cs b,L) ↔ T.card ≤ 6 ∧
      (graphTables G 𝒞 b).Pass (layer G 𝒞 b L) .neutral (T := T) y := by
  have hn : (input G cs b).2.2.length = n := List.length_ofFn
  simp only [update, List.mem_filter, pool, hn, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨t,ht,z,_,eq⟩,hp⟩
    obtain ⟨rfl,_⟩ := Prod.mk.inj eq
    obtain ⟨S,hs,h⟩ := (masks_spec _ _ _).mp ht
    have e := bits_inj h
    subst S
    exact ⟨hs, (pass_iff b L T y hc hb .neutral hs).mp hp⟩
  · rintro ⟨ht,hp⟩
    have hl := legal_of_pass G 𝒞 b L ht hp
    exact ⟨⟨_,(masks_spec _ _ _).mpr ⟨T,ht,rfl⟩,_,observations_complete cs hb
      (Nat.mul_le_mul_left 2 ht) hl,rfl⟩, (pass_iff b L T y hc hb .neutral ht).mpr hp⟩

theorem iterate_eq (hc : Represents 𝒞 cs) (hb : ∀ i, b i ≤ 2) (i : ℕ) :
    layer G 𝒞 b (iterate (near G cs b M,i)) =
      (graphTables G 𝒞 b).level (Record.start b G M) i := by
  induction i with
  | zero => exact init_eq G 𝒞 b M cs
  | succ i ih =>
    funext T y
    change Record n m at y
    apply propext
    have h := update_iff G 𝒞 b cs (iterate (near G cs b M,i)) hc hb T y
    rw [ih] at h
    simp only [iterate, Function.iterate_succ_apply'] at *
    exact h

theorem close_iff (hc : Represents 𝒞 cs) (hb : ∀ i, b i ≤ 2) :
    close (input G cs b,L) = true ↔
      ∃ y : Record n m, (graphTables G 𝒞 b).Pass (layer G 𝒞 b L) .final (T := ∅) y := by
  have hn : (input G cs b).2.2.length = n := List.length_ofFn
  have he : ((List.range n).map fun _ => false) = bits (∅ : Finset (Fin n)) := by
    rw [map_range]
    simp [bits]
  have ht : (∅ : Finset (Fin n)).card ≤ 6 := by simp
  simp only [close, hn, he, List.any_eq_true]
  constructor
  · rintro ⟨r,hr,hp⟩
    obtain ⟨x,rfl⟩ := observations_sound hr
    exact ⟨x, (pass_iff b L ∅ x hc hb .final ht).mp hp⟩
  · rintro ⟨x,hp⟩
    have hl := legal_of_pass G 𝒞 b L ht hp
    exact ⟨_, observations_complete cs hb (by simp) hl, (pass_iff b L ∅ x hc hb .final ht).mpr hp⟩

end BitSearch

def decideNear (d : Near) : Bool :=
  (List.range (2 * d.1.2.2.length + 1)).any fun i =>
    BitSearch.close (d.1, BitSearch.iterate (d,i))

theorem decide_correct : Decides decideNear := by
  intro n m G 𝒞 cs b M hc hs hb hm gap
  rw [← accepts_iff hs hb hm gap]
  have hn : (near G cs b M).1.2.2.length = n := List.length_ofFn
  simp only [decideNear, hn, List.any_eq_true, List.mem_range, Nat.lt_succ_iff]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  have h := BitSearch.close_iff G 𝒞 b cs (BitSearch.iterate (near G cs b M,i)) hc hb
  rw [BitSearch.iterate_eq G 𝒞 b M cs hc hb] at h
  exact h

end FourRestricted.Raw
