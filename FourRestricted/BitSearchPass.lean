-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSearchStep

@[expose] public section

/-!
The bit implementation of the extension test. Each proposed record uses
one fixed plan. On each extension, the new record is computed from the
old bits, the plan, and the proposed deficit vector.
-/
namespace FourRestricted.Raw.BitSearch
open TriangleFree Finset

def consistent (p : Input × Table × List Bool × Obs) : Bool :=
  (masks 6 p.1.2.2.length).all fun t => !(sub (t,p.2.2.1)) ||
    decide ((t,restrict (p.1.1,t,p.2.2.2)) ∈ p.2.1)

def applyMove (p : Plan × Obs × List ℕ) : Obs :=
  ((List.range p.2.1.1.length).map fun i =>
    if decide (i = p.1.2.1) then true else if decide (p.1.2.2 = i) then false
      else p.2.1.1.getD i false, p.2.2)

abbrev Check := Input × Table × Bool × Entry × Plan

def witness (t : Check × List Bool) : Bool :=
  let d := t.1.1
  let L := t.1.2.1
  let q := t.1.2.2.2.2
  let y := t.1.2.2.2.1
  (observations 30 d).any fun x =>
    let z := applyMove (q,x,y.2.2)
    decide (restrict (d.1,y.1,z) = y.2) &&
    (step (d,t.1.2.2.1,q,t.2,x,z) && consistent (d,L,t.2,x))

def extend (t : Check) : Bool :=
  (masks 15 t.1.2.2.length).all fun u =>
    !(sub (t.2.2.2.1.1,u) && sub (points (t.1,t.2.2.2.2),u)) || witness (t,u)

def pass (t : Input × Table × Bool × Entry) : Bool :=
  (plans (t.1,t.2.2.1)).any fun p => extend (t.1,t.2.1,t.2.2.1,t.2.2.2,p)

variable {n m : ℕ} (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (L : Table)

def layer : (graphTables G 𝒞 b).Layer := fun U x => (bits U,rep x) ∈ L

variable (cs : Family) (U T : Finset (Fin n)) (x y : Record n m)

theorem consistent_iff :
    consistent (input G cs b,L,bits U,rep x) = true ↔
      (graphTables G 𝒞 b).Consistent (layer G 𝒞 b L) (U := U) x := by
  simp only [consistent, input, List.length_ofFn, List.all_eq_true, imp]
  constructor
  · intro h V hv hs
    have hh := h (bits V) ((masks_spec _ _ _).mpr ⟨V,hs,rfl⟩) ((sub_sets V U).mpr hv)
    have hh := of_decide_eq_true hh
    rw [restrict_eq] at hh
    exact hh
  · intro h t ht hs
    obtain ⟨V,hv,rfl⟩ := (masks_spec _ _ _).mp ht
    apply decide_eq_true
    rw [restrict_eq]
    exact h V ((sub_sets V U).mp hs) hv

variable {G 𝒞 cs} {k : MoveKind}

theorem applyMove_eq (p : Proposal G k) (x : Record n m) (z : Fin n → ℕ) :
    applyMove (plan p,rep x,List.ofFn z) = rep (Search.applyMove p x z) := by
  simp only [applyMove, rep, plan, Search.applyMove, List.length_ofFn, map_range,
    decide_eq_true_eq, address_eq, Fin.val_inj, get_at]

theorem witness_iff (hc : Represents 𝒞 cs) (hb : ∀ i, b i ≤ 2)
    (p : Proposal G k) (hu : U.card ≤ 15) :
    witness ((input G cs b,L,flag k,(bits T,rep y),plan p),bits U) = true ↔
    ∃ x' y' : Record n m, (graphTables G 𝒞 b).Consistent (layer G 𝒞 b L) (U := U) x' ∧
      Proposal.Step 𝒞 b p U x' y' ∧ y'.restrict G T = y := by
  simp only [witness, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, he, hs, hl⟩
    obtain ⟨w,rfl⟩ := observations_sound hr
    change restrict (edges G,bits T,applyMove (plan p,rep w,List.ofFn y.missing)) = rep y at he
    rw [applyMove_eq, restrict_eq] at he
    change step (input G cs b,flag k,plan p,bits U,rep w,
      applyMove (plan p,rep w,List.ofFn y.missing)) = true at hs
    rw [applyMove_eq] at hs
    exact ⟨w, _, (consistent_iff _ _ _ _ _ _ _).mp hl,
      (step_iff _ _ _ _ _ _ hc).mp hs, rep_inj he⟩
  · rintro ⟨w,z,hl,hs,rfl⟩
    refine ⟨rep w, observations_complete cs hb (Nat.mul_le_mul_left 2 hu) hs.before, ?_⟩
    have eq : applyMove (plan p,rep w,(rep (z.restrict G T)).2) = rep z := by
      change applyMove (plan p,rep w,List.ofFn z.missing) = rep z
      rw [applyMove_eq, Search.applyMove_eq hs]
    rw [eq]
    exact ⟨restrict_eq _ _ _, (step_iff _ _ _ _ _ _ hc).mpr hs,
      (consistent_iff _ _ _ _ _ _ _).mpr hl⟩

theorem pass_iff (hc : Represents 𝒞 cs) (hb : ∀ i, b i ≤ 2)
    (k : MoveKind) (hT : T.card ≤ 6) :
    pass (input G cs b,L,flag k,(bits T,rep y)) = true ↔
    (graphTables G 𝒞 b).Pass (layer G 𝒞 b L) k (T := T) y := by
  have hn : (input G cs b).2.2.length = n := List.length_ofFn
  simp only [pass, extend, List.any_eq_true, List.all_eq_true, hn, imp, Bool.and_eq_true]
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨p,rfl⟩ := plans_sound hq
    refine ⟨p, ?_⟩
    intro V htv hp hv
    have hs : sub (points (input G cs b,plan p),bits V) = true := by
      rw [points_eq, sub_sets]
      exact hp
    have hh := h _ ((masks_spec _ _ _).mpr ⟨V,hv,rfl⟩) ⟨(sub_sets T V).mpr htv, hs⟩
    exact (witness_iff b L V T y hc hb p hv).mp hh
  · rintro ⟨p, hw⟩
    change Proposal G k at p
    have hu : (T ∪ p.points).card ≤ 15 :=
      (card_union_le _ _).trans ((Nat.add_le_add hT p.small).trans (by decide))
    obtain ⟨w,z,_,hs,_⟩ := hw (T ∪ p.points) subset_union_left subset_union_right hu
    change Proposal.Step 𝒞 b p (T ∪ p.points) w z at hs
    have ho : (∑ i, p.old i) = 2 := by rw [← hs.fixed]; exact hs.two
    refine ⟨plan p, plans_complete cs b p ho, ?_⟩
    rintro u hU ⟨ht,hp⟩
    obtain ⟨V,hv,rfl⟩ := (masks_spec _ _ _).mp hU
    rw [points_eq, sub_sets] at hp
    exact (witness_iff b L V T y hc hb p hv).mpr (hw V ((sub_sets _ _).mp ht) hp hv)

end FourRestricted.Raw.BitSearch
