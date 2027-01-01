-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.CompletionEdges

@[expose] public section

/-! A completion must create a forbidden cycle. Every old or newly
inserted edge touching that cycle is forced onto the cycle. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M N : Word m} {u v w x y : Fin n} {i j k l : Fin m}
    {L : Patches n} {C : Finset (Fin m)} {F : Cycles m} {r : Fin n → ℕ}

def sites (G : Graph n m) (C : Finset (Fin m)) : Finset (Fin n) :=
  C.biUnion fun i => {(G.edge i).1,(G.edge i).2}

theorem mem_sites : u ∈ sites G C ↔ ∃ i ∈ C, (G.edge i).1 = u ∨ (G.edge i).2 = u := by
  simp [sites,eq_comm]

theorem joins_site (hi : Joins G i u v) (ic : i ∈ C) : u ∈ sites G C :=
  mem_sites.mpr ⟨i,ic,joins_incident hi⟩

theorem joins_pair (hi : Joins G i u v) :
    ({(G.edge i).1,(G.edge i).2} : Finset (Fin n)) = {u,v} := by
  rcases hi with h|h <;> rw [h]
  exact pair_comm v u

theorem tri_sites (hi : Joins G i u v) (hj : Joins G j v w) (hk : Joins G k w u) :
    sites G {i,j,k} = {u,v,w} := by
  rw [sites,biUnion_insert,biUnion_insert,singleton_biUnion,
    joins_pair hi,joins_pair hj,joins_pair hk]
  ext
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

theorem quad_sites (hi : Joins G i u v) (hj : Joins G j v w)
    (hk : Joins G k w x) (hl : Joins G l x u) : sites G {i,j,k,l} = {u,v,w,x} := by
  rw [sites,biUnion_insert,biUnion_insert,biUnion_insert,singleton_biUnion,
    joins_pair hi,joins_pair hj,joins_pair hk,joins_pair hl]
  ext
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

theorem sites_bound (hs : Short G F) (hc : C ∈ F) : (sites G C).card ≤ 4 ∧ C.card ≤ 4 := by
  rcases hs C hc with ⟨i,j,k,ht,rfl⟩|⟨a,b,c,d,i,j,k,l,_,_,_,_,_,_,hi,hj,hk,hl,rfl⟩
  · obtain ⟨_,hk,hj⟩ := tri_of_mem ht hc
    have hi : Joins G i (G.edge i).1 (G.edge i).2 := .inl rfl
    rw [pair_comm j k,tri_sites hi hk hj]
    exact ⟨card_le_three.trans (by decide),card_le_three.trans (by decide)⟩
  rw [quad_sites hi hj hk hl]
  exact ⟨card_le_four,card_le_four⟩

theorem saturated_site (hc : Contains M C) (hshort : IsTriangle G C ∨ IsSquare G C)
    (hdeg : degree G M = r) (hb : ∀ a, r a ≤ 2) (hu : u ∈ sites G C) :
    r u = 2 ∧ selectedStar G M u ⊆ C := by
  obtain ⟨i,hi,s|s⟩ := mem_sites.mp hu <;> subst u
  · exact (hc.saturated hshort hdeg hb i hi).1
  · exact (hc.saturated hshort hdeg hb i hi).2

structure Critical (G : Graph n m) (F : Cycles m) (r : Fin n → ℕ) : Prop where
  minimal : MinimalObstruction G F r
  short : Short G F
  bound : ∀ a, r a ≤ 2

structure Fault (G : Graph n m) (F : Cycles m) (M : Word m) (L : Patches n)
    (N : Word m) (C : Finset (Fin m)) : Prop where
  mem : C ∈ F
  small : (sites G C).card ≤ 4
  length : C.card ≤ 4
  start : ∃ u v, (u,v) ∈ L ∧ u ∈ sites G C
  selected : ∀ u v, Adj G N u v ↔ Adj G M u v ∨ (u,v) ∈ L ∨ (v,u) ∈ L
  closed : ∀ ⦃u⦄, u ∈ sites G C → selectedStar G N u ⊆ C

theorem Critical.fault (h : Critical G F r) (avoid : Avoids F M) (build : Build G M L)
    (deg : ∀ w, valency L w + degree G M w = r w) :
    ∃ N C, Fault G F M L N C := by
  obtain ⟨N,δ,spec⟩ := build.add
  have full : degree G N = r := funext fun w => (δ w).trans (deg w)
  have notavoids : ¬ Avoids F N := fun a => h.minimal.noFactor ⟨N,a,full⟩
  unfold Avoids at notavoids
  push Not at notavoids
  obtain ⟨C,hc,contained⟩ := notavoids
  obtain ⟨small,len⟩ := sites_bound h.short hc
  refine ⟨N,C,hc,small,len,?_,spec,fun _ hu =>
    (saturated_site contained (h.short _ hc) full h.bound hu).2⟩
  by_contra no
  apply avoid C hc
  intro i hi
  have j : Joins G i (G.edge i).1 (G.edge i).2 := .inl rfl
  rcases (spec _ _).mp ⟨i,j,contained i hi⟩ with ⟨k,hk,hsel⟩|a|a
  · exact (joins_unique hk j) ▸ hsel
  · exact (no ⟨_,_,a,joins_site j hi⟩).elim
  · exact (no ⟨_,_,a,joins_site j.symm hi⟩).elim

theorem Fault.force (h : Fault G F M L N C) (hi : Joins G i u v) (hu : u ∈ sites G C)
    (sel : Adj G N u v) : i ∈ C := by
  obtain ⟨j,hj,hsel⟩ := sel
  exact (joins_unique hj hi) ▸ h.closed hu (joins_star hj hsel)

theorem Fault.spread (h : Fault G F M L N C) (sel : Adj G N u v) :
    u ∈ sites G C ↔ v ∈ sites G C := by
  obtain ⟨i,hi,hsel⟩ := sel
  exact ⟨fun hu => joins_site hi.symm (h.closed hu (joins_star hi hsel)),
    fun hv => joins_site hi (h.closed hv (joins_star hi.symm hsel))⟩

theorem Fault.old (h : Fault G F M L N C) (sel : Adj G M u v) :
    u ∈ sites G C ↔ v ∈ sites G C := h.spread ((h.selected _ _).mpr (.inl sel))

theorem Fault.new (h : Fault G F M L N C) (sel : (u,v) ∈ L) :
    u ∈ sites G C ↔ v ∈ sites G C := h.spread ((h.selected _ _).mpr (.inr (.inl sel)))

theorem Fault.four (h : Fault G F M L N C)
    (uv : u ≠ v) (uw : u ≠ w) (ux : u ≠ x) (vw : v ≠ w) (vx : v ≠ x) (wx : w ≠ x)
    (hu : u ∈ sites G C) (hv : v ∈ sites G C) (hw : w ∈ sites G C) (hx : x ∈ sites G C)
    (hy : y ∈ sites G C) : y = u ∨ y = v ∨ y = w ∨ y = x := by
  have sub : ({u,v,w,x} : Finset (Fin n)) ⊆ sites G C := by
    simp [insert_subset_iff,hu,hv,hw,hx]
  have card : ({u,v,w,x} : Finset (Fin n)).card = 4 := by
    simp [uv,uw,ux,vw,vx,wx]
  have eq := eq_of_subset_of_card_le sub (h.small.trans_eq card.symm)
  simpa [← eq] using hy

end FourRestricted.Obstruction
