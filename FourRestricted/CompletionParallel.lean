-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.CompletionPaths

@[expose] public section

/-! The 1111 case. The first completion would separate a,b from c,d
on a short cycle. Thus a and c cannot have the same old neighbour,
nor can b and d. Either short cycle in the second completion would
need exactly such a common neighbour. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M N P : Word m} {a b c d u v : Fin n}
    {L K : Patches n} {C D : Finset (Fin m)} {F : Cycles m} {r p : Fin n → ℕ}
    {T : Finset (Fin n)}

theorem Clean.neighbor (cl : Clean G M T) (ha : a ∈ T) (deg : degree G M a = 1) :
    ∃ x ∉ T, Adj G M a x := by
  obtain ⟨x,adj⟩ := Adj.of_pos (G := G) (M := M) (u := a) (by rw [deg]; decide)
  exact ⟨x, fun hx => cl ha hx adj, adj⟩

theorem Fault.separate (z : Fault G F M L N C) (t : Fault G F M K P D)
    (cl : Clean G M T) (ha : a ∈ T) (hu : u ∈ T) (hc : c ∈ T)
    (au : a ≠ u) (ac : a ≠ c) (uc : u ≠ c)
    (da : degree G M a = 1) (dc : degree G M c = 1)
    (yes : a ∈ sites G C) (no : c ∉ sites G C)
    (left : (a,u) ∈ K) (right : (u,c) ∈ K) (hit : a ∈ sites G D) : False := by
  obtain ⟨x,hx,ax⟩ := cl.neighbor ha da
  obtain ⟨y,hy,cy⟩ := cl.neighbor hc dc
  have xy : x ≠ y := by
    rintro rfl
    exact no ((z.old cy).mpr ((z.old ax).mp yes))
  refine t.long ?_ (t.old ax.symm) (t.new left) (t.new right) (t.old cy) ((t.old ax).mp hit)
  simp
  grind

theorem Possible.parallel (hp : Possible G F r T p) (h : Critical G F r)
    (nd : [u,v,a,b,c,d].Nodup) (pa : p a = 1) (pb : p b = 1) (pc : p c = 1) (pd : p d = 1)
    (rd : Ready G T [(a,b),(c,u),(u,v),(v,d)])
    (deg : ∀ w, valency [(a,b),(c,u),(u,v),(v,d)] w + p w = r w)
    (rd' : Ready G T [(a,u),(u,c),(b,v),(v,d)])
    (deg' : ∀ w, valency [(a,u),(u,c),(b,v),(v,d)] w + p w = r w) : False := by
  obtain ⟨M,hm,cl,eq⟩ := hp
  obtain ⟨N,C,z⟩ := h.fault hm.1 (rd.build cl) (by rwa [eq])
  obtain ⟨P,D,t⟩ := h.fault hm.1 (rd'.build cl) (by rwa [eq])
  have ab := z.new (u := a) (v := b) (by simp)
  have cu := z.new (u := c) (v := u) (by simp)
  have uv := z.new (u := u) (v := v) (by simp)
  have vd := z.new (u := v) (v := d) (by simp)
  simp only [Ready] at rd
  obtain ⟨_,ha,hb,_,_,_,hc,hu,_,_,_,_,hv,_,_,_,_,hd,_⟩ := rd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have no : c ∉ sites G C := by
    intro hit
    obtain ⟨x,hx,cx⟩ := cl.neighbor hc (by rwa [eq])
    refine z.long ?_ (z.old cx.symm) cu uv vd ((z.old cx).mp hit)
    simp
    grind
  have yes : a ∈ sites G C := by
    obtain ⟨x,y,s,t⟩ := z.start
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at s
    grind
  have either : a ∈ sites G D ∨ b ∈ sites G D := by
    have au := t.new (u := a) (v := u) (by simp)
    have bv := t.new (u := b) (v := v) (by simp)
    obtain ⟨x,y,s,t⟩ := t.start
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at s
    grind
  rcases either with hit|hit
  · exact z.separate t cl ha hu hc (by grind) (by grind) (by grind) (by rwa [eq])
      (by rwa [eq]) yes no (by simp) (by simp) hit
  · exact z.separate t cl hb hv hd (by grind) (by grind) (by grind) (by rwa [eq])
      (by rwa [eq]) (ab.mp yes) (by grind) (by simp) (by simp) hit

end FourRestricted.Obstruction
