-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.CompletionProjection

@[expose] public section

/-! No short cycle can meet a newly inserted path on five vertices.
For a path on four vertices the same conclusion holds when its end has
an old neighbour outside the path. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M N : Word m} {a b c d e f w : Fin n}
    {L : Patches n} {C : Finset (Fin m)} {F : Cycles m} {r p : Fin n → ℕ}
    {S T : Finset (Fin n)}

def Ready (G : Graph n m) (T : Finset (Fin n)) : Patches n → Prop
  | [] => True
  | (u,v)::L => Link G u v ∧ u ∈ T ∧ v ∈ T ∧ (u,v) ∉ L ∧ (v,u) ∉ L ∧ Ready G T L

theorem Ready.build (h : Ready G T L) (cl : Clean G M T) : Build G M L := by
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨u,v⟩ := p
    obtain ⟨l,hu,hv,uv,vu,s⟩ := h
    exact ⟨l,cl hu hv,uv,vu,ih s⟩

theorem Possible.fault (hp : Possible G F r T p) (h : Critical G F r) (rd : Ready G T L)
    (deg : ∀ w, valency L w + p w = r w) :
    ∃ M N C, Clean G M T ∧ degree G M = p ∧ Fault G F M L N C := by
  obtain ⟨M,hm,hc,eq⟩ := hp
  obtain ⟨N,C,hf⟩ := h.fault hm.1 (rd.build hc) (by rwa [eq])
  exact ⟨M,N,C,hc,eq,hf⟩

theorem Residue.cut (h : Residue G F r S M) (sub : T ⊆ insert a (insert b S))
    (adj : Adj G M a b) : Possible G F r T (fun w => reset r S w - incidence a b w) := by
  obtain ⟨N,hn,deg,le,no⟩ := adj.remove h.1
  refine ⟨N,hn,?_,?_⟩
  · intro u v hu hv z
    have j := sub hu
    have k := sub hv
    have o := le u v z
    simp only [mem_insert,h.outside o,h.outside o.symm,or_false] at j k
    have ne : u ≠ v := by
      obtain ⟨_,hi,_⟩ := o
      exact joins_diff hi
    rcases j with rfl|rfl <;> rcases k with eq|eq <;> subst_vars
    · exact ne rfl
    · exact no z
    · exact no z.symm
    · exact ne rfl
  · funext w
    change degree G N w = (if w ∈ S then 0 else r w) - _
    rw [← h.2,deg,Nat.add_sub_cancel_left]

theorem Fault.long (h : Fault G F M L N C) (nd : [a,b,c,d,e].Nodup)
    (ab : a ∈ sites G C ↔ b ∈ sites G C) (bc : b ∈ sites G C ↔ c ∈ sites G C)
    (cd : c ∈ sites G C ↔ d ∈ sites G C) (de : d ∈ sites G C ↔ e ∈ sites G C)
    (ha : a ∈ sites G C) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have hb := ab.mp ha
  have hc := bc.mp hb
  have hd := cd.mp hc
  have he := de.mp hd
  have eq := h.four (u := a) (v := b) (w := c) (x := d) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) ha hb hc hd he
  grind

theorem Possible.path3 (hp : Possible G F r T p) (h : Critical G F r)
    (nd : [a,b,c,d].Nodup) (rd : Ready G T [(a,b),(b,c),(c,d)])
    (deg : ∀ w, valency [(a,b),(b,c),(c,d)] w + p w = r w) (one : p a = 1) : False := by
  obtain ⟨M,N,C,cl,eq,z⟩ := hp.fault h rd deg
  obtain ⟨w,sel⟩ := Adj.of_pos (G := G) (M := M) (u := a) (by rw [eq,one]; decide)
  have ab := z.new (u := a) (v := b) (by simp)
  have bc := z.new (u := b) (v := c) (by simp)
  have cd := z.new (u := c) (v := d) (by simp)
  have ha : a ∈ sites G C := by
    obtain ⟨x,y,s,t⟩ := z.start
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at s
    grind
  have wa : w ∉ T := fun hw => cl rd.2.1 hw sel
  have diff : w ∉ [a,b,c,d] := by
    simp only [Ready] at rd
    simp only [List.mem_cons,List.not_mem_nil]
    grind
  exact z.long (List.nodup_cons.mpr ⟨diff,nd⟩) (z.old sel.symm) ab bc cd ((z.old sel).mp ha)

theorem Possible.path4 (hp : Possible G F r T p) (h : Critical G F r)
    (nd : [a,b,c,d,e].Nodup) (rd : Ready G T [(a,b),(b,c),(c,d),(d,e)])
    (deg : ∀ w, valency [(a,b),(b,c),(c,d),(d,e)] w + p w = r w) : False := by
  obtain ⟨M,N,C,_,_,z⟩ := hp.fault h rd deg
  have ab := z.new (u := a) (v := b) (by simp)
  have bc := z.new (u := b) (v := c) (by simp)
  have cd := z.new (u := c) (v := d) (by simp)
  have de := z.new (u := d) (v := e) (by simp)
  apply z.long nd ab bc cd de
  obtain ⟨x,y,s,t⟩ := z.start
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at s
  grind

/-- This covers both an open path of length five and a five-cycle. -/
theorem Possible.path5 (hp : Possible G F r T p) (h : Critical G F r)
    (nd : [a,b,c,d,e].Nodup) (rd : Ready G T [(a,b),(b,c),(c,d),(d,e),(e,f)])
    (deg : ∀ w, valency [(a,b),(b,c),(c,d),(d,e),(e,f)] w + p w = r w) : False := by
  obtain ⟨M,N,C,_,_,z⟩ := hp.fault h rd deg
  have ab := z.new (u := a) (v := b) (by simp)
  have bc := z.new (u := b) (v := c) (by simp)
  have cd := z.new (u := c) (v := d) (by simp)
  have de := z.new (u := d) (v := e) (by simp)
  apply z.long nd ab bc cd de
  obtain ⟨x,y,s,t⟩ := z.start
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at s
  grind

theorem Possible.cycle6 (hp : Possible G F r T p) (h : Critical G F r)
    (nd : [a,b,c,d,e].Nodup) (rd : Ready G T [(a,b),(b,c),(c,d),(d,e),(e,f),(f,a)])
    (deg : ∀ w, valency [(a,b),(b,c),(c,d),(d,e),(e,f),(f,a)] w + p w = r w) : False := by
  obtain ⟨M,N,C,_,_,z⟩ := hp.fault h rd deg
  have ab := z.new (u := a) (v := b) (by simp)
  have bc := z.new (u := b) (v := c) (by simp)
  have cd := z.new (u := c) (v := d) (by simp)
  have de := z.new (u := d) (v := e) (by simp)
  have ef := z.new (u := e) (v := f) (by simp)
  apply z.long nd ab bc cd de
  obtain ⟨x,y,s,t⟩ := z.start
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at s
  grind

end FourRestricted.Obstruction
