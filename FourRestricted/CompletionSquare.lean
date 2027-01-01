-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.CompletionPaths

@[expose] public section

/-! An inserted square on four unsaturated vertices must itself be
forbidden when it completes the matching to the required degrees. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M N : Word m} {a b c d : Fin n}
    {C : Finset (Fin m)} {F : Cycles m} {r p : Fin n → ℕ} {T : Finset (Fin n)}

theorem Possible.square (hp : Possible G F r T p) (h : Critical G F r)
    (nd : [a,b,c,d].Nodup) (rd : Ready G T [(a,b),(b,c),(c,d),(d,a)])
    (deg : ∀ w, valency [(a,b),(b,c),(c,d),(d,a)] w + p w = r w) :
    Quad G F a b c d := by
  obtain ⟨M,N,C,_,_,z⟩ := hp.fault h rd deg
  have ab := z.new (u := a) (v := b) (by simp)
  have bc := z.new (u := b) (v := c) (by simp)
  have cd := z.new (u := c) (v := d) (by simp)
  have ha : a ∈ sites G C := by
    obtain ⟨x,y,s,t⟩ := z.start
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at s
    grind
  have hb := ab.mp ha
  have hc := bc.mp hb
  have hd := cd.mp hc
  obtain ⟨i,hi,si⟩ := (z.selected a b).mpr (.inr (.inl (by simp)))
  obtain ⟨j,hj,sj⟩ := (z.selected b c).mpr (.inr (.inl (by simp)))
  obtain ⟨k,hk,sk⟩ := (z.selected c d).mpr (.inr (.inl (by simp)))
  obtain ⟨l,hl,sl⟩ := (z.selected d a).mpr (.inr (.inl (by simp)))
  have sub : ({i,j,k,l} : Finset (Fin m)) ⊆ C := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨z.closed ha (joins_star hi si),z.closed hb (joins_star hj sj),
      z.closed hc (joins_star hk sk),z.closed hd (joins_star hl sl)⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have ij := hi.symm.ne_of_ne hj (by grind)
  have ik : i ≠ k := fun eq => by
    subst i
    have := joins_same hi hk
    grind
  have il := hi.ne_of_ne hl.symm (by grind)
  have jk := hj.symm.ne_of_ne hk (by grind)
  have jl : j ≠ l := fun eq => by
    subst j
    have := joins_same hj hl
    grind
  have kl := hk.symm.ne_of_ne hl (by grind)
  have cd4 : ({i,j,k,l} : Finset (Fin m)).card = 4 := by simp [ij,ik,il,jk,jl,kl]
  have eq := eq_of_subset_of_card_le sub (z.length.trans_eq cd4.symm)
  exact ⟨by grind,by grind,by grind,by grind,by grind,by grind,i,j,k,l,hi,hj,hk,hl,
    by rw [eq]; exact z.mem⟩

end FourRestricted.Obstruction
