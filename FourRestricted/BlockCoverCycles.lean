-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Blocks

@[expose] public section

/-! Oriented names for a forbidden triangle or square. The same edge at
the start of both names makes the possible overlaps explicit. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {F : Cycles m}
  {u v w x y z : Fin n} {e f : Fin m}

structure Tri (G : Graph n m) (F : Cycles m) (u v w : Fin n) : Prop where
  uv : u ≠ v
  uw : u ≠ w
  vw : v ≠ w
  edges : ∃ i j k, Joins G i u v ∧ Joins G j v w ∧ Joins G k w u ∧
    ({i,j,k} : Finset (Fin m)) ∈ F

structure Quad (G : Graph n m) (F : Cycles m) (u v w x : Fin n) : Prop where
  uv : u ≠ v
  uw : u ≠ w
  ux : u ≠ x
  vw : v ≠ w
  vx : v ≠ x
  wx : w ≠ x
  edges : ∃ i j k l, Joins G i u v ∧ Joins G j v w ∧ Joins G k w x ∧
    Joins G l x u ∧ ({i,j,k,l} : Finset (Fin m)) ∈ F

theorem Tri.turn (h : Tri G F u v w) : Tri G F v w u := by
  obtain ⟨i,j,k,a,b,c,d⟩ := h.edges
  exact ⟨h.vw, h.uv.symm, h.uw.symm, j,k,i,b,c,a, by
    rwa [pair_comm k i, insert_comm j i]⟩

theorem Tri.flip (h : Tri G F u v w) : Tri G F v u w := by
  obtain ⟨i,j,k,a,b,c,d⟩ := h.edges
  exact ⟨h.uv.symm,h.vw,h.uw,i,k,j,a.symm,c.symm,b.symm,by rwa [pair_comm k j]⟩

theorem Quad.turn (h : Quad G F u v w x) : Quad G F v w x u := by
  obtain ⟨i,j,k,l,a,b,c,d,q⟩ := h.edges
  exact ⟨h.vw,h.vx,h.uv.symm,h.wx,h.uw.symm,h.ux.symm,j,k,l,i,b,c,d,a,by
    rwa [pair_comm l i, insert_comm k i, insert_comm j i]⟩

theorem Quad.flip (h : Quad G F u v w x) : Quad G F v u x w := by
  obtain ⟨i,j,k,l,a,b,c,d,q⟩ := h.edges
  exact ⟨h.uv.symm,h.vx,h.vw,h.ux,h.uw,h.wx.symm,i,l,k,j,a.symm,d.symm,c.symm,b.symm,by
    rwa [pair_comm k j, insert_comm l j, pair_comm l k]⟩

/-- A square with the two vertices opposite u and v unchanged, but
traversed in the reverse direction from u. -/
theorem Quad.back (h : Quad G F u v w x) : Quad G F u x w v := h.flip.turn

theorem joins_unique (a : Joins G e u v) (b : Joins G f u v) : e = f := by
  have he := G.ordered e
  have hf := G.ordered f
  apply G.simple
  rcases a with h|h <;> rcases b with k|k <;> rw [h] at he ⊢ <;> rw [k] at hf ⊢ <;>
    exact False.elim (he.not_ge hf.le)

theorem joins_end {P : Fin n → Fin n → Prop} (sym : ∀ {a b}, P a b → P b a)
    (a : Joins G e u v) : P (G.edge e).1 (G.edge e).2 ↔ P u v := by
  rcases a with h|h <;> rw [h]
  · exact ⟨sym, sym⟩

/-- Name a cycle starting at a specified edge. Here P records the
property to propagate along the cycle. -/
structure Stable (G : Graph n m) (F : Cycles m) (P : Fin n → Fin n → Prop) : Prop where
  sym : ∀ {a b}, P a b → P b a
  tri : ∀ {a b c}, P a b → Tri G F a b c → P b c ∧ P c a
  quad : ∀ {a b c d}, P a b → Quad G F a b c d → P b c ∧ P c d ∧ P d a

theorem tri_of_mem {i j k : Fin m} (ht : G.Triangle i j k)
    (hc : ({i,j,k} : Finset (Fin m)) ∈ F) :
    Tri G F (G.edge i).1 (G.edge i).2 (G.edge k).2 ∧
    Joins G k (G.edge i).2 (G.edge k).2 ∧ Joins G j (G.edge k).2 (G.edge i).1 := by
  obtain ⟨h₁,h₂,h₃⟩ := ht
  have hj : Joins G j (G.edge k).2 (G.edge i).1 := .inr (by rw [h₁, ← h₃])
  have hk : Joins G k (G.edge i).2 (G.edge k).2 := .inl (by rw [h₂])
  have lt : (G.edge i).2 < (G.edge k).2 := h₂.symm ▸ G.ordered k
  exact ⟨⟨(G.ordered i).ne, ((G.ordered i).trans lt).ne, lt.ne, i,k,j,.inl rfl,hk,hj,
    by rwa [pair_comm k j]⟩, hk, hj⟩

variable {P : Fin n → Fin n → Prop}

theorem Stable.step (h : Stable G F P) (hs : Short G F)
    (he : P (G.edge e).1 (G.edge e).2) (link : CoCyclic F e f) :
    P (G.edge f).1 (G.edge f).2 := by
  obtain ⟨C,hC,ec,fc⟩ := link
  rcases hs C hC with ⟨i,j,k,ht,rfl⟩ |
    ⟨a,b,c,d,i,j,k,l,ab,ac,ad,bc,bd,cd,hi,hj,hk,hl,rfl⟩
  · obtain ⟨t,hk,hj⟩ := tri_of_mem ht hC
    simp only [mem_insert, mem_singleton] at ec fc
    have hi : P (G.edge i).1 (G.edge i).2 := by
      rcases ec with rfl|rfl|rfl
      · exact he
      · exact (h.tri ((joins_end (P := P) h.sym hj).mp he) t.turn.turn).1
      · exact (h.tri ((joins_end (P := P) h.sym hk).mp he) t.turn).2
    obtain ⟨pk,pj⟩ := h.tri hi t
    rcases fc with rfl|rfl|rfl
    · exact hi
    · exact (joins_end (P := P) h.sym hj).mpr pj
    · exact (joins_end (P := P) h.sym hk).mpr pk
  · have q : Quad G F a b c d := ⟨ab,ac,ad,bc,bd,cd,i,j,k,l,hi,hj,hk,hl,hC⟩
    simp only [mem_insert, mem_singleton] at ec fc
    have pi : P a b := by
      rcases ec with rfl|rfl|rfl|rfl
      · exact (joins_end (P := P) h.sym hi).mp he
      · exact (h.quad ((joins_end (P := P) h.sym hj).mp he) q.turn).2.2
      · exact (h.quad ((joins_end (P := P) h.sym hk).mp he) q.turn.turn).2.1
      · exact (h.quad ((joins_end (P := P) h.sym hl).mp he) q.turn.turn.turn).1
    obtain ⟨pj,pk,pl⟩ := h.quad pi q
    rcases fc with rfl|rfl|rfl|rfl
    · exact (joins_end (P := P) h.sym hi).mpr pi
    · exact (joins_end (P := P) h.sym hj).mpr pj
    · exact (joins_end (P := P) h.sym hk).mpr pk
    · exact (joins_end (P := P) h.sym hl).mpr pl

theorem Stable.block (h : Stable G F P) (hs : Short G F)
    (he : P (G.edge e).1 (G.edge e).2) (link : SameBlock F e f) :
    P (G.edge f).1 (G.edge f).2 := by
  induction link with
  | refl => exact he
  | tail _ step ih => exact h.step hs ih step

/-- Three local consequences of the signature arguments. In the last
clause the reversed pair is the other square on the same four vertices. -/
structure Overlap (G : Graph n m) (F : Cycles m) : Prop where
  tt : ∀ {a b c d}, Tri G F a b c → Tri G F a b d → c ≠ d → Quad G F a c b d
  tq : ∀ {a b c d e}, Tri G F a b c → Quad G F a b d e → c = d ∨ c = e
  qq : ∀ {a b c d e f}, Quad G F a b c d → Quad G F a b e f →
    c = e ∨ d = f ∨ (c = f ∧ d = e)

end FourRestricted.Obstruction
