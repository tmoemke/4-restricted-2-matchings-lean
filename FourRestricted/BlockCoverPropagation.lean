-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BlockCoverLarge

@[expose] public section

/-! If there are no two squares with a common two-edge path on five
vertices, every square in a block has the same vertices. A block without
squares consists of a single triangle or a single edge. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {F : Cycles m}
  {a b c d u v x y : Fin n} {e : Fin m} {S : Finset (Fin n)}

def NoSeed (G : Graph n m) (F : Cycles m) (e : Fin m) : Prop :=
  ∀ ⦃u v i j k⦄, Live G F e u i → Seed G F u v i j k → False

def NoSquare (G : Graph n m) (F : Cycles m) (e : Fin m) : Prop :=
  ∀ ⦃u v x y⦄, Live G F e u v → Quad G F u v x y → False

def OnSquare (G : Graph n m) (F : Cycles m) (e : Fin m) (S : Finset (Fin n))
    (u v : Fin n) : Prop :=
  Live G F e u v ∧ u ∈ S ∧ v ∈ S ∧ ∃ x ∈ S, ∃ y ∈ S, Quad G F u v x y

theorem NoSeed.same (h : NoSeed G F e) (o : Overlap G F) (l : Live G F e a b)
    (q : Quad G F a b c d) (r : Quad G F a b x y) :
    (c = x ∧ d = y) ∨ (c = y ∧ d = x) := by
  rcases o.qq q r with rfl|rfl|eq
  · exact .inl ⟨rfl, by_contra fun ne => h l ⟨q,r,ne⟩⟩
  · exact .inl ⟨by_contra (fun ne => h l.symm ⟨q.flip,r.flip,ne⟩),rfl⟩
  · exact .inr eq

theorem OnSquare.cls (h : NoSeed G F e) (o : Overlap G F) :
    SquareClass G F (OnSquare G F e S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a b ⟨l,ha,hb,c,hc,d,hd,q⟩
    exact ⟨l.symm,hb,ha,d,hd,c,hc,q.flip⟩
  · rintro a b ⟨_,_,_,c,_,d,_,q⟩
    exact ⟨c,d,q⟩
  rintro a b c d ⟨l,ha,hb,x,hx,y,hy,r⟩ q
  have cd : c ∈ S ∧ d ∈ S := by
    rcases h.same o l q r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩
  obtain ⟨hc,hd⟩ := cd
  obtain ⟨bc,cd,da⟩ := l.quad q
  exact ⟨⟨bc,hb,hc,d,hd,a,ha,q.turn⟩,⟨cd,hc,hd,a,ha,b,hb,q.turn.turn⟩,
    ⟨da,hd,ha,b,hb,c,hc,q.turn.turn.turn⟩⟩

theorem Live.ne (l : Live G F e a b) : a ≠ b := by
  obtain ⟨i,h,_⟩ := l
  have lt := G.ordered i
  rcases h with h|h <;> rw [h] at lt
  · exact lt.ne
  · exact lt.ne.symm

theorem NoSeed.cover (h : NoSeed G F e) (o : Overlap G F) (hs : Short G F)
    (l : Live G F e a b) (q : Quad G F a b c d) : Covered G F e := by
  have jab : OnSquare G F e {a,b,c,d} a b :=
    ⟨l,by simp,by simp,c,by simp,d,by simp,q⟩
  refine ((OnSquare.cls h o).stable o).cover hs l (.inl jab) {a,b,c} card_le_three ?_
  intro u v hp
  have both : u ∈ ({a,b,c,d} : Finset (Fin n)) ∧ v ∈ ({a,b,c,d} : Finset (Fin n)) ∧
      u ≠ v := by
    rcases hp with ⟨l',hu,hv,_⟩|⟨w,t,⟨_,hv,_⟩,⟨_,_,hu,_⟩⟩
    · exact ⟨hu,hv,l'.ne⟩
    · exact ⟨hu,hv,t.uv⟩
  simp only [mem_insert, mem_singleton] at both ⊢
  grind

def OnTri (G : Graph n m) (F : Cycles m) (e : Fin m) (S : Finset (Fin n))
    (u v : Fin n) : Prop :=
  Live G F e u v ∧ u ∈ S ∧ v ∈ S ∧ ∃ x ∈ S, Tri G F u v x

theorem OnTri.stable (h : NoSquare G F e) (o : Overlap G F) :
    Stable G F (OnTri G F e S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a b ⟨l,ha,hb,c,hc,t⟩
    exact ⟨l.symm,hb,ha,c,hc,t.flip⟩
  · rintro a b c ⟨l,ha,hb,d,hd,r⟩ t
    obtain ⟨bc,ca⟩ := l.tri t
    have eq : c = d := by
      by_contra ne
      exact h ca.symm (o.tt t r ne)
    subst d
    exact ⟨⟨bc,hb,hd,a,ha,t.turn⟩,⟨ca,hd,ha,b,hb,t.turn.turn⟩⟩
  · exact fun ⟨l,_⟩ q => (h l q).elim

theorem NoSquare.cover (h : NoSquare G F e) (o : Overlap G F) (hs : Short G F) :
    Covered G F e := by
  by_cases tr : ∃ a b c, Live G F e a b ∧ Tri G F a b c
  · obtain ⟨a,b,c,l,t⟩ := tr
    have jab : OnTri G F e {a,b,c} a b := ⟨l,by simp,by simp,c,by simp,t⟩
    exact (OnTri.stable h o).cover hs l jab {a,b,c} card_le_three (fun p => .inl p.2.1)
  have l : Live G F e (G.edge e).1 (G.edge e).2 := ⟨e,.inl rfl,.refl⟩
  have st : Stable G F (fun a b => Live G F e a b ∧ (a = (G.edge e).1 ∨ b = (G.edge e).1)) := by
    refine ⟨fun ⟨k,p⟩ => ⟨k.symm,p.symm⟩, ?_, ?_⟩
    · exact fun ⟨k,_⟩ t => (tr ⟨_,_,_,k,t⟩).elim
    · exact fun ⟨k,_⟩ q => (h k q).elim
  exact st.cover hs l ⟨l,.inl rfl⟩ {(G.edge e).1} (by simp) (fun p => by simpa using p.2)

theorem Overlap.blockCover (o : Overlap G F) (hs : Short G F) : BlockCover G F := by
  intro e
  by_cases h : NoSeed G F e
  · by_cases s : NoSquare G F e
    · exact s.cover o hs
    unfold NoSquare at s
    push Not at s
    obtain ⟨_,_,_,_,l,q,_⟩ := s
    exact h.cover o hs l q
  unfold NoSeed at h
  push Not at h
  obtain ⟨_,_,_,_,_,l,s,_⟩ := h
  exact s.cover o hs l

end FourRestricted.Obstruction
