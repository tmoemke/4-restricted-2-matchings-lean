-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BlockCover
public import FourRestricted.DegreeExchange

@[expose] public section

/-! A sharper form of the block cover. In the case of two hubs, every
nonhub in the block has both hubs as neighbours. The possible hub edge
is left unrestricted. -/
namespace FourRestricted
open TriangleFree Finset

namespace Obstruction
variable {n m : ℕ} {G : Graph n m} {u v i j k x y : Fin n} {e : Fin m}
    {F : Cycles m} {P : Fin n → Fin n → Prop}

theorem Stable.reach (s : Stable G F P) (hs : Short G F)
    (start : Live G F e u v) (hp : P u v) (endpt : Live G F e x y) : P x y := by
  obtain ⟨a,ha,la⟩ := start
  obtain ⟨b,hb,lb⟩ := endpt
  have p := (joins_end (P := P) s.sym ha).mpr hp
  exact (joins_end (P := P) s.sym hb).mp (s.block hs p ((block_reverse la).trans lb))

def SmallBlock (G : Graph n m) (F : Cycles m) (e : Fin m) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ 4 ∧ ∀ ⦃x y⦄, Live G F e x y → x ∈ S

def Hubs (G : Graph n m) (F : Cycles m) (e : Fin m) (u v : Fin n) : Prop :=
  ∀ ⦃x y⦄, Live G F e x y → x ≠ u → x ≠ v →
    (y = u ∨ y = v) ∧ Live G F e u x ∧ Live G F e v x

theorem Seed.hubs (s : Seed G F u v i j k) (o : Overlap G F) (hs : Short G F)
    (l : Live G F e u i) : Hubs G F e u v := by
  have st := (Spoke.cls (u := u) (v := v) o).stable o
  have start : Extended G F (Spoke G F u v) u i := .inl (.inl ⟨rfl,s.middle⟩)
  intro x y live xu xv
  rcases st.reach hs l start live with h|⟨z,t,_,h⟩
  · rcases h with ⟨eq,_⟩|⟨eq,_⟩|⟨rfl,arm⟩|⟨rfl,arm⟩
    · exact (xu eq).elim
    · exact (xv eq).elim
    · obtain ⟨_,q,_⟩ := arm.pair
      exact ⟨.inl rfl,live.symm,(live.symm.quad q).1.symm⟩
    · obtain ⟨_,q,_⟩ := arm.pair
      exact ⟨.inr rfl,(live.symm.quad q).1.symm,live.symm⟩
  rcases h with ⟨rfl,arm⟩|⟨rfl,arm⟩|⟨eq,_⟩|⟨eq,_⟩
  · have eq := arm.triangle o t.turn.turn
    subst y
    exact ⟨.inr rfl,(live.tri t).2,live.symm⟩
  · have eq := arm.triangle o t.turn.turn
    subst y
    exact ⟨.inl rfl,live.symm,(live.tri t).2⟩
  · exact (xu eq).elim
  · exact (xv eq).elim

theorem NoSeed.smallBlock (h : NoSeed G F e) (o : Overlap G F) (hs : Short G F) :
    SmallBlock G F e := by
  by_cases sq : NoSquare G F e
  · by_cases tri : ∃ a b c, Live G F e a b ∧ Tri G F a b c
    · obtain ⟨a,b,c,l,t⟩ := tri
      have start : OnTri G F e {a,b,c} a b := ⟨l,by simp,by simp,c,by simp,t⟩
      exact ⟨{a,b,c},card_le_three.trans (by decide),fun _ _ live =>
        ((OnTri.stable sq o).reach hs l start live).2.1⟩
    let a := (G.edge e).1
    let b := (G.edge e).2
    have l : Live G F e a b := ⟨e,.inl rfl,.refl⟩
    let P := fun x y => Live G F e x y ∧
      x ∈ ({a,b} : Finset (Fin n)) ∧ y ∈ ({a,b} : Finset (Fin n))
    have st : Stable G F P := by
      exact ⟨fun ⟨k,p,q⟩ => ⟨k.symm,q,p⟩,fun ⟨k,_⟩ t => (tri ⟨_,_,_,k,t⟩).elim,
        fun ⟨k,_⟩ q => (sq k q).elim⟩
    exact ⟨{a,b},card_le_two.trans (by decide),fun _ _ live =>
      (st.reach hs l ⟨l,by simp,by simp⟩ live).2.1⟩
  unfold NoSquare at sq
  push Not at sq
  obtain ⟨a,b,c,d,l,q,_⟩ := sq
  have start : OnSquare G F e {a,b,c,d} a b := ⟨l,by simp,by simp,c,by simp,d,by simp,q⟩
  refine ⟨{a,b,c,d},card_le_four,?_⟩
  intro x y live
  rcases ((OnSquare.cls h o).stable o).reach hs l (.inl start) live with
    ⟨_,hx,_⟩|⟨_,_,_,_,_,hx,_⟩ <;> exact hx

end Obstruction

open Obstruction in
/-- Each block lies on at most four vertices or is a complete bipartite
graph with one part of size two, possibly augmented by the edge joining
those two vertices. -/
theorem block_structure {n m : ℕ} {G : Graph n m} {ℱ : Cycles m} {b : Fin n → ℕ}
    (hmin : MinimalObstruction G ℱ b) (hs : Short G ℱ) (hb : ∀ i, b i ≤ 2)
    (e : Fin m) :
    SmallBlock G ℱ e ∨ ∃ u v, u ≠ v ∧ Hubs G ℱ e u v := by
  have h : Critical G ℱ b := ⟨hmin,hs,hb⟩
  have o := h.overlap (universalExchange.masked hs hb)
  by_cases no : NoSeed G ℱ e
  · exact .inl (no.smallBlock o hs)
  unfold NoSeed at no
  push Not at no
  obtain ⟨u,v,_,_,_,l,s,_⟩ := no
  exact .inr ⟨u,v,s.left.uw,s.hubs o hs l⟩

end FourRestricted
