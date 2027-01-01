-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BlockCoverWalk

@[expose] public section

/-! Two squares with a common two-edge path force a two-vertex cover
of their entire block. The two opposite vertices are the hubs. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {F : Cycles m}
  {u v w x y z i j k : Fin n} {e : Fin m}

structure Seed (G : Graph n m) (F : Cycles m) (u v i j k : Fin n) : Prop where
  left : Quad G F u i v j
  right : Quad G F u i v k
  diff : j ≠ k

def Arm (G : Graph n m) (F : Cycles m) (u v i : Fin n) : Prop :=
  (∃ j k, Seed G F u v i j k) ∨ ∃ j k, Seed G F u v j i k

theorem Seed.swap (h : Seed G F u v i j k) : Seed G F v u i j k :=
  ⟨h.left.turn.flip,h.right.turn.flip,h.diff⟩

theorem Seed.rev (h : Seed G F u v i j k) : Seed G F u v i k j :=
  ⟨h.right,h.left,h.diff.symm⟩

theorem Seed.middle (h : Seed G F u v i j k) : Arm G F u v i := .inl ⟨j,k,h⟩

theorem Seed.side (h : Seed G F u v i j k) : Arm G F u v j := .inr ⟨i,k,h⟩

theorem Arm.swap (h : Arm G F u v i) : Arm G F v u i := by
  rcases h with ⟨_,_,s⟩ | ⟨_,_,s⟩
  · exact s.swap.middle
  · exact s.swap.side

theorem Arm.pair (h : Arm G F u v i) : ∃ j, Quad G F u i v j ∧ Arm G F u v j := by
  rcases h with ⟨_,_,s⟩ | ⟨_,_,s⟩
  · exact ⟨_,s.left,s.side⟩
  · exact ⟨_,s.left.back,s.middle⟩

theorem Arm.triangle (h : Arm G F u v i) (o : Overlap G F) (t : Tri G F u i x) : x = v := by
  rcases h with ⟨j,k,s⟩ | ⟨j,k,s⟩
  · rcases o.tq t s.left with a|rfl
    · exact a
    exact (o.tq t s.right).resolve_right s.diff
  rcases o.tq t s.left.back with a|rfl
  · exact a
  exact False.elim (s.diff ((o.tq t.turn.turn.flip s.right).resolve_left s.left.wx.symm))

theorem Arm.opposite (h : Arm G F u v i) (o : Overlap G F)
    (q : Quad G F u i x y) : x = v := by
  rcases h with ⟨j,k,s⟩ | ⟨j,k,s⟩
  · rcases o.qq q s.left with a|a|⟨a,b⟩
    · exact a
    · rcases o.qq q s.right with c|c|c
      · exact c
      · exact (s.diff (a.symm.trans c)).elim
      · exact (s.left.wx (c.2.symm.trans a)).elim
    rcases o.qq q s.right with c|c|c
    · exact c
    · exact (s.right.wx (b.symm.trans c)).elim
    · exact (s.diff (a.symm.trans c.1)).elim
  rcases o.qq q s.left.back with a|rfl|⟨rfl,rfl⟩
  · exact a
  · rcases o.qq q.back s.right with a|a|a
    · exact a
    · exact (s.diff a).elim
    · exact (s.left.wx a.2.symm).elim
  rcases o.qq q.turn.turn s.right.turn with a|a|a
  · exact (s.right.ux a).elim
  · exact (q.uv a.symm).elim
  · exact (s.diff a.2).elim

theorem Arm.extend (h : Arm G F u v i) (o : Overlap G F)
    (q : Quad G F u i x y) : x = v ∧ Arm G F u v y := by
  have eq := h.opposite o q
  subst x
  refine ⟨rfl, ?_⟩
  obtain ⟨j,q',hj⟩ := h.pair
  by_cases a : y = j
  · rwa [a]
  exact Seed.side ⟨q,q',a⟩

def Spoke (G : Graph n m) (F : Cycles m) (u v x y : Fin n) : Prop :=
  (x = u ∧ Arm G F u v y) ∨ (x = v ∧ Arm G F v u y) ∨
  (y = u ∧ Arm G F u v x) ∨ (y = v ∧ Arm G F v u x)

theorem Spoke.symm (h : Spoke G F u v x y) : Spoke G F u v y x := by
  unfold Spoke at *
  tauto

theorem Spoke.cls (o : Overlap G F) : SquareClass G F (Spoke G F u v) := by
  refine ⟨Spoke.symm, ?_, ?_⟩
  · intro a b h
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> obtain ⟨_,q,_⟩ := h.pair
    · exact ⟨_,_,q⟩
    · exact ⟨_,_,q⟩
    · exact ⟨_,_,q.flip⟩
    · exact ⟨_,_,q.flip⟩
  intro a b c d h q
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · obtain ⟨rfl,k⟩ := h.extend o q
    exact ⟨.inr (.inr (.inr ⟨rfl,h.swap⟩)),.inr (.inl ⟨rfl,k.swap⟩),
      .inr (.inr (.inl ⟨rfl,k⟩))⟩
  · obtain ⟨rfl,k⟩ := h.extend o q
    exact ⟨.inr (.inr (.inl ⟨rfl,h.swap⟩)),.inl ⟨rfl,k.swap⟩,
      .inr (.inr (.inr ⟨rfl,k⟩))⟩
  · obtain ⟨rfl,k⟩ := h.extend o q.flip
    exact ⟨.inl ⟨rfl,k⟩,.inr (.inr (.inr ⟨rfl,k.swap⟩)),.inr (.inl ⟨rfl,h.swap⟩)⟩
  · obtain ⟨rfl,k⟩ := h.extend o q.flip
    exact ⟨.inr (.inl ⟨rfl,k⟩),.inr (.inr (.inl ⟨rfl,k.swap⟩)),.inl ⟨rfl,h.swap⟩⟩

theorem Seed.cover (s : Seed G F u v i j k) (o : Overlap G F) (hs : Short G F)
    (l : Live G F e u i) : Covered G F e := by
  refine ((Spoke.cls (u := u) (v := v) o).stable o).cover hs l
    (.inl (.inl ⟨rfl,s.middle⟩)) {u,v} ?_ ?_
  · exact le_trans (card_le_two) (by decide)
  intro a b h
  rcases h with h|⟨c,t,h,_⟩
  · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · simp
  · simp
  · simp [h.triangle o t.turn.flip]
  · simp [h.triangle o t.turn.flip]

end FourRestricted.Obstruction
