-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BlockCoverCycles

@[expose] public section

/-! Propagating a square property through triangles and along blocks. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {F : Cycles m}
  {u v w x y z : Fin n} {e f : Fin m} {P : Fin n → Fin n → Prop}

def Live (G : Graph n m) (F : Cycles m) (e : Fin m) (u v : Fin n) : Prop :=
  ∃ f, Joins G f u v ∧ SameBlock F e f

theorem Live.symm (h : Live G F e u v) : Live G F e v u := by
  obtain ⟨f,hf,lk⟩ := h
  exact ⟨f,hf.symm,lk⟩

theorem Live.step {C : Finset (Fin m)} {i j : Fin m}
    (h : Live G F e u v) (hc : C ∈ F) (hi : Joins G i u v) (ic : i ∈ C)
    (hj : Joins G j w x) (jc : j ∈ C) : Live G F e w x := by
  obtain ⟨f,hf,lk⟩ := h
  have eq := joins_unique hf hi
  subst f
  exact ⟨j,hj,lk.tail ⟨C,hc,ic,jc⟩⟩

theorem Live.tri (h : Live G F e u v) (t : Tri G F u v w) : Live G F e v w ∧ Live G F e w u := by
  obtain ⟨_,_,_,a,b,c,q⟩ := t.edges
  exact ⟨h.step q a (by simp) b (by simp), h.step q a (by simp) c (by simp)⟩

theorem Live.quad (h : Live G F e u v) (t : Quad G F u v w x) :
    Live G F e v w ∧ Live G F e w x ∧ Live G F e x u := by
  obtain ⟨_,_,_,_,a,b,c,d,q⟩ := t.edges
  exact ⟨h.step q a (by simp) b (by simp), h.step q a (by simp) c (by simp),
    h.step q a (by simp) d (by simp)⟩

theorem block_reverse (lk : SameBlock F e f) : SameBlock F f e := by
  induction lk with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨C,hc,a,b⟩ := step
    exact ih.head ⟨C,hc,b,a⟩

def Covered (G : Graph n m) (F : Cycles m) (e : Fin m) : Prop :=
  ∃ U : Finset (Fin n), U.card ≤ 3 ∧
    ∀ f, SameBlock F e f → (G.edge f).1 ∈ U ∨ (G.edge f).2 ∈ U

theorem Stable.cover (h : Stable G F P) (hs : Short G F)
    (live : Live G F e u v) (hp : P u v)
    (U : Finset (Fin n)) (small : U.card ≤ 3)
    (hits : ∀ {a b}, P a b → a ∈ U ∨ b ∈ U) : Covered G F e := by
  obtain ⟨i,hi,lk⟩ := live
  have start := (joins_end (P := P) h.sym hi).mpr hp
  exact ⟨U,small,fun f reach => hits (h.block hs start ((block_reverse lk).trans reach))⟩

structure SquareClass (G : Graph n m) (F : Cycles m) (P : Fin n → Fin n → Prop) : Prop where
  sym : ∀ {a b}, P a b → P b a
  existsSq : ∀ {a b}, P a b → ∃ c d, Quad G F a b c d
  extend : ∀ {a b c d}, P a b → Quad G F a b c d → P b c ∧ P c d ∧ P d a

def Extended (G : Graph n m) (F : Cycles m) (P : Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
  P u v ∨ ∃ w, Tri G F u v w ∧ P v w ∧ P w u

theorem SquareClass.tri (cl : SquareClass G F P) (o : Overlap G F)
    (hp : Extended G F P u v) (t : Tri G F u v w) :
    Extended G F P v w ∧ Extended G F P w u := by
  rcases hp with h|⟨x,tx,hvx,hxu⟩
  · obtain ⟨a,b,q⟩ := cl.existsSq h
    obtain ⟨hva,_,hbu⟩ := cl.extend h q
    rcases o.tq t q with rfl|rfl
    · exact ⟨.inl hva, .inr ⟨_, t.turn.turn,h,hva⟩⟩
    · exact ⟨.inr ⟨_, t.turn,hbu,h⟩, .inl hbu⟩
  · by_cases eq : x = w
    · subst x
      exact ⟨.inl hvx, .inl hxu⟩
    have q := o.tt tx t eq
    obtain ⟨_,hvw,hwu⟩ := cl.extend (cl.sym hxu) q
    exact ⟨.inl hvw, .inl hwu⟩

theorem SquareClass.stable (cl : SquareClass G F P) (o : Overlap G F) :
    Stable G F (Extended G F P) := by
  refine ⟨?_, fun h t => cl.tri o h t, ?_⟩
  · intro a b h
    rcases h with h|⟨c,t,hbc,hca⟩
    · exact .inl (cl.sym h)
    · exact .inr ⟨c,t.flip,cl.sym hca,cl.sym hbc⟩
  intro a b c d h q
  have ab : P a b := by
    rcases h with h|⟨x,t,hbx,hxa⟩
    · exact h
    rcases o.tq t q with rfl|rfl
    · exact (cl.extend hbx q.turn).2.2
    · exact (cl.extend hxa q.turn.turn.turn).1
  obtain ⟨hbc,hcd,hda⟩ := cl.extend ab q
  exact ⟨.inl hbc, .inl hcd, .inl hda⟩

end FourRestricted.Obstruction
