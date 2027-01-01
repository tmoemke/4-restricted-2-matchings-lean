-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.CompletionParallel

@[expose] public section

/-! The two squares vuab and vucd on six vertices. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset Signature

variable {n m : ℕ} {G : Graph n m} {u v a b c d : Fin n}
    {F : Cycles m} {r : Fin n → ℕ}

structure Six (G : Graph n m) (F : Cycles m) (u v a b c d : Fin n) : Prop where
  left : Quad G F v u a b
  right : Quad G F v u c d
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d

def region (u v a b c d : Fin n) : Finset (Fin n) := {u,v,a,b,c,d}

def profile (r : Fin n → ℕ) (u v a b c d : Fin n) (x : Fin 4 → ℕ) : Fin n → ℕ :=
  put4 a b c d (reset r {u,v}) x

theorem Six.data (s : Six G F u v a b c d) (h : Critical G F r) :
    [u,v,a,b,c,d].Nodup ∧ r u = 2 ∧ r v = 2 ∧ r a = 2 ∧ r b = 2 ∧ r c = 2 ∧ r d = 2 ∧
    Link G u v ∧ Link G v u ∧ Link G u a ∧ Link G a u ∧ Link G a b ∧ Link G b a ∧
    Link G b v ∧ Link G v b ∧ Link G u c ∧ Link G c u ∧ Link G c d ∧ Link G d c ∧
    Link G d v ∧ Link G v d := by
  obtain ⟨l,q,ac,ad,bc,bd⟩ := s
  obtain ⟨rv,ru,ra,rb,vu,ua,ab,bv,_⟩ := h.quad l
  obtain ⟨_,_,rc,rd,_,uc,cd,dv,_⟩ := h.quad q
  refine ⟨?_,ru,rv,ra,rb,rc,rd,vu.symm,vu,ua,ua.symm,ab,ab.symm,bv,bv.symm,
    uc,uc.symm,cd,cd.symm,dv,dv.symm⟩
  obtain ⟨_,_,_,_,_,_,_⟩ := l
  obtain ⟨_,_,_,_,_,_,_⟩ := q
  simp
  grind

/-- Neither witness can use the edge joining the two private vertices
of the other square. After removing that edge and its own cycle we
would be able to complete a matching by a five-edge path. -/
theorem Six.witnesses (s : Six G F u v a b c d) (h : Critical G F r) :
    Possible G F r (region u v a b c d) (profile r u v a b c d (four 0 0 2 2)) ∧
    Possible G F r (region u v a b c d) (profile r u v a b c d (four 2 2 0 0)) := by
  obtain ⟨_,_,_,_,_,_,_,_,M,hm⟩ := h.quad s.left
  obtain ⟨_,_,_,_,_,_,_,_,N,hn⟩ := h.quad s.right
  have info := s.data h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
  constructor
  · have sub : region u v a b c d ⊆ insert c (insert d {v,u,a,b}) := by
      simp [region,insert_subset_iff]
    refine hm.possible (hm.cleanTwo c d sub ?_) ?_
    · intro adj
      refine (hm.cut sub adj).path5 h (a := c) (b := u) (c := a) (d := b) (e := v) (f := d)
        ?_ ?_ ?_
      · simp; grind
      · simp [Ready,region]; grind
      · intro w
        simp only [valency,incidence,reset,mem_insert,mem_singleton]
        grind
    · intro w
      simp only [profile,put4,four,reset,mem_insert,mem_singleton]
      grind
  · have sub : region u v a b c d ⊆ insert a (insert b {v,u,c,d}) := by
      simp [region,insert_subset_iff]
    refine hn.possible (hn.cleanTwo a b sub ?_) ?_
    · intro adj
      refine (hn.cut sub adj).path5 h (a := a) (b := u) (c := c) (d := d) (e := v) (f := b)
        ?_ ?_ ?_
      · simp; grind
      · simp [Ready,region]; grind
      · intro w
        simp only [valency,incidence,reset,mem_insert,mem_singleton]
        grind
    · intro w
      simp only [profile,put4,four,reset,mem_insert,mem_singleton]
      grind

theorem Six.exclude0000 (s : Six G F u v a b c d) (h : Critical G F r) :
    ¬ Possible G F r (region u v a b c d) (profile r u v a b c d (four 0 0 0 0)) := by
  intro hp
  have info := s.data h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
  refine hp.cycle6 h (a := a) (b := b) (c := v) (d := d) (e := c) (f := u)
    ?_ ?_ ?_
  · simp; grind
  · simp [Ready,region]; grind
  · intro w
    simp only [valency,incidence,profile,put4,four,reset,mem_insert,mem_singleton]
    grind

theorem Six.exclude1122 (s : Six G F u v a b c d) (h : Critical G F r) :
    ¬ Possible G F r (region u v a b c d) (profile r u v a b c d (four 1 1 2 2)) := by
  intro hp
  have info := s.data h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
  refine hp.path3 h (a := a) (b := u) (c := v) (d := b)
    ?_ ?_ ?_ ?_
  · simp; grind
  · simp [Ready,region]; grind
  · intro w
    simp only [valency,incidence,profile,put4,four,reset,mem_insert,mem_singleton]
    grind
  · simp [profile,put4,four]

theorem Six.exclude1012 (s : Six G F u v a b c d) (h : Critical G F r) :
    ¬ Possible G F r (region u v a b c d) (profile r u v a b c d (four 1 0 1 2)) := by
  intro hp
  have info := s.data h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
  refine hp.path4 h (a := a) (b := b) (c := v) (d := u) (e := c)
    ?_ ?_ ?_
  · simp; grind
  · simp [Ready,region]; grind
  · intro w
    simp only [valency,incidence,profile,put4,four,reset,mem_insert,mem_singleton]
    grind

theorem Six.exclude0110 (s : Six G F u v a b c d) (h : Critical G F r) :
    ¬ Possible G F r (region u v a b c d) (profile r u v a b c d (four 0 1 1 0)) := by
  intro hp
  have info := s.data h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
  refine hp.path5 h (a := b) (b := a) (c := u) (d := v) (e := d) (f := c)
    ?_ ?_ ?_
  · simp; grind
  · simp [Ready,region]; grind
  · intro w
    simp only [valency,incidence,profile,put4,four,reset,mem_insert,mem_singleton]
    grind

theorem Six.exclude0121 (s : Six G F u v a b c d) (h : Critical G F r) :
    ¬ Possible G F r (region u v a b c d) (profile r u v a b c d (four 0 1 2 1)) := by
  intro hp
  have info := s.data h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
  refine hp.path4 h (a := b) (b := a) (c := u) (d := v) (e := d)
    ?_ ?_ ?_
  · simp; grind
  · simp [Ready,region]; grind
  · intro w
    simp only [valency,incidence,profile,put4,four,reset,mem_insert,mem_singleton]
    grind

theorem Six.exclude1210 (s : Six G F u v a b c d) (h : Critical G F r) :
    ¬ Possible G F r (region u v a b c d) (profile r u v a b c d (four 1 2 1 0)) := by
  intro hp
  have info := s.data h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
  refine hp.path4 h (a := a) (b := u) (c := v) (d := d) (e := c)
    ?_ ?_ ?_
  · simp; grind
  · simp [Ready,region]; grind
  · intro w
    simp only [valency,incidence,profile,put4,four,reset,mem_insert,mem_singleton]
    grind

theorem Six.exclude1001 (s : Six G F u v a b c d) (h : Critical G F r) :
    ¬ Possible G F r (region u v a b c d) (profile r u v a b c d (four 1 0 0 1)) := by
  intro hp
  have info := s.data h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
  refine hp.path5 h (a := a) (b := b) (c := v) (d := u) (e := c) (f := d)
    ?_ ?_ ?_
  · simp; grind
  · simp [Ready,region]; grind
  · intro w
    simp only [valency,incidence,profile,put4,four,reset,mem_insert,mem_singleton]
    grind

theorem Six.exclude2211 (s : Six G F u v a b c d) (h : Critical G F r) :
    ¬ Possible G F r (region u v a b c d) (profile r u v a b c d (four 2 2 1 1)) := by
  intro hp
  have info := s.data h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
  refine hp.path3 h (a := c) (b := u) (c := v) (d := d)
    ?_ ?_ ?_ ?_
  · simp; grind
  · simp [Ready,region]; grind
  · intro w
    simp only [valency,incidence,profile,put4,four,reset,mem_insert,mem_singleton]
    grind
  · simp [profile,put4,four]; grind

theorem Six.exclude1111 (s : Six G F u v a b c d) (h : Critical G F r) :
    ¬ Possible G F r (region u v a b c d) (profile r u v a b c d (four 1 1 1 1)) := by
  intro hp
  have info := s.data h
  refine hp.parallel h info.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [profile,put4,four]
  · simp [profile,put4,four]
  · simp [profile,put4,four]
  · simp [profile,put4,four]
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
    simp [Ready,region]; grind
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
    intro w
    simp only [valency,incidence,profile,put4,four,reset,mem_insert,mem_singleton]
    grind
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
    simp [Ready,region]; grind
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at info
    intro w
    simp only [valency,incidence,profile,put4,four,reset,mem_insert,mem_singleton]
    grind

theorem Six.impossible (s : Six G F u v a b c d) (h : Critical G F r)
    (hex : MaskedExchange G F r) : False := by
  have ex := exchange4 hex (region u v a b c d) (reset r {u,v}) s.left.wx s.ac s.ad
    s.bc s.bd s.right.wx
  obtain ⟨ha,hb⟩ := s.witnesses h
  exact squares_six ex ha hb (s.exclude0000 h) (s.exclude1122 h) (s.exclude1012 h)
    (s.exclude0110 h) (s.exclude0121 h) (s.exclude1210 h) (s.exclude1001 h) (s.exclude2211 h)
    (s.exclude1111 h)

end FourRestricted.Obstruction
