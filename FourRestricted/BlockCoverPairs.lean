-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.CompletionSquare

@[expose] public section

/-! The two comparisons with exactly one private vertex on each cycle. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset Signature

variable {n m : ℕ} {G : Graph n m} {u v a b c x y : Fin n}
    {F : Cycles m} {r : Fin n → ℕ}

theorem Critical.tt (h : Critical G F r) (hex : MaskedExchange G F r)
    (s : Tri G F u v a) (t : Tri G F u v b) (ab : a ≠ b) : Quad G F u a v b := by
  obtain ⟨ru,rv,ra,l₁,l₂,l₃,M,hm⟩ := h.tri s
  obtain ⟨_,_,rb,_,l₄,l₅,N,hn⟩ := h.tri t
  obtain ⟨uv,ua,va,_⟩ := s
  obtain ⟨_,ub,vb,_⟩ := t
  let T : Finset (Fin n) := {u,v,a,b}
  let g := reset r {u,v}
  have ex := exchange2 hex T g ab
  have ha : Possible G F r T (put2 a b g (two 0 2)) := by
    refine hm.possible (hm.cleanOne b ?_) ?_
    · simp [T,insert_subset_iff]
    · intro w
      simp only [put2,two,g,reset,mem_insert,mem_singleton]
      grind
  have hb : Possible G F r T (put2 a b g (two 2 0)) := by
    refine hn.possible (hn.cleanOne a ?_) ?_
    · simp [T,insert_subset_iff]
    · intro w
      simp only [put2,two,g,reset,mem_insert,mem_singleton]
      grind
  rcases two_private ex ha hb with hp|hp
  · exfalso
    refine hp.path3 h (a := a) (b := u) (c := v) (d := b) ?_ ?_ ?_ ?_
    · simp; grind
    · simp [Ready,T]; grind
    · intro w
      simp only [valency,incidence,put2,two,g,reset,mem_insert,mem_singleton]
      grind
    · simp [put2,two]
  · have l₆ := l₃.symm
    have l₇ := l₂.symm
    refine hp.square h ?_ ?_ ?_
    · simp; grind
    · simp [Ready,T]; grind
    · intro w
      simp only [valency,incidence,put2,two,g,reset,mem_insert,mem_singleton]
      grind

/-- The third common vertex has different neighbours along the shared
edge in the two squares. -/
theorem Critical.crossing (h : Critical G F r) (hex : MaskedExchange G F r)
    (s : Quad G F a b c x) (t : Quad G F b a c y) (xy : x ≠ y) : False := by
  obtain ⟨ra,rb,rc,rx,l₁,l₂,l₃,l₄,M,hm⟩ := h.quad s
  obtain ⟨_,_,_,ry,_,l₅,l₆,l₇,N,hn⟩ := h.quad t
  obtain ⟨ab,ac,ax,bc,bx,cx,_⟩ := s
  obtain ⟨_,_,by',_,ay,cy,_⟩ := t
  let T : Finset (Fin n) := {a,b,c,x,y}
  let g := reset r {a,b,c}
  have ex := exchange2 hex T g xy
  have ha : Possible G F r T (put2 x y g (two 0 2)) := by
    refine hm.possible (hm.cleanOne y ?_) ?_
    · simp [T,insert_subset_iff]
    · intro w
      simp only [put2,two,g,reset,mem_insert,mem_singleton]
      grind
  have hb : Possible G F r T (put2 x y g (two 2 0)) := by
    refine hn.possible (hn.cleanOne x ?_) ?_
    · simp [T,insert_subset_iff]
    · intro w
      simp only [put2,two,g,reset,mem_insert,mem_singleton]
      grind
  rcases two_private ex ha hb with hp|hp
  · refine hp.path4 h (a := x) (b := a) (c := b) (d := c) (e := y) ?_ ?_ ?_
    · simp; grind
    · simp [Ready,T]; grind
    · intro w
      simp only [valency,incidence,put2,two,g,reset,mem_insert,mem_singleton]
      grind
  · have l₈ := l₁.symm
    have l₉ := l₄.symm
    have l₁₀ := l₃.symm
    refine hp.path5 h (a := b) (b := a) (c := x) (d := c) (e := y) (f := b) ?_ ?_ ?_
    · simp; grind
    · simp [Ready,T]; grind
    · intro w
      simp only [valency,incidence,put2,two,g,reset,mem_insert,mem_singleton]
      grind

end FourRestricted.Obstruction
