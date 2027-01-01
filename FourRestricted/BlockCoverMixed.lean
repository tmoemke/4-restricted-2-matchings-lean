-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.CompletionPaths

@[expose] public section

/-! Comparing a triangle uva and square vucd. If the triangle witness
uses cd, removing it gives a completion by the path c-u-a-v-d. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset Signature

variable {n m : ℕ} {G : Graph n m} {u v a c d : Fin n}
    {F : Cycles m} {r : Fin n → ℕ}

theorem Critical.mixed (h : Critical G F r) (hex : MaskedExchange G F r)
    (s : Tri G F u v a) (t : Quad G F v u c d) (ac : a ≠ c) (ad : a ≠ d) : False := by
  obtain ⟨ru,rv,ra,l₁,l₂,l₃,M,hm⟩ := h.tri s
  obtain ⟨_,_,rc,rd,l₄,l₅,l₆,l₇,N,hn⟩ := h.quad t
  obtain ⟨uv,ua,va,_⟩ := s
  obtain ⟨_,vc,vd,uc,ud,cd,_⟩ := t
  have l₈ := l₃.symm
  have l₉ := l₂.symm
  have l₁₀ := l₅.symm
  have l₁₁ := l₇.symm
  let T : Finset (Fin n) := {u,v,a,c,d}
  let g := reset r {u,v}
  have ex := exchange3 hex T g ac ad cd
  have ha : Possible G F r T (put3 a c d g (three 0 2 2)) := by
    have sub : T ⊆ insert c (insert d {u,v,a}) := by simp [T,insert_subset_iff]
    refine hm.possible (hm.cleanTwo c d sub ?_) ?_
    · intro adj
      refine (hm.cut sub adj).path4 h (a := c) (b := u) (c := a) (d := v) (e := d) ?_ ?_ ?_
      · simp; grind
      · simp [Ready,T]; grind
      · intro w
        simp only [valency,incidence,reset,mem_insert,mem_singleton]
        grind
    · intro w
      simp only [put3,three,g,reset,mem_insert,mem_singleton]
      grind
  have hb : Possible G F r T (put3 a c d g (three 2 0 0)) := by
    refine hn.possible (hn.cleanOne a ?_) ?_
    · simp [T,insert_subset_iff]
    · intro w
      simp only [put3,three,g,reset,mem_insert,mem_singleton]
      grind
  rcases triangle_square_five ex ha hb with hp|hp|hp
  · have l₁₂ := l₆.symm
    refine hp.path5 h (a := u) (b := a) (c := v) (d := d) (e := c) (f := u) ?_ ?_ ?_
    · simp; grind
    · simp [Ready,T]; grind
    · intro w
      simp only [valency,incidence,put3,three,g,reset,mem_insert,mem_singleton]
      grind
  · refine hp.path3 h (a := a) (b := v) (c := u) (d := c) ?_ ?_ ?_ ?_
    · simp; grind
    · simp [Ready,T]; grind
    · intro w
      simp only [valency,incidence,put3,three,g,reset,mem_insert,mem_singleton]
      grind
    · simp [put3,three]
  · refine hp.path3 h (a := a) (b := u) (c := v) (d := d) ?_ ?_ ?_ ?_
    · simp; grind
    · simp [Ready,T]; grind
    · intro w
      simp only [valency,incidence,put3,three,g,reset,mem_insert,mem_singleton]
      grind
    · simp [put3,three]

theorem Critical.tq (h : Critical G F r) (hex : MaskedExchange G F r)
    (s : Tri G F u v a) (t : Quad G F u v c d) : a = c ∨ a = d := by
  by_contra! hne
  exact h.mixed hex s t.flip hne.2 hne.1

end FourRestricted.Obstruction
