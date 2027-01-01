-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BlockCoverPairs
public import FourRestricted.BlockCoverMixed
public import FourRestricted.BlockCoverSix
public import FourRestricted.BlockCoverPropagation

@[expose] public section

/-! Structure of blocks in a minimal family obstructing a factor. -/
namespace FourRestricted
open TriangleFree

namespace Obstruction
variable {n m : ℕ} {G : Graph n m} {a b c d e f : Fin n}
    {F : Cycles m} {r : Fin n → ℕ}

theorem Critical.qq (h : Critical G F r) (hex : MaskedExchange G F r)
    (s : Quad G F a b c d) (t : Quad G F a b e f) :
    c = e ∨ d = f ∨ (c = f ∧ d = e) := by
  by_cases ce : c = e
  · exact .inl ce
  by_cases df : d = f
  · exact .inr (.inl df)
  by_cases cf : c = f
  · subst f
    by_cases de : d = e
    · exact .inr (.inr ⟨rfl,de⟩)
    exact (h.crossing hex s t.flip de).elim
  by_cases de : d = e
  · subst e
    exact (h.crossing hex t s.flip (Ne.symm cf)).elim
  have six : Six G F b a c d e f := ⟨s,t,ce,cf,de,df⟩
  exact (six.impossible h hex).elim

theorem Critical.overlap (h : Critical G F r) (hex : MaskedExchange G F r) : Overlap G F :=
  ⟨h.tt hex,h.tq hex,h.qq hex⟩

end Obstruction

/-- In a minimal family of forbidden triangles and squares obstructing a
factor, each block of edges admits a vertex cover of size at most three. -/
theorem block_cover {n m : ℕ} {G : Graph n m} {ℱ : Cycles m} {b : Fin n → ℕ}
    (hmin : MinimalObstruction G ℱ b) (hs : Short G ℱ) (hb : ∀ i, b i ≤ 2)
    (hex : MaskedExchange G ℱ b) : BlockCover G ℱ := by
  have h : Obstruction.Critical G ℱ b := ⟨hmin,hs,hb⟩
  exact (h.overlap hex).blockCover hs

end FourRestricted
