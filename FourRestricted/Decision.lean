-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BlockCover
public import FourRestricted.Certificate
public import FourRestricted.Path
public import FourRestricted.Search

@[expose] public section

/-! The table test decides a single augmentation. Its inputs are a
graph, the prescribed cycles, the exact target and an incumbent with
total deficit two. -/
namespace FourRestricted
open TriangleFree

variable {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {b : Fin n → ℕ} {M : Word m}

theorem minimal_block_cover (hmin : MinimalObstruction G 𝒞 b)
    (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2) : BlockCover G 𝒞 :=
  block_cover hmin hs hb (universalExchange.masked hs hb)

theorem factor_of_accepts (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2)
    {limit : ℕ} (yes : (graphTables G 𝒞 b).Accepts (Record.start b G M) limit) :
    ∃ N, Factor G 𝒞 b N := by
  by_contra no
  obtain ⟨ℱ, sub, hmin⟩ := exists_minimal_obstruction no
  have hc := minimal_block_cover hmin (hs.mono sub) hb
  exact rejects_of_cover hs hb hm gap sub hmin.noFactor hc limit yes

theorem accepts_iff (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2) :
    (graphTables G 𝒞 b).Accepts (Record.start b G M) (2 * n) ↔ ∃ N, Factor G 𝒞 b N :=
  ⟨factor_of_accepts hs hb hm gap, fun ⟨_, f⟩ => accepts_of_factor hs hb hm gap f⟩

theorem search_iff (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2) :
    Search.run G 𝒞 b M = true ↔ ∃ N, Factor G 𝒞 b N :=
  (Search.run_iff G 𝒞 b M hb).trans (accepts_iff hs hb hm gap)

def decideMasked (G : Graph n m) (𝒞 : Cycles m) : Recovery.Decision n m :=
  fun M a D => Search.run (Mask.graph D G) (Mask.cycles D 𝒞) a (Mask.pull D M)

theorem decideMasked_correct (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2) :
    Recovery.CorrectDecision G 𝒞 b (decideMasked G 𝒞) := by
  intro X a ha hx gap D allowed
  have h := (Mask.matching D allowed).mpr hx
  have size := Mask.size_eq D allowed G
  rw [← size] at gap
  exact (search_iff (Mask.short D hs) (fun v => (ha v).trans (hb v)) h gap).trans
    (Mask.hasFactor D)

end FourRestricted
