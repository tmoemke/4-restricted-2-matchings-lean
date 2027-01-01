-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSATTable
public import FourRestricted.BitSATLocal

@[expose] public section

/-! Interpretation of table addresses as pairs of assigned edges. -/
namespace FourRestricted.Raw.BitSAT
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M X : Word m} {D : Finset (Fin m)}
    {cs : Family} {b : Fin n → ℕ} {i j e : Fin m}

def tag (X : Word m) (i j : Fin m) : Entry := ((i.val,X i),(j.val,X j))

theorem mem_literals (m i : ℕ) (x : Bool) : (i,x) ∈ literals m ↔ i < m := by
  cases x <;> simp [literals]

theorem tag_entry (X : Word m) (i j : Fin m) : tag X i j ∈ entries m := by
  unfold entries
  refine List.mem_flatMap.mpr ⟨(i.val,X i),(mem_literals _ _ _).mpr i.isLt,?_⟩
  exact List.mem_map.mpr ⟨(j.val,X j),(mem_literals _ _ _).mpr j.isLt,rfl⟩

theorem covered_tag : covered (tag X i j,e.val) = true ↔ e ∈ ({i,j} : Finset (Fin m)) := by
  simp only [covered,tag,Bool.or_eq_true,decide_eq_true_eq,← Fin.ext_iff,mem_insert,mem_singleton]

theorem selected_tag :
    selected (tag X i j,e.val) = true ↔ e ∈ ({i,j} : Finset (Fin m)) ∧ X e = true := by
  simp only [selected,tag,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    ← Fin.ext_iff,mem_insert,mem_singleton]
  grind

theorem edgeList_length : (edgeList (trial G cs b M D)).length = m := by
  simp [edgeList,trial,near,input,edges]

theorem position_range : position (trial G cs b M D) = List.range m := by
  rw [position,edgeList_length]

theorem tag_lit : (lit (List.ofFn X) i.val,lit (List.ofFn X) j.val) = tag X i j := by
  simp [lit,List.getD_eq_getElem?_getD,tag]

theorem valid_iff :
    Valid (initial (trial G cs b M D)) (List.ofFn X) ↔
      ∀ i j, inspect (trial G cs b M D,tag X i j) = true := by
  simp only [Valid,List.length_ofFn,initial,edgeList_length]
  constructor
  · intro h i j
    rw [← tag_lit]
    exact (List.mem_filter.mp (h i.val i.isLt j.val j.isLt)).2
  · intro h i hi j hj
    have eq := tag_lit (X := X) (i := ⟨i,hi⟩) (j := ⟨j,hj⟩)
    rw [eq]
    exact List.mem_filter.mpr ⟨tag_entry _ _ _,h _ _⟩

theorem exists_word {xs : List Bool} (len : xs.length = m) : ∃ X : Word m, xs = List.ofFn X := by
  refine ⟨fun i => xs.getD i.val false,?_⟩
  apply List.ext_getElem (by simp [len])
  intro i hi _
  simp [List.getD_eq_getElem?_getD,hi]

end FourRestricted.Raw.BitSAT
