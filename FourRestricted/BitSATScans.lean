-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSATEntries
public import BitMatch.ScreenRange

@[expose] public section

/-! Interpretation of the finite scans computing each table entry. -/
namespace FourRestricted.Raw.BitSAT
open TriangleFree Finset BitMatch.Scan

variable {n m : ℕ} {G : Graph n m} {M X : Word m} {C D : Finset (Fin m)}
    {cs : Family} {b : Fin n → ℕ} {i j e : Fin m} {v : Fin n}

theorem bit_edge : (edgeList (trial G cs b M D)).getD e.val (0,0) =
    ((G.edge e).1.val,(G.edge e).2.val) := by
  unfold edgeList trial near input edges
  exact ofFn_at _ _ _

theorem bit_demand : (demand (trial G cs b M D)).getD v.val 0 = b v :=
  ofFn_at _ _ _

theorem bit_inc : (trial G cs b M D).1.2.getD e.val false = M e :=
  ofFn_at _ _ _

theorem bit_mask : (trial G cs b M D).2 = List.ofFn (maskWord D) := rfl

theorem bits_true : (bits C).getD e.val false = true ↔ e ∈ C := by
  simp only [bits,ofFn_at,decide_eq_true_eq]

theorem star_iff : star (trial G cs b M D,List.ofFn X,e.val,v.val) = true ↔
    e ∈ selectedStar G X v := by
  simp only [star,ofFn_at,bit_edge,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    ← Fin.ext_iff,mem_selectedStar]

theorem incumbent_iff : incumbent (trial G cs b M D,e.val,v.val) = true ↔
    e ∈ selectedStar G M v := by
  unfold incumbent
  exact star_iff (G := G) (X := M) (cs := cs) (b := b) (M := M) (D := D)

theorem available_eq : available (trial G cs b M D,v.val) = degree G (maskWord D) v := by
  simp only [available,position_range,BitMatch.Scan.card_range,bit_mask,← card_selectedStar]
  apply congrArg Finset.card
  ext e
  simp only [mem_filter,mem_univ,true_and,star_iff]

theorem unitCheck_iff : unitCheck (trial G cs b M D,tag X i j) = true ↔
    (M i = false → (X i = true ↔ i ∈ D)) := by
  simp only [unitCheck,tag,bit_inc,bit_mask,ofFn_at,maskWord,Bool.or_eq_true,decide_eq_true_eq]
  cases M i <;> cases X i <;> simp

theorem scope_iff : scope (trial G cs b M D,tag X i j,v.val) = true ↔
    selectedStar G M v ⊆ {i,j} := by
  simp only [scope,position_range,all_range,imp_test,incumbent_iff,covered_tag]
  exact ⟨fun h _ he => h _ he,fun h _ he => h he⟩

theorem picked_eq (sub : selectedStar G M v ⊆ {i,j}) :
    picked (trial G cs b M D,tag X i j,v.val) =
      ((selectedStar G M v).filter fun e => X e = true).card := by
  simp only [picked,position_range,BitMatch.Scan.card_range]
  apply congrArg Finset.card
  ext e
  simp only [mem_filter,mem_univ,true_and,Bool.and_eq_true,incumbent_iff,selected_tag]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩

theorem fixed_eq : fixed (trial G cs b M D,v.val) =
    (selectedStar G (maskWord D) v \ selectedStar G M v).card := by
  simp only [fixed,position_range,BitMatch.Scan.card_range,bit_mask]
  apply congrArg Finset.card
  ext e
  simp only [mem_filter,mem_univ,true_and,Bool.and_eq_true,no_test,star_iff,
    incumbent_iff,mem_sdiff]

theorem degreeCheck_iff : degreeCheck (trial G cs b M D,tag X i j,v.val) = true ↔
    (selectedStar G M v ⊆ {i,j} →
      ((selectedStar G M v).filter fun e => X e = true).card +
        (selectedStar G (maskWord D) v \ selectedStar G M v).card = b v) := by
  simp only [degreeCheck,imp_test,scope_iff,decide_eq_true_eq,fixed_eq,bit_demand]
  exact ⟨fun h sub => by rw [← picked_eq (X := X) (cs := cs) (b := b) (D := D) sub]; exact h sub,
    fun h sub => by rw [picked_eq sub]; exact h sub⟩

theorem tight_iff : tight (trial G cs b M D,v.val) = true ↔ degree G (maskWord D) v = b v := by
  simp only [tight,decide_eq_true_eq,available_eq,bit_demand]

theorem free_iff : free (trial G cs b M D,bits C,e.val) = true ↔ e ∈ freePart G M b D C := by
  simp only [free,Bool.and_eq_true,bit_inc,bit_edge,bits_true,no_test,tight_iff,
    freePart,mem_filter,ne_eq,and_assoc]

theorem inMask_iff : inMask (trial G cs b M D,bits C) = true ↔ C ⊆ D := by
  simp only [inMask,position_range,all_range,imp_test,bits_true,bit_mask,ofFn_at,maskWord,
    decide_eq_true_eq]
  exact ⟨fun h _ he => h _ he,fun h _ he => h he⟩

theorem cycleCheck_iff : cycleCheck (trial G cs b M D,tag X i j,bits C) = true ↔
    (C ⊆ D → freePart G M b D C ⊆ {i,j} → ¬ Contains X (freePart G M b D C)) := by
  simp only [cycleCheck,imp_test,inMask_iff,no_test,position_range,all_range,free_iff,selected_tag]
  exact ⟨fun h sub hsub sel => h sub (fun e he => ⟨hsub he,sel e he⟩),
    fun h sub bad => h sub (fun _ he => (bad _ he).1) (fun _ he => (bad _ he).2)⟩

theorem inspect_iff {𝒞 : Cycles m} (rep : Represents 𝒞 cs) :
    inspect (trial G cs b M D,tag X i j) = true ↔ Local G 𝒞 b M D X i j := by
  have n' : (demand (trial G cs b M D)).length = n := by simp [demand,trial,near,input]
  have cs' : pool (trial G cs b M D) = cs := rfl
  simp only [inspect,Bool.and_eq_true,unitCheck_iff,n',all_range,degreeCheck_iff,cs',
    Local,and_assoc]
  rw [List.all_eq_true (l := cs)]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · intro test C hc
    exact cycleCheck_iff.mp (test _ (rep.2 C hc))
  · intro h c hc
    obtain ⟨C,hC,rfl⟩ := rep.1 c hc
    exact cycleCheck_iff.mpr (h C hC)

end FourRestricted.Raw.BitSAT
