-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSATScans

@[expose] public section

/-! Correctness of residual recovery from the input lists. -/
namespace FourRestricted.Raw
open TriangleFree BitSAT

theorem finish_correct : Finishes finish := by
  intro n m G 𝒞 cs b M D rep hs hb hm pr
  obtain ⟨keep,⟨N,hf,ha⟩,forced⟩ := pr
  have valid : Valid (initial (trial G cs b M D)) (List.ofFn N) :=
    valid_iff.mpr (fun i j => (inspect_iff rep).mpr
      (local_of_factor keep (forced N hf ha) hf i j))
  have sol := BitSAT.solve_spec (n := m) ⟨List.ofFn N,valid,List.length_ofFn⟩
  obtain ⟨X,out⟩ := exists_word sol.2
  have check := sol.1
  rw [out,valid_iff] at check
  have pairwise := fun i j => (inspect_iff rep).mp (check i j)
  exact ⟨X, by rw [finish,edgeList_length,out], factor_of_local hs hb hm
    ⟨keep,⟨N,hf,ha⟩,forced⟩ pairwise⟩

end FourRestricted.Raw
