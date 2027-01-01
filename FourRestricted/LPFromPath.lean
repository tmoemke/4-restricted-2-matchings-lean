-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.LPTrajectory

@[expose] public section

namespace FourRestricted.LP
open TriangleFree Finset

variable {n m ℓ t : ℕ} {G : Graph n m} {b : Fin n → ℕ} {𝒞 : Cycles m} {M : Word m}
    {U T : Finset (Fin n)}

namespace Trajectory

private theorem fixed_star {k : MoveKind} {p : Proposal G k} {x y : Record n m}
    (h : Proposal.Step 𝒞 b p univ x y) {v : Fin n} (hv : v ∉ p.points) :
    selectedStar G x.bits v = selectedStar G y.bits v := by
  ext e
  rw [mem_selectedStar, mem_selectedStar]
  by_cases inc : (G.edge e).1 = v ∨ (G.edge e).2 = v
  · have mem : v ∈ endpoints G e := by simpa [endpoints, eq_comm] using inc
    have ne : e ≠ p.add := fun eq => hv (mem_union_left _ (eq ▸ mem))
    have no : p.drop ≠ some e := by
      intro hd
      exact hv (mem_union_right _ (by simpa only [hd, Option.elim] using mem))
    rw [h.unchanged e ne no]
  simp [inc]

variable (r : Trajectory G 𝒞 b M ℓ) (hb : ∀ i, b i ≤ 2)

theorem valid (I : Row n ℓ) : Valid G 𝒞 b M ℓ (r.label hb I.val) where
  initialDeficit := by
    intro hi
    have h := r.has hb hi
    simpa only [value, r.initial] using h
  initialStar := by
    intro v hi
    have h := r.has hb hi
    simpa only [value, r.initial, Record.start] using h
  legal := fun t U sub => ⟨_, r.reports hb sub, (r.legal t).restrict_to (subset_univ U)⟩
  step := by
    intro t U sub p spec points
    have ht := move_mem.mp ((Search.mem_small.mp I.property).1 (sub (mem_insert_self _ _)))
    obtain rfl := spec.unique (r.specifies hb sub ht)
    exact ⟨_, _, r.reports hb ((frame_sub_pair _ Subset.rfl).trans sub),
      r.reports hb ((frame_sub_bridge _ _).trans ((bridge_sub_pair _ Subset.rfl).trans sub)),
      (r.step t ht).restrict (subset_univ U) points⟩
  outside := by
    intro t v e d s z hm hs hz hv
    have ht := move_mem.mp ((Search.mem_small.mp I.property).1 hm.choose)
    have eq : ((r.p t).add, (r.p t).drop) = (e, d) := (r.has hb hm.choose).unique hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact (hs.unique (r.has hb hs.choose)).trans
      ((fixed_star (r.step t ht) (v := v) hv).trans ((r.has hb hz.choose).unique hz))

open scoped Classical

/-- The distribution on each set of names is a point mass. -/
noncomputable def dirac (K : Type) [Field K] (r : Trajectory G 𝒞 b M ℓ)
    (hb : ∀ i, b i ≤ 2) : Mass G b ℓ K :=
  fun I a => if a = r.label hb I.val then 1 else 0

theorem law (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Law G 𝒞 b M ℓ (r.dirac K hb) where
  nonneg := by
    intro I a
    unfold dirac
    split <;> simp
  zero := by
    intro I a bad
    unfold dirac
    apply ite_eq_right
    intro eq
    exact bad (eq.symm ▸ r.valid hb I)
  marginal := by
    intro I J sub c
    rw [sum_eq_single (r.label hb I.val)]
    · change (if c = r.label hb J.val then 1 else 0) =
        if r.label hb J.val = c then r.dirac K hb I (r.label hb I.val) else 0
      simp [dirac, eq_comm]
    · intro a _ ne
      simp [dirac, ne]
    · simp

theorem weight_dirac (K : Type) [Field K] : weight (r.dirac K hb) = 1 := by
  have eq : empty G b ℓ = r.label hb (emptyRow n ℓ).val := by
    funext i
    exact (notMem_empty i.val i.property).elim
  simp only [weight, dirac, eq, ↓reduceIte]

end Trajectory

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem feasible_of_run (hb : ∀ i, b i ≤ 2) (run : Path.Run G 𝒞 b M ℓ) :
    FeasibleOver K G 𝒞 b M ℓ := by
  obtain ⟨r⟩ := trajectory_of_run run
  exact ⟨_, r.law hb K, r.weight_dirac hb K⟩

theorem feasible_of_factor {O : Word m} (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2) (hf : Factor G 𝒞 b O) :
    ∃ ℓ ≤ 2 * n, FeasibleOver K G 𝒞 b M ℓ := by
  obtain ⟨ℓ, len, run⟩ := single_edge_path hs hb hm gap hf
  exact ⟨ℓ, len, feasible_of_run hb run⟩

end FourRestricted.LP
