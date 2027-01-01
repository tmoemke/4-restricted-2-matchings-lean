-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.LPMarginals

@[expose] public section

namespace FourRestricted.LP
open TriangleFree Finset

variable {n m ℓ t : ℕ} {G : Graph n m} {b : Fin n → ℕ} {𝒞 : Cycles m} {M : Word m}
    {U T : Finset (Fin n)}

variable {K : Type} [Field K] [LinearOrder K]
variable {μ : Mass G b ℓ K} {x y : Record n m}

/-- A record in the support of the marginal on the deficit name and
at most six simultaneous star names. -/
def Supported (μ : Mass G b ℓ K) (𝒞 : Cycles m) (t : ℕ) (T : Finset (Fin n))
    (ht : t ≤ ℓ + 1) (hT : T.card ≤ 6) (x : Record n m) : Prop :=
  ∃ a : Joint G b ℓ (frame t T), 0 < μ (frameRow ℓ t T ht hT) a ∧
    Reports a t T x ∧ Record.Legal G 𝒞 b T x

def InTable (μ : Mass G b ℓ K) (𝒞 : Cycles m) (M : Word m) (t : ℕ) (ht : t ≤ ℓ + 1) : Prop :=
  ∀ T (hT : T.card ≤ 6) (x : Record n m), Supported μ 𝒞 t T ht hT x →
    (graphTables G 𝒞 b).level (Record.start b G M) t T x

namespace Law

theorem initial (law : Law G 𝒞 b M ℓ μ) (hm : Matching G 𝒞 b M)
    (gap : (∑ i, b i) = 2 * size M + 2) : InTable μ 𝒞 M 0 (Nat.zero_le _) := by
  intro T hT x h
  obtain ⟨a, ha, rx, lx⟩ := h
  have valid := law.valid ha
  have ry : Reports a 0 T (Record.restrict G T (Record.start b G M)) := by
    refine ⟨valid.initialDeficit (mem_insert_self _ _), fun v hv => ?_⟩
    rw [Record.restrict_star _ _ hv]
    exact valid.initialStar v (mem_insert_of_mem (mem_image_of_mem _ hv))
  exact ⟨hT, rx.unique ry lx ((Record.legal_start hm gap).restrict_to (subset_univ T))⟩

variable [IsStrictOrderedRing K]

/-- First extend by the move and old deficit only. Then, for each
requested U, extend this same positive entry to the two copies of U.
The latter marginal needs at most 2 · 15 + 3 names. -/
theorem pass (law : Law G 𝒞 b M ℓ μ) (ht : t ≤ ℓ) (hT : T.card ≤ 6)
    (old : InTable μ 𝒞 M t (by omega)) (new : Supported μ 𝒞 (t + 1) T (by omega) hT y) :
    (graphTables G 𝒞 b).Pass ((graphTables G 𝒞 b).level (Record.start b G M) t)
      (phase ℓ t) (T := T) y := by
  obtain ⟨a, ha, ry, ly⟩ := new
  obtain ⟨d, hd, deq⟩ := law.extend (I := bridgeRow ℓ t T ht hT) ha (frame_sub_bridge t T)
  obtain ⟨p, spec⟩ := exists_proposal (t := t) (U := T) d
  have rd := ry.extend (frame_sub_bridge t T) deq
  refine ⟨p, ?_⟩
  intro U sub inc hU
  obtain ⟨z, hz, zeq⟩ := law.extend (I := pairRow ℓ t U ht hU) hd (bridge_sub_pair t sub)
  have rz := rd.extend (bridge_sub_pair t sub) zeq
  obtain ⟨x', y', rx', ry', step⟩ :=
    (law.valid hz).step t U Subset.rfl p (spec.extend _ zeq) inc
  refine ⟨x', y', ?_, step, ?_⟩
  · intro S hs hS
    apply old S hS
    have pos := law.restrict (J := frameRow ℓ t S (by omega) hS) hz (frame_sub_pair t hs)
    exact ⟨_, pos, (rx'.smaller hs).restrict (frame_sub_pair t hs), step.before.restrict_to hs⟩
  · exact (ry'.smaller sub).unique rz (step.after.restrict_to sub) ly

theorem in_table (law : Law G 𝒞 b M ℓ μ) (hm : Matching G 𝒞 b M)
    (gap : (∑ i, b i) = 2 * size M + 2) (t : ℕ) (ht : t ≤ ℓ) :
    InTable μ 𝒞 M t (by omega) := by
  induction t with
  | zero => exact law.initial hm gap
  | succ t ih =>
    intro T hT x hx
    have h := law.pass (Nat.le_of_succ_le ht) hT (ih (Nat.le_of_succ_le ht)) hx
    rw [phase, ite_eq_left (show t < ℓ from ht)] at h
    exact ⟨hT, h⟩

theorem accepts (law : Law G 𝒞 b M ℓ μ) (hw : 0 < weight μ)
    (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2)
    (len : ℓ ≤ 2 * n) : (graphTables G 𝒞 b).Accepts (Record.start b G M) (2 * n) := by
  have small : (∅ : Finset (Fin n)).card ≤ 6 := by simp
  obtain ⟨a, ha, _⟩ := law.extend (J := emptyRow n ℓ)
    (I := frameRow ℓ (ℓ + 1) ∅ le_rfl small) (c := empty G b ℓ) hw (empty_subset _)
  obtain ⟨y, ry, ly⟩ := (law.valid ha).legal (ℓ + 1) ∅ Subset.rfl
  have h := law.pass (y := y) le_rfl small (law.in_table hm gap ℓ le_rfl) ⟨a, ha, ry, ly⟩
  rw [phase, ite_eq_right (lt_irrefl _)] at h
  exact ⟨ℓ, len, y, h⟩

end Law

theorem accepts_of_feasible [IsStrictOrderedRing K] (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2)
    (len : ℓ ≤ 2 * n) (feasible : FeasibleOver K G 𝒞 b M ℓ) :
    (graphTables G 𝒞 b).Accepts (Record.start b G M) (2 * n) := by
  obtain ⟨μ, law, hw⟩ := feasible
  exact law.accepts (by rw [hw]; exact zero_lt_one) hm gap len

end FourRestricted.LP
