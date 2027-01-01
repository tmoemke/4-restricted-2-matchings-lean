-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.SearchBounds

@[expose] public section

/-!
For a fixed proposed insertion and optional deletion, the new deficit
vector determines the old one. Conversely the old edge bits and the new
deficits determine the new record on each extension.
-/
namespace FourRestricted.Search
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {k : MoveKind} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {U : Finset (Fin n)} {x y : Record n m} {p : Proposal G k}

def incidence (G : Graph n m) (a : Fin m) (v : Fin n) : ℕ :=
  (if (G.edge a).1 = v then 1 else 0) + (if (G.edge a).2 = v then 1 else 0)

def old (G : Graph n m) (z : Fin n → ℕ) (a : Fin m) (d : Option (Fin m)) : Fin n → ℕ :=
  fun v => z v + incidence G a v - d.elim 0 (fun e => incidence G e v)

private theorem balance (h : Proposal.Step 𝒞 b p U x y) (v : Fin n) :
    degree G x.bits v + incidence G p.add v =
      degree G y.bits v + p.drop.elim 0 (fun e => incidence G e v) := by
  let f (z : Record n m) (e : Fin m) := if z.bits e then incidence G e v else 0
  have he (e : Fin m) :
      f x e + (if e = p.add then incidence G e v else 0) =
      f y e + (if p.drop = some e then incidence G e v else 0) := by
    by_cases ha : e = p.add
    · subst e
      have hd : p.drop ≠ some p.add := fun eq => by
        have con := (h.erase p.add eq).1
        simp [h.insert.1] at con
      simp [f, h.insert, hd]
    by_cases hd : p.drop = some e
    · simp [f, ha, hd, (h.erase e hd).1, (h.erase e hd).2]
    · simp [f, h.unchanged e ha hd, ha, hd]
  have hs := sum_congr (s₁ := univ) rfl (fun e _ => he e)
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)] at hs
  have hdrop : (∑ e, if p.drop = some e then incidence G e v else 0) =
      p.drop.elim 0 (fun e => incidence G e v) := by
    cases p.drop <;> simp
  rw [hdrop] at hs
  exact hs

theorem old_eq (hp : p.points ⊆ U) (h : Proposal.Step 𝒞 b p U x y) :
    p.old = old G y.missing p.add p.drop := by
  funext v
  rw [← h.fixed, old]
  by_cases hv : v ∈ p.points
  · have hb := h.before.observed v (hp hv)
    have ha := h.after.observed v (hp hv)
    have he := balance h v
    omega
  · have ha : v ∉ endpoints G p.add := fun hv' => hv (mem_union_left _ hv')
    have hd : v ∉ p.drop.elim ∅ (endpoints G) := fun hv' => hv (mem_union_right _ hv')
    rw [h.outside v hv]
    simp only [endpoints, mem_insert, mem_singleton, not_or] at ha
    cases hx : p.drop with
    | none => simp [incidence, Ne.symm ha.1, Ne.symm ha.2]
    | some e =>
      simp only [hx, Option.elim, endpoints, mem_insert, mem_singleton, not_or] at hd
      simp [incidence, Ne.symm ha.1, Ne.symm ha.2, Ne.symm hd.1, Ne.symm hd.2]

def applyMove (p : Proposal G k) (x : Record n m) (z : Fin n → ℕ) : Record n m :=
  ⟨fun e => if e = p.add then true else if p.drop = some e then false else x.bits e, z⟩

theorem applyMove_eq (h : Proposal.Step 𝒞 b p U x y) : applyMove p x y.missing = y := by
  have he : (applyMove p x y.missing).bits = y.bits := by
    funext e
    by_cases ha : e = p.add
    · subst e
      simp [applyMove, h.insert.2]
    by_cases hd : p.drop = some e
    · simp [applyMove, ha, hd, (h.erase e hd).2]
    · simp [applyMove, ha, hd, h.unchanged e ha hd]
  exact congrArg (fun w => Record.mk w y.missing) he

deriving instance DecidableEq for Proposal

def Kind (k : MoveKind) (a : Fin m) (d : Option (Fin m)) : Prop :=
  match k with
  | .neutral => ∃ e, d = some e ∧ e ≠ a
  | .final => d = none

instance (k : MoveKind) (a : Fin m) (d : Option (Fin m)) : Decidable (Kind k a d) := by
  cases k <;> unfold Kind <;> infer_instance

def valid (G : Graph n m) (k : MoveKind) : Finset (Fin m × Option (Fin m)) :=
  univ.filter fun q => Kind k q.1 q.2 ∧
    (endpoints G q.1 ∪ q.2.elim ∅ (endpoints G)).card ≤ 3

def propose (G : Graph n m) (k : MoveKind) (z : Fin n → ℕ) (q : ↥(valid G k)) :
    Proposal G k where
  old := old G z q.val.1 q.val.2
  add := q.val.1
  drop := q.val.2
  kind := by
    have hh := (mem_filter.mp q.property).2.1
    cases k <;> exact hh
  small := (mem_filter.mp q.property).2.2

def proposals (G : Graph n m) (k : MoveKind) (z : Fin n → ℕ) : Finset (Proposal G k) :=
  (valid G k).attach.image (propose G k z)

theorem mem_proposals (hp : p.points ⊆ U) (h : Proposal.Step 𝒞 b p U x y) :
    p ∈ proposals G k y.missing := by
  have hk : Kind k p.add p.drop := by
    cases k <;> exact p.kind
  have hq : (p.add, p.drop) ∈ valid G k := mem_filter.mpr ⟨mem_univ _, hk, p.small⟩
  refine mem_image.mpr ⟨⟨_, hq⟩, mem_attach _ _, ?_⟩
  exact congrArg (fun z => Proposal.mk z p.add p.drop p.kind p.small) (old_eq hp h).symm

theorem card_proposals (G : Graph n m) (k : MoveKind) (z : Fin n → ℕ) :
    (proposals G k z).card ≤ m * (m + 1) := by
  refine card_image_le.trans ?_
  rw [card_attach]
  simpa using card_le_univ (valid G k)

end FourRestricted.Search
