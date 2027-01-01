-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSearchPlans

@[expose] public section

/-! Local verification of one move on an extension support. -/
namespace FourRestricted.Raw.BitSearch
open TriangleFree Finset

def outside (p : Input × Plan × Obs × Obs) : Bool :=
  (List.range p.1.2.2.length).all fun i =>
    point (p.1.1,p.2.1,i) || decide (p.2.2.1.2.getD i 0 = p.2.2.2.2.getD i 0)

def erase (p : Input × Plan × Obs × Obs) : Bool :=
  (List.range p.1.1.length).all fun e => !(decide (p.2.1.2.2 = e)) ||
    (p.2.2.1.1.getD e false && !(p.2.2.2.1.getD e false))

def fixed (p : Input × Plan × Obs × Obs) : Bool :=
  (List.range p.1.1.length).all fun e => decide (e = p.2.1.2.1) ||
    (decide (p.2.1.2.2 = e) || decide (p.2.2.1.1.getD e false = p.2.2.2.1.getD e false))

def step (p : Input × Bool × Plan × List Bool × Obs × Obs) : Bool :=
  let d := p.1
  let q := p.2.2.1
  let U := p.2.2.2.1
  let x := p.2.2.2.2.1
  let y := p.2.2.2.2.2
  decide (x.2 = q.1) && (decide (total x.2 = 2) &&
    (decide (total y.2 = if p.2.1 then 2 else 0) &&
    ((!(x.1.getD q.2.1 false) && y.1.getD q.2.1 false) &&
    (erase (d,q,x,y) && (outside (d,q,x,y) && (fixed (d,q,x,y) &&
    (legal (d,U,x) && legal (d,U,y))))))))

variable {n m : ℕ} {G : Graph n m} {k : MoveKind} (cs : Family) (b : Fin n → ℕ)
    (p : Proposal G k) (U : Finset (Fin n)) (x y : Record n m)

theorem imp_not (a b : Bool) : (a || b) = true ↔ (¬a = true → b = true) := by
  cases a <;> simp

theorem outside_iff :
    outside (input G cs b,plan p,rep x,rep y) = true ↔
      ∀ v ∉ p.points, x.missing v = y.missing v := by
  simp only [outside, input, plan, rep, List.length_ofFn, all_idx, imp_not,
    point_iff, get_at, decide_eq_true_eq, Proposal.points]

theorem erase_iff :
    erase (input G cs b,plan p,rep x,rep y) = true ↔
      ∀ e, p.drop = some e → x.bits e = true ∧ y.bits e = false := by
  simp only [erase, input, plan, rep, length_edges, all_idx, imp, decide_eq_true_eq,
    address_eq, get_at, Bool.and_eq_true, Bool.not_eq_true']

theorem fixed_iff :
    fixed (input G cs b,plan p,rep x,rep y) = true ↔
      ∀ e, e ≠ p.add → p.drop ≠ some e → x.bits e = y.bits e := by
  simp only [fixed, input, plan, rep, length_edges, all_idx, imp_not,
    decide_eq_true_eq, Fin.val_inj, address_eq, get_at, ne_eq]

theorem remaining_eq : (if flag k then (2 : ℤ) else 0) = (k.remaining : ℤ) := by
  cases k <;> rfl

theorem step_iff {𝒞 : Cycles m} (hc : Represents 𝒞 cs) :
    step (input G cs b,flag k,plan p,bits U,rep x,rep y) = true ↔
      Proposal.Step 𝒞 b p U x y := by
  simp only [step, Bool.and_eq_true, decide_eq_true_eq, legal_iff _ _ _ _ hc, outside_iff,
    erase_iff, fixed_iff, remaining_eq]
  simp only [rep, plan, List.ofFn_injective.eq_iff, total_eq, get_at, Bool.not_eq_true']
  constructor
  · rintro ⟨a,c,d,e,f,g,i,j,l⟩
    exact ⟨j,l,a,by omega,by omega,g,e,f,i⟩
  · intro h
    have h₁ := h.two
    have h₂ := h.total
    exact ⟨h.fixed,by omega,by omega,h.insert,h.erase,h.outside,h.unchanged,h.before,h.after⟩

end FourRestricted.Raw.BitSearch
