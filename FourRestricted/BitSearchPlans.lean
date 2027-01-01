-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSearchRecord

@[expose] public section

/-! A plan stores the whole old deficit vector and two edge addresses.
The address immediately past the last edge denotes no deletion. -/
namespace FourRestricted.Raw.BitSearch
open TriangleFree Finset

def flag : MoveKind → Bool
  | .neutral => true
  | .final => false

def point (p : Edges × Plan × ℕ) : Bool :=
  touches (p.1,p.2.1.2.1,p.2.2) ||
    (decide (p.2.1.2.2 < p.1.length) && touches (p.1,p.2.1.2.2,p.2.2))

def points (p : Input × Plan) : List Bool :=
  (List.range p.1.2.2.length).map fun i => point (p.1.1,p.2,i)

def valid (p : Input × Plan) : Bool :=
  !(decide (p.2.2.1 = p.2.2.2)) &&
  decide (((List.range p.1.2.2.length).filter fun i => point (p.1.1,p.2,i)).length ≤ 3)

def plans (p : Input × Bool) : List Plan :=
  ((vectors 2 p.1.2.2.length).flatMap fun z =>
    (List.range p.1.1.length).flatMap fun a =>
      (if p.2 then List.range p.1.1.length else [p.1.1.length]).map
        fun d => (z,a,d)).filter fun q => valid (p.1,q)

variable {n m : ℕ} {G : Graph n m} {k : MoveKind} {cs : Family} {b : Fin n → ℕ}

def address (d : Option (Fin m)) : ℕ := d.elim m Fin.val

def plan (p : Proposal G k) : Plan := (List.ofFn p.old, p.add.val, address p.drop)

theorem address_eq (d : Option (Fin m)) (e : Fin m) :
    address d = e.val ↔ d = some e := by
  cases d with
  | none => simp [address, (Nat.ne_of_lt e.isLt).symm]
  | some i => simp [address, Fin.val_inj]

theorem point_iff (z : List ℕ) (a : Fin m) (d : Option (Fin m)) (v : Fin n) :
    point (edges G,(z,a.val,address d),v.val) = true ↔
      v ∈ endpoints G a ∪ d.elim ∅ (endpoints G) := by
  cases d with
  | none =>
    simp only [point, address, Option.elim, length_edges, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, touches_iff]
    simp only [endpoints, mem_union, mem_insert, mem_singleton, Nat.lt_irrefl, false_and,
      or_false, notMem_empty]
    grind
  | some i =>
    simp only [point, address, Option.elim, length_edges, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, touches_iff]
    simp only [endpoints, mem_union, mem_insert, mem_singleton, i.isLt, true_and]
    grind

theorem points_eq (cs : Family) (b : Fin n → ℕ) (p : Proposal G k) :
    points (input G cs b, plan p) = bits p.points := by
  simp only [points, plan, input, List.length_ofFn, map_range]
  apply congrArg List.ofFn
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact point_iff _ _ _ _

theorem valid_iff (z : List ℕ) (a : Fin m) (d : Option (Fin m)) :
    valid (input G cs b,(z,a.val,address d)) = true ↔
    d ≠ some a ∧ (endpoints G a ∪ d.elim ∅ (endpoints G)).card ≤ 3 := by
  simp only [valid, input, List.length_ofFn, Bool.and_eq_true, neg, decide_eq_true_eq,
    count_idx, point_iff, filter_mem_eq_inter, univ_inter]
  rw [eq_comm (a := a.val) (b := address d), address_eq]

private theorem decode_drop {d : ℕ} (a : Fin m)
    (hd : d ∈ (if flag k then List.range m else [m])) :
    ∃ r : Option (Fin m), address r = d ∧
      (r ≠ some a → match k with
        | .neutral => ∃ e, r = some e ∧ e ≠ a
        | .final => r = none) := by
  cases k with
  | neutral =>
    have lt : d < m := List.mem_range.mp hd
    exact ⟨some ⟨d,lt⟩, rfl, fun h => ⟨_, rfl, fun e => h (congrArg some e)⟩⟩
  | final =>
    have eq : d = m := List.mem_singleton.mp hd
    exact ⟨none, eq.symm, fun _ => rfl⟩

theorem plans_sound {q : Plan} (h : q ∈ plans (input G cs b,flag k)) :
    ∃ p : Proposal G k, plan p = q := by
  obtain ⟨h,hv⟩ := List.mem_filter.mp h
  simp only [input, length_edges, List.length_ofFn] at h
  obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
  obtain ⟨x,_,rfl⟩ := (vectors_spec _ _ _).mp hz
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  let e : Fin m := ⟨a,List.mem_range.mp ha⟩
  obtain ⟨r,rfl,hr⟩ := decode_drop e hd
  obtain ⟨hne,hs⟩ := (valid_iff (G := G) (cs := cs) (b := b) _ e r).mp hv
  exact ⟨⟨x,e,r,by cases k <;> exact hr hne,hs⟩, rfl⟩

theorem plans_complete (cs : Family) (b : Fin n → ℕ) (p : Proposal G k)
    (h : (∑ i, p.old i) = 2) : plan p ∈ plans (input G cs b, flag k) := by
  have hd : address p.drop ∈ (if flag k then List.range m else [m]) ∧ p.drop ≠ some p.add := by
    cases k with
    | neutral =>
      obtain ⟨e,he,hn⟩ := p.kind
      simp [he, address, flag, hn]
    | final =>
      have he : p.drop = none := p.kind
      simp [he, address, flag]
  refine List.mem_filter.mpr ⟨?_, (valid_iff _ _ _).mpr ⟨hd.2,p.small⟩⟩
  simp only [input, length_edges, List.length_ofFn]
  exact List.mem_flatMap.mpr ⟨_, (vectors_spec _ _ _).mpr ⟨_, Search.mem_vectors.mpr h.le, rfl⟩,
    List.mem_flatMap.mpr ⟨_, List.mem_range.mpr p.add.isLt,
      List.mem_map.mpr ⟨_,hd.1,rfl⟩⟩⟩

end FourRestricted.Raw.BitSearch
