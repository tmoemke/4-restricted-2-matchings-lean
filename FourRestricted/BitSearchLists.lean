-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Raw
public import FourRestricted.Search
public import Mathlib.Data.List.Sublists

@[expose] public section

/-!
List representations of the bounded search domains. A support and an
edge set use their characteristic words. The vector enumerator allows a
repeated unit at the same vertex.
-/
namespace FourRestricted.Raw.BitSearch
open TriangleFree Finset

abbrev Obs := List Bool × List ℕ
abbrev Entry := List Bool × Obs
abbrev Table := List Entry
abbrev Plan := List ℕ × ℕ × ℕ

variable {n m k : ℕ} {α β : Type}

def rep (x : Record n m) : Obs := (List.ofFn x.bits, List.ofFn x.missing)

theorem rep_inj : Function.Injective (rep (n := n) (m := m)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨rfl,rfl⟩ := And.intro (List.ofFn_injective (Prod.mk.inj h).1)
    (List.ofFn_injective (Prod.mk.inj h).2)
  rfl

theorem bits_inj : Function.Injective (bits (m := n)) := by
  intro S T h
  have heq := List.ofFn_injective h
  ext i
  have e : decide (i ∈ S) = decide (i ∈ T) := congrFun heq i
  exact ⟨fun h => of_decide_eq_true (e ▸ decide_eq_true h),
    fun h => of_decide_eq_true (e.symm ▸ decide_eq_true h)⟩

theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i h g
  simp

theorem map_range (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i.val := by
  rw [range_eq, List.map_map, List.ofFn_eq_map]
  rfl

theorem get_at (f : Fin n → α) (i : Fin n) (d : α) : (List.ofFn f).getD i.val d = f i := by
  simp [List.getD_eq_getElem?_getD]

theorem get_bits (S : Finset (Fin n)) (i : Fin n) :
    (bits S).getD i.val false = decide (i ∈ S) := get_at _ _ _

theorem all_idx (n : ℕ) (f : ℕ → Bool) :
    (List.range n).all f = true ↔ ∀ i : Fin n, f i.val = true := by
  rw [range_eq]
  simp only [List.all_map, List.all_eq_true, List.mem_finRange, true_implies, Function.comp_apply]

theorem count_idx (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = (univ.filter fun i : Fin n => f i.val = true).card := by
  rw [range_eq, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp

def masks (k n : ℕ) : List (List Bool) :=
  ((List.range (k + 1)).flatMap fun r => List.sublistsLen r (List.range n)).map
    fun l => (List.range n).map fun i => decide (i ∈ l)

theorem masks_spec (n k : ℕ) (w : List Bool) :
    w ∈ masks k n ↔ ∃ U : Finset (Fin n), U.card ≤ k ∧ bits U = w := by
  rw [masks, List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp hl
    have le : l.length ≤ k := (List.mem_sublistsLen.mp h).2.trans_le
      (Nat.le_of_lt_succ (List.mem_range.mp hr))
    let S := univ.filter (fun i : Fin n => i.val ∈ l)
    have sub : S.image Fin.val ⊆ l.toFinset := by
      intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact List.mem_toFinset.mpr (mem_filter.mp hv).2
    refine ⟨S, ?_, ?_⟩
    · rw [← card_image_of_injective S Fin.val_injective]
      exact (card_le_card sub).trans ((List.toFinset_card_le _).trans le)
    · rw [map_range]
      simp [bits, S]
  · rintro ⟨U,hu,rfl⟩
    let l := (List.range n).filter fun i => (bits U).getD i false
    have hlen : l.length = U.card := by
      rw [show l = _ from rfl, count_idx]
      simp only [get_bits, decide_eq_true_eq]
      simp
    refine ⟨l, List.mem_flatMap.mpr ⟨U.card, List.mem_range.mpr (Nat.lt_succ_of_le hu),
      List.mem_sublistsLen.mpr ⟨List.filter_sublist, hlen⟩⟩, ?_⟩
    rw [map_range]
    apply congrArg List.ofFn
    funext i
    simp only [l, List.mem_filter, List.mem_range, i.isLt, true_and, get_bits, decide_eq_true_eq]

def raiseVec (p : ℕ × List ℕ × ℕ) : List ℕ :=
  (List.range p.1).map fun i => p.2.1.getD i 0 + (if decide (i = p.2.2) then 1 else 0)

def vectors : ℕ → ℕ → List (List ℕ)
  | 0, n => [(List.range n).map fun _ => 0]
  | k+1, n => (vectors k n).flatMap fun x => x :: (List.range n).map fun u => raiseVec (n,x,u)

theorem raiseVec_eq (x : Fin n → ℕ) (u : Fin n) :
    raiseVec (n,List.ofFn x,u.val) = List.ofFn (Search.inc x u) := by
  unfold raiseVec
  simp only [map_range]
  apply congrArg List.ofFn
  funext i
  simp only [get_at, Search.inc, decide_eq_true_eq, Fin.val_inj]

theorem vectors_spec (n k : ℕ) (w : List ℕ) :
    w ∈ vectors k n ↔ ∃ x ∈ Search.vectors n k, List.ofFn x = w := by
  induction k generalizing w with
  | zero => simp [vectors, Search.vectors, eq_comm]
  | succ k ih =>
    rw [vectors, List.mem_flatMap, Search.vectors]
    constructor
    · rintro ⟨l, hl, hw⟩
      obtain ⟨x, hx, rfl⟩ := (ih l).mp hl
      rcases List.mem_cons.mp hw with rfl | m
      · exact ⟨x, mem_biUnion.mpr ⟨x, hx, mem_insert_self _ _⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp m
      let i : Fin n := ⟨u, List.mem_range.mp hu⟩
      exact ⟨_, mem_biUnion.mpr ⟨x, hx,
        mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩, (raiseVec_eq x i).symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, he⟩ := mem_biUnion.mp hz
      refine ⟨List.ofFn x, (ih _).mpr ⟨x,hx,rfl⟩, List.mem_cons.mpr ?_⟩
      rcases mem_insert.mp he with rfl | h
      · exact .inl rfl
      obtain ⟨u, _, rfl⟩ := mem_image.mp h
      exact .inr (List.mem_map.mpr ⟨u.val, List.mem_range.mpr u.isLt, raiseVec_eq x u⟩)

def observations (k : ℕ) (d : Input) : List Obs :=
  (masks k d.1.length).flatMap fun w => (vectors 2 d.2.2.length).map fun z => (w,z)

variable {G : Graph n m} {cs : Family} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {U : Finset (Fin n)} {x : Record n m}

theorem observations_sound {r : Obs} (hr : r ∈ observations k (input G cs b)) :
    ∃ x : Record n m, rep x = r := by
  simp only [observations, input, edges, List.length_ofFn] at hr
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp hr
  obtain ⟨E, _, rfl⟩ := (masks_spec _ _ _).mp hw
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
  obtain ⟨f, _, rfl⟩ := (vectors_spec _ _ _).mp hz
  exact ⟨⟨fun e => decide (e ∈ E), f⟩, rfl⟩

theorem observations_complete (cs : Family) (hb : ∀ i, b i ≤ 2)
    (hu : 2 * U.card ≤ k) (h : x.Legal G 𝒞 b U) :
    rep x ∈ observations k (input G cs b) := by
  obtain ⟨⟨E,z⟩, hp, rfl⟩ := mem_image.mp (Search.mem_records hb h)
  obtain ⟨he,hz⟩ := mem_product.mp hp
  simp only [observations, input, edges, List.length_ofFn]
  refine List.mem_flatMap.mpr ⟨bits E, (masks_spec _ _ _).mpr
    ⟨E, (Search.mem_small.mp he).2.trans hu, rfl⟩, ?_⟩
  exact List.mem_map.mpr ⟨_, (vectors_spec _ _ _).mpr ⟨z,hz,rfl⟩, rfl⟩

end FourRestricted.Raw.BitSearch
