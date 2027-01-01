-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.RawMask

@[expose] public section

/-! Masked trials and recovery in list form. The mask has fixed length
throughout the fold, including on inputs that do not encode graphs. -/
namespace FourRestricted.Raw
open TriangleFree

variable {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {cs : Family}
    {M : Word m} {b : Fin n → ℕ} {test : Near → Bool} {last : Trial → List Bool}

def query (test : Near → Bool) (x : Near) (D : Finset (Fin m)) : Bool :=
  test (trim (x, bits D))

theorem query_correct (ht : Decides test) (hr : Represents 𝒞 cs) (hs : Short G 𝒞)
    (hb : ∀ i, b i ≤ 2) (hm : Matching G 𝒞 b M) (gap : (∑ i, b i) = 2 * size M + 2) :
    Deletion.Correct G 𝒞 b M (query test (near G cs b M)) := by
  intro D hd
  obtain ⟨ys,hy,eq⟩ := trim_spec hr G b M D
  change test (trim (trial G cs b M D)) = true ↔ _
  rw [eq]
  rw [← Mask.size_eq D hd G] at gap
  exact (ht hy (Mask.short D hs) hb ((Mask.matching D hd).mpr hm) gap).trans (Mask.hasFactor D)

def eraseBit (p : List Bool × ℕ) : List Bool :=
  (List.range p.1.length).map fun i => !(decide (i = p.2)) && p.1.getD i false

theorem eraseBit_bits (D : Finset (Fin m)) (e : Fin m) :
    eraseBit (bits D, e.val) = bits (D.erase e) := by
  simp only [eraseBit, bits, List.length_ofFn, range_fin m, List.map_map,
    Function.comp_def, at_ofFn]
  rw [List.ofFn_eq_map]
  apply List.map_congr_left
  intro f _
  apply Bool.eq_iff_iff.mpr
  simp [Fin.val_inj]

def pruneStep (test : Near → Bool) (x : Near) (d : List Bool) (i : ℕ) : List Bool :=
  if x.2.getD i false then d
  else if test (trim (x, eraseBit (d,i))) then eraseBit (d,i) else d

def prune (test : Near → Bool) (x : Near) : List Bool :=
  (List.range x.2.length).foldl (pruneStep test x) ((List.range x.2.length).map fun _ => true)

theorem pruneStep_length (test : Near → Bool) (x : Near) (d : List Bool) (i : ℕ) :
    (pruneStep test x d i).length = d.length := by
  unfold pruneStep
  split
  · rfl
  · split <;> simp [eraseBit]

theorem prune_eq (test : Near → Bool) (G : Graph n m) (cs : Family) (b : Fin n → ℕ)
    (M : Word m) :
    prune test (near G cs b M) = bits (Deletion.run M (query test (near G cs b M))).1 := by
  let x := near G cs b M
  have step (D : Finset (Fin m)) (i : Fin m) :
      pruneStep test x (bits D) i.val = bits (Deletion.step M (query test x) D i).1 := by
    have e : x.2.getD i.val false = M i := at_ofFn _ _ _
    simp only [pruneStep, e, eraseBit_bits, Deletion.step]
    split
    · rfl
    · dsimp only; rw [apply_ite bits]; rfl
  have fold (l : List (Fin m)) (D : Finset (Fin m)) :
      (l.map Fin.val).foldl (pruneStep test x) (bits D) =
        bits (Deletion.prune M (query test x) D l).1 := by
    induction l generalizing D with
    | nil => rfl
    | cons i l ih => rw [List.map_cons, List.foldl_cons, step, ih, Deletion.prune]
  have init : ((List.range m).map fun _ => true) = bits (Finset.univ : Finset (Fin m)) := by
    rw [bits, List.ofFn_eq_map, range_fin m, List.map_map]
    apply List.map_congr_left; intro i _; simp
  have len : x.2.length = m := List.length_ofFn
  change prune test x = _
  rw [prune, len, init, range_fin, fold]
  rfl

def recover (test : Near → Bool) (last : Trial → List Bool) (x : Near) :=
  last (x, prune test x)

theorem recover_correct (ht : Decides test) (hl : Finishes last) (hr : Represents 𝒞 cs)
    (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2) (hm : Matching G 𝒞 b M)
    (gap : (∑ i, b i) = 2 * size M + 2) (yes : test (near G cs b M) = true) :
    ∃ U, recover test last (near G cs b M) = List.ofFn U ∧ Factor G 𝒞 b U := by
  have hd := Deletion.run_spec (query_correct ht hr hs hb hm gap) ((ht hr hs hb hm gap).mp yes)
  obtain ⟨U, eq, ok, _⟩ := hl hr hs hb hm hd
  rw [recover, prune_eq]
  exact ⟨U, eq, ok⟩

end FourRestricted.Raw
