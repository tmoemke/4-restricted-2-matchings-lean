-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.CompletionWitness

@[expose] public section

/-! Mask the edges internal to the union of the two cycles. Deleting a
vertex is implemented by prescribing degree zero there. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset

variable {n m k : ℕ} {G : Graph n m} {M : Word m} {u v w x : Fin n}
    {F : Cycles m} {r : Fin n → ℕ} {S T : Finset (Fin n)}

def Possible (G : Graph n m) (F : Cycles m) (r : Fin n → ℕ) (T : Finset (Fin n))
    (d : Fin n → ℕ) : Prop :=
  ∃ M, Matching G F r M ∧ Clean G M T ∧ degree G M = d

theorem Residue.possible (h : Residue G F r S M) (hc : Clean G M T) {d : Fin n → ℕ}
    (eq : ∀ w, (if w ∈ S then 0 else r w) = d w) : Possible G F r T d :=
  ⟨M,h.1,hc,funext fun w => (h.2 w).trans (eq w)⟩

theorem possible_exchange (hex : MaskedExchange G F r) (T : Finset (Fin n)) (g : Fin n → ℕ)
    (f : Fin k → Fin n) (write : (Fin k → ℕ) → Fin n → ℕ)
    (on : ∀ x i, write x (f i) = x i)
    (off : ∀ x w, (∀ i, f i ≠ w) → write x w = g w) :
    JumpExchange (fun x => Possible G F r T (write x)) := by
  let D := univ.filter (fun i => (G.edge i).1 ∉ T ∨ (G.edge i).2 ∉ T)
  have allow : ∀ M, Clean G M T ↔ Deletion.Allowed D M := by
    intro M
    constructor
    · intro hc i hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_cases a : (G.edge i).1 ∈ T
      · exact .inr fun b => hc a b ⟨i,.inl rfl,hi⟩
      exact .inl a
    · rintro ok a b ha hb ⟨i,hi,mi⟩
      have out := (mem_filter.mp (ok i mi)).2
      rcases hi with h|h <;> simp [h,ha,hb] at out
  have inj : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    exact (on Fin.val i).symm.trans ((congrArg (write Fin.val) eq).trans (on Fin.val j))
  let J := fun d => ∃ M, Matching G F r M ∧ Deletion.Allowed D M ∧ degree G M = d
  have same : (fun x => Possible G F r T (write x)) = signatures J f g := by
    funext x
    apply propext
    constructor
    · rintro ⟨M,hm,hc,deg⟩
      exact ⟨_,⟨M,hm,(allow M).mp hc,deg⟩,off x,funext (on x)⟩
    · rintro ⟨d,⟨M,hm,ha,deg⟩,outside,inside⟩
      refine ⟨M,hm,(allow M).mpr ha,deg.trans ?_⟩
      funext w
      by_cases hit : ∃ i, f i = w
      · obtain ⟨i,rfl⟩ := hit
        exact (congrFun inside i).trans (on x i).symm
      push Not at hit
      exact (outside w hit).trans (off x w hit).symm
  rw [same]
  exact (hex D).project inj g

def reset (r : Fin n → ℕ) (S : Finset (Fin n)) (w : Fin n) : ℕ :=
  if w ∈ S then 0 else r w

def put2 (u v : Fin n) (g : Fin n → ℕ) (x : Fin 2 → ℕ) (a : Fin n) : ℕ :=
  if u = a then x 0 else if v = a then x 1 else g a

def put3 (u v w : Fin n) (g : Fin n → ℕ) (x : Fin 3 → ℕ) (a : Fin n) : ℕ :=
  if u = a then x 0 else if v = a then x 1 else if w = a then x 2 else g a

def put4 (u v w z : Fin n) (g : Fin n → ℕ) (x : Fin 4 → ℕ) (a : Fin n) : ℕ :=
  if u = a then x 0 else if v = a then x 1 else if w = a then x 2 else
    if z = a then x 3 else g a

theorem exchange2 (hex : MaskedExchange G F r) (T : Finset (Fin n)) (g : Fin n → ℕ)
    (uv : u ≠ v) : JumpExchange (fun x => Possible G F r T (put2 u v g x)) := by
  apply possible_exchange hex T g (fun i => if i = 0 then u else v)
  · intro x i
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl|rfl <;> simp [put2,uv]
  · intro x a h
    exact (ite_eq_right (show u ≠ a from h 0)).trans (ite_eq_right (show v ≠ a from h 1))

theorem exchange3 (hex : MaskedExchange G F r) (T : Finset (Fin n)) (g : Fin n → ℕ)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    JumpExchange (fun x => Possible G F r T (put3 u v w g x)) := by
  apply possible_exchange hex T g (fun i => if i = 0 then u else if i = 1 then v else w)
  · intro x i
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl <;>
      simp [put3,uv,uw,vw]
  · intro x a h
    simp [put3,show u ≠ a from h 0,show v ≠ a from h 1,show w ≠ a from h 2]

theorem exchange4 (hex : MaskedExchange G F r) (T : Finset (Fin n)) (g : Fin n → ℕ)
    (uv : u ≠ v) (uw : u ≠ w) (ux : u ≠ x) (vw : v ≠ w) (vx : v ≠ x) (wx : w ≠ x) :
    JumpExchange (fun y => Possible G F r T (put4 u v w x g y)) := by
  apply possible_exchange hex T g
    (fun i => if i = 0 then u else if i = 1 then v else if i = 2 then w else x)
  · intro y i
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with
      rfl|rfl|rfl|rfl <;> simp [put4,uv,uw,ux,vw,vx,wx]
  · intro y a h
    simp [put4,show u ≠ a from h 0,show v ≠ a from h 1,show w ≠ a from h 2,
      show x ≠ a from h 3]

end FourRestricted.Obstruction
