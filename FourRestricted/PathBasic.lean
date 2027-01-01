-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.PathEdges

@[expose] public section

namespace FourRestricted.Path
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M O : Word m} {𝒞 : Cycles m} {b : Fin n → ℕ}
    {u v w a : Fin n} {e f g i j : Fin m}


theorem distinct (h : Joins G e u v) : u ≠ v := by
  have ne := (G.ordered e).ne
  rcases h with h | h <;> simpa [h, ne_comm] using ne

theorem ends (h : Joins G e u v) (k : Joins G e a w) :
    (u = a ∧ v = w) ∨ (u = w ∧ v = a) := by
  rcases h with h | h <;> rcases k with k | k <;> rw [h] at k <;>
    simp only [Prod.mk.injEq] at k <;> grind

theorem target (h : Joins G e u v) (k : Joins G e u w) : v = w := by
  rcases ends h k with x | x
  · exact x.2
  · exact ((distinct k) x.1).elim

theorem eq_edge (h : Joins G e u v) (k : Joins G f u v) : e = f := by
  apply G.simple
  have he := G.ordered e
  have hf := G.ordered f
  rcases h with h | h <;> rcases k with k | k <;>
    rw [h, k] <;> rw [h] at he <;> rw [k] at hf <;>
      dsimp only at he hf <;> omega

theorem incident (h : Joins G e u v) : (G.edge e).1 = u ∨ (G.edge e).2 = u := by
  rcases h with h | h <;> simp [h]

theorem star (h : Joins G e u v) (hm : M e = true) : e ∈ selectedStar G M u :=
  mem_selectedStar.mpr ⟨hm, incident h⟩

theorem from_star (h : e ∈ selectedStar G M u) : M e = true ∧ ∃ v, Joins G e u v := by
  obtain ⟨hM, he⟩ := mem_selectedStar.mp h
  refine ⟨hM, ?_⟩
  rcases he with rfl | rfl
  · exact ⟨_, .inl rfl⟩
  · exact ⟨_, .inr rfl⟩

theorem pair_star (he : e ∈ selectedStar G M u) (hf : f ∈ selectedStar G M u)
    (ne : e ≠ f) (small : degree G M u ≤ 2) :
    selectedStar G M u = {e, f} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset he (singleton_subset_iff.mpr hf))
  rw [card_selectedStar]
  simpa [ne] using small

theorem other_eq (he : e ∈ selectedStar G M u) (hf : f ∈ selectedStar G M u)
    (hg : g ∈ selectedStar G M u) (ef : e ≠ f) (eg : e ≠ g)
    (small : degree G M u ≤ 2) : f = g := by
  rw [pair_star he hf ef small, mem_insert, mem_singleton] at hg
  exact (hg.resolve_left eg.symm).symm

theorem find_edge (h : degree G M u < degree G O u) :
    ∃ (e : Fin m) (v : Fin n), Joins G e u v ∧ M e = false ∧ O e = true := by
  rw [← card_selectedStar, ← card_selectedStar] at h
  obtain ⟨e, he, miss⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨sel, v, joins⟩ := from_star he
  exact ⟨e, v, joins, Bool.eq_false_of_not_eq_true (fun hin => miss (star joins hin)), sel⟩

/-- At the other endpoint of a proposed insertion we can pay for an edge
of O by deleting an edge outside O whenever the current degree is at
least the target degree. -/
theorem find_drop (he : Joins G e u v) (absent : M e = false) (sel : O e = true)
    (full : degree G O v ≤ degree G M v) :
    ∃ (g : Fin m) (w : Fin n), Joins G g w v ∧ M g = true ∧ O g = false := by
  have ns : ¬ selectedStar G M v ⊆ selectedStar G O v := by
    intro sub
    rw [← card_selectedStar, ← card_selectedStar] at full
    have mem := star he.symm sel
    rw [← eq_of_subset_of_card_le sub full] at mem
    exact Bool.false_ne_true (absent.symm.trans (from_star mem).1)
  obtain ⟨g, hg, out⟩ := not_subset.mp ns
  obtain ⟨hin, w, join⟩ := from_star hg
  exact ⟨g, w, join.symm, hin, Bool.eq_false_of_not_eq_true (fun h => out (star join h))⟩

def add (M : Word m) (e : Fin m) : Word m := Function.update M e true
def cut (M : Word m) (e : Fin m) : Word m := Function.update M e false
def swap (M : Word m) (e g : Fin m) : Word m := cut (add M e) g

@[simp] theorem add_self (M : Word m) (e : Fin m) : add M e e = true := by simp [add]
@[simp] theorem add_of_ne (h : f ≠ e) : add M e f = M f := by simp [add, h]
@[simp] theorem cut_self (M : Word m) (e : Fin m) : cut M e e = false := by simp [cut]
@[simp] theorem cut_of_ne (h : f ≠ e) : cut M e f = M f := by simp [cut, h]
@[simp] theorem swap_self (h : e ≠ g) : swap M e g e = true := by simp [swap, h]
@[simp] theorem swap_drop (M : Word m) (e g : Fin m) : swap M e g g = false := by simp [swap]
@[simp] theorem swap_of_ne (h : f ≠ e) (h' : f ≠ g) : swap M e g f = M f := by
  simp [swap, h, h']

theorem add_size (h : M e = false) : size (add M e) = size M + 1 := by
  have eq (f : Fin m) : (if add M e f then 1 else 0 : ℕ) =
      (if M f then 1 else 0) + (if f = e then 1 else 0) := by
    by_cases ne : f = e
    · subst f
      simp [h]
    · simp [ne]
  simp [size, eq, sum_add_distrib]

theorem add_degree (h : M e = false) (hj : Joins G e u v) (x : Fin n) :
    degree G (add M e) x = degree G M x +
      (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  let val (f : Fin m) : ℕ :=
    (if (G.edge f).1 = x then 1 else 0) + (if (G.edge f).2 = x then 1 else 0)
  have eq (f : Fin m) : (if add M e f then val f else 0) =
      (if M f then val f else 0) + (if f = e then val e else 0) := by
    by_cases ne : f = e
    · subst f
      simp [h]
    · simp [ne]
  change (∑ f, if add M e f then val f else 0) = (∑ f, if M f then val f else 0) + _ + _
  simp only [eq, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  have at_e : val e = (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
    rcases hj with hj | hj <;> simp [val, hj, eq_comm, Nat.add_comm]
  rw [at_e, Nat.add_assoc]

theorem cut_add (h : M e = true) : add (cut M e) e = M := by
  funext f
  by_cases ne : f = e
  · subst f
    simp [h]
  · simp [ne]

theorem different (h : M e = false) (k : M g = true) : e ≠ g :=
  fun eq => Bool.false_ne_true (h.symm.trans (eq.symm ▸ k))

theorem swap_size (h : M e = false) (k : M g = true) : size (swap M e g) = size M := by
  have hg : add M e g = true := (add_of_ne (different h k).symm).trans k
  have eq := add_size (cut_self (add M e) g)
  rw [cut_add hg, add_size h] at eq
  exact (Nat.succ.inj eq).symm

theorem swap_degree (h : M e = false) (k : M g = true)
    (hi : Joins G e u v) (hj : Joins G g w v) (x : Fin n) :
    degree G (swap M e g) x + (if x = w then 1 else 0) =
      degree G M x + (if x = u then 1 else 0) := by
  have hg : add M e g = true := (add_of_ne (different h k).symm).trans k
  have eq := add_degree (cut_self (add M e) g) hj x
  rw [cut_add hg, add_degree h hi] at eq
  exact (Nat.add_right_cancel eq).symm

end FourRestricted.Path
