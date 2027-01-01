-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BlockCoverCycles

@[expose] public section

/-! Adding a specified list of edges to a partial matching. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset

abbrev Patches (n : ℕ) := List (Fin n × Fin n)

variable {n m : ℕ} {G : Graph n m} {M N : Word m} {u v w x y : Fin n} {i j : Fin m}
    {L : Patches n}

def Link (G : Graph n m) (u v : Fin n) : Prop := ∃ i, Joins G i u v

def Adj (G : Graph n m) (M : Word m) (u v : Fin n) : Prop :=
  ∃ i, Joins G i u v ∧ M i = true

theorem Link.symm (h : Link G u v) : Link G v u := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.symm⟩

theorem Adj.symm (h : Adj G M u v) : Adj G M v u := by
  obtain ⟨i,hi,hm⟩ := h
  exact ⟨i,hi.symm,hm⟩

theorem joins_incident (hi : Joins G i u v) : (G.edge i).1 = u ∨ (G.edge i).2 = u := by
  rcases hi with h|h <;> simp [h]

theorem joins_same (hi : Joins G i u v) (hj : Joins G i x y) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rcases hi with h|h <;> rcases hj with g|g <;> rw [h] at g <;>
    simp only [Prod.mk.injEq] at g <;> grind

theorem joins_diff (hi : Joins G i u v) : u ≠ v := by
  have lt := G.ordered i
  rcases hi with h|h <;> rw [h] at lt
  · exact lt.ne
  · exact lt.ne.symm

theorem joins_star (hi : Joins G i u v) (hm : M i = true) : i ∈ selectedStar G M u :=
  mem_selectedStar.mpr ⟨hm,joins_incident hi⟩

theorem Adj.pos (h : Adj G M u v) : 0 < degree G M u := by
  obtain ⟨i,hi,hm⟩ := h
  rw [← card_selectedStar]
  exact card_pos.mpr ⟨i,joins_star hi hm⟩

theorem Adj.of_pos (h : 0 < degree G M u) : ∃ v, Adj G M u v := by
  rw [← card_selectedStar, card_pos] at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨sel,hu|hu⟩ := mem_selectedStar.mp hi
  · subst u
    exact ⟨_,i,.inl rfl,sel⟩
  · subst u
    exact ⟨_,i,.inr rfl,sel⟩

theorem Adj.absent (h : degree G M u = 0) : ¬ Adj G M u v :=
  fun adj => adj.pos.ne' h

def incidence (u v w : Fin n) : ℕ :=
  (if u = w then 1 else 0) + (if v = w then 1 else 0)

def valency : Patches n → Fin n → ℕ
  | [], _ => 0
  | (u,v)::L, w => incidence u v w + valency L w

def Build (G : Graph n m) (M : Word m) : Patches n → Prop
  | [] => True
  | (u,v)::L => Link G u v ∧ ¬ Adj G M u v ∧ (u,v) ∉ L ∧ (v,u) ∉ L ∧ Build G M L

theorem degree_add (hi : Joins G i u v) (h0 : M i = false) (h1 : N i = true)
    (same : ∀ j, j ≠ i → N j = M j) (w : Fin n) :
    degree G N w = incidence u v w + degree G M w := by
  let f (e : Fin m) : ℕ := if e = i then incidence u v w else 0
  have sum : ∑ e, f e = incidence u v w := by simp [f]
  unfold degree
  rw [← sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases eq : e = i
  · subst e
    rcases hi with h|h <;> simp [h0,h1,h,incidence,f,Nat.add_comm]
  simp [same e eq,f,eq]

theorem Build.add (h : Build G M L) :
    ∃ N, (∀ w, degree G N w = valency L w + degree G M w) ∧
      (∀ u v, Adj G N u v ↔ Adj G M u v ∨ (u,v) ∈ L ∨ (v,u) ∈ L) := by
  induction L with
  | nil => exact ⟨M,by simp [valency]⟩
  | cons p L ih =>
    obtain ⟨u,v⟩ := p
    obtain ⟨⟨i,hi⟩,h0,uv,vu,hs⟩ := h
    obtain ⟨N,deg,spec⟩ := ih hs
    have ni : N i = false := Bool.eq_false_iff.mpr fun sel => by
      rcases (spec u v).mp ⟨i,hi,sel⟩ with a|a|a
      · exact h0 a
      · exact uv a
      · exact vu a
    let B : Word m := fun e => if e = i then true else N e
    have bi : B i = true := ite_eq_left rfl
    refine ⟨B,fun w => ?_,fun x y => ?_⟩
    · rw [degree_add hi ni bi (fun j ne => ite_eq_right ne), deg, valency, Nat.add_assoc]
    have eq : Adj G B x y ↔ Adj G N x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
      constructor
      · rintro ⟨j,hj,bj⟩
        by_cases e : j = i
        · subst j
          exact .inr (joins_same hi hj)
        · exact .inl ⟨j,hj,by simpa [B,e] using bj⟩
      rintro (⟨j,hj,nj⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨j,hj,by simp [B,nj]⟩
      · exact ⟨i,hi,bi⟩
      · exact ⟨i,hi.symm,bi⟩
    rw [eq,spec]
    simp only [List.mem_cons, Prod.mk.injEq]
    tauto

end FourRestricted.Obstruction
