-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.CompletionCycles

@[expose] public section

/-! Removing a witness cycle leaves an admissible matching. It is
saturated everywhere else and has zero degree on the cycle. -/
namespace FourRestricted.Obstruction
open TriangleFree Finset

variable {n m : ℕ} {G : Graph n m} {M N : Word m} {u v w x y : Fin n}
    {C : Finset (Fin m)} {F : Cycles m} {r : Fin n → ℕ} {S T : Finset (Fin n)}

def Residue (G : Graph n m) (F : Cycles m) (r : Fin n → ℕ)
    (S : Finset (Fin n)) (M : Word m) : Prop :=
  Matching G F r M ∧ (∀ w, degree G M w = if w ∈ S then 0 else r w)

theorem Critical.cycle (h : Critical G F r) (hc : C ∈ F) :
    (∀ w ∈ sites G C, r w = 2) ∧ ∃ M, Residue G F r (sites G C) M := by
  obtain ⟨W,hf,hw⟩ := h.minimal.witness hc
  have sat := fun w (hw' : w ∈ sites G C) =>
    saturated_site hw (h.short C hc) hf.2 h.bound hw'
  let M : Word m := fun e => if e ∈ C then false else W e
  have le : ∀ i, M i = true → W i = true ∧ i ∉ C := by
    intro i hi
    by_cases mem : i ∈ C
    · simp [M,mem] at hi
    · exact ⟨by simpa [M,mem] using hi,mem⟩
  have avoid : Avoids F M := by
    intro A ha sel
    by_cases eq : A = C
    · subst A
      have ne : C.Nonempty := by
        rcases h.short _ hc with ⟨_,_,_,_,rfl⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ <;>
          simp
      obtain ⟨i,hi⟩ := ne
      exact (le i (sel i hi)).2 hi
    exact hf.1 A (mem_erase.mpr ⟨eq,ha⟩) (fun i hi => (le i (sel i hi)).1)
  have deg : ∀ w, degree G M w = if w ∈ sites G C then 0 else r w := by
    intro w
    rw [← card_selectedStar]
    by_cases ins : w ∈ sites G C
    · rw [ite_eq_left ins,card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr fun i hi => by
        obtain ⟨sel,iw⟩ := mem_selectedStar.mp hi
        obtain ⟨wi,ic⟩ := le i sel
        exact ic ((sat w ins).2 (mem_selectedStar.mpr ⟨wi,iw⟩))
    rw [ite_eq_right ins]
    have eq : selectedStar G M w = selectedStar G W w := by
      ext i
      rw [mem_selectedStar,mem_selectedStar]
      exact ⟨fun ⟨s,t⟩ => ⟨(le _ s).1,t⟩,fun ⟨s,t⟩ =>
        ⟨by simpa [M, show i ∉ C from fun z => ins (mem_sites.mpr ⟨i,z,t⟩)] using s,t⟩⟩
    rw [eq,card_selectedStar,hf.2]
  refine ⟨fun w hw' => (sat w hw').1, M, ⟨avoid,?_⟩,deg⟩
  intro w
  rw [deg]
  split <;> simp

theorem Critical.tri (h : Critical G F r) (t : Tri G F u v w) :
    r u = 2 ∧ r v = 2 ∧ r w = 2 ∧ Link G u v ∧ Link G v w ∧ Link G w u ∧
    ∃ M, Residue G F r {u,v,w} M := by
  obtain ⟨i,j,k,a,b,c,hc⟩ := t.edges
  have info := h.cycle hc
  rw [tri_sites a b c] at info
  exact ⟨info.1 _ (by simp), info.1 _ (by simp),info.1 _ (by simp),⟨i,a⟩,⟨j,b⟩,⟨k,c⟩,info.2⟩

theorem Critical.quad (h : Critical G F r) (q : Quad G F u v w x) :
    r u = 2 ∧ r v = 2 ∧ r w = 2 ∧ r x = 2 ∧ Link G u v ∧ Link G v w ∧
    Link G w x ∧ Link G x u ∧ ∃ M, Residue G F r {u,v,w,x} M := by
  obtain ⟨i,j,k,l,a,b,c,d,hc⟩ := q.edges
  have info := h.cycle hc
  rw [quad_sites a b c d] at info
  exact ⟨info.1 _ (by simp),info.1 _ (by simp),info.1 _ (by simp),info.1 _ (by simp),
    ⟨i,a⟩,⟨j,b⟩,⟨k,c⟩,⟨l,d⟩,info.2⟩

theorem Adj.remove (h : Adj G M u v) (hm : Matching G F r M) :
    ∃ N, Matching G F r N ∧ (∀ w, degree G M w = incidence u v w + degree G N w) ∧
      (∀ a b, Adj G N a b → Adj G M a b) ∧ ¬ Adj G N u v := by
  obtain ⟨i,hi,mi⟩ := h
  let N : Word m := fun j => if j = i then false else M j
  have ni : N i = false := ite_eq_left rfl
  have le : ∀ j, N j = true → M j = true := by
    intro j nj
    by_cases eq : j = i
    · exact eq.symm ▸ mi
    · simpa [N,eq] using nj
  have deg := degree_add hi ni mi (fun j ne => (ite_eq_right ne).symm)
  refine ⟨N, ⟨fun c hc sel => hm.1 c hc (fun j hj => le _ (sel j hj)),?_⟩,deg,?_,?_⟩
  · intro w
    have t := hm.2 w
    rw [deg] at t
    exact le_trans (Nat.le_add_left _ _) t
  · rintro a b ⟨j,hj,nj⟩
    exact ⟨j,hj,le j nj⟩
  · rintro ⟨j,hj,nj⟩
    rw [joins_unique hj hi,ni] at nj
    contradiction

def Clean (G : Graph n m) (M : Word m) (T : Finset (Fin n)) : Prop :=
  ∀ ⦃u v⦄, u ∈ T → v ∈ T → ¬ Adj G M u v

theorem Residue.outside (h : Residue G F r S M) (a : Adj G M u v) : u ∉ S := by
  intro hu
  exact Adj.absent (by rw [h.2,ite_eq_left hu]) a

theorem Residue.cleanOne (h : Residue G F r S M) (x : Fin n) (sub : T ⊆ insert x S) :
    Clean G M T := by
  intro u v hu hv a
  have ux := (mem_insert.mp (sub hu)).resolve_right (h.outside a)
  have vx := (mem_insert.mp (sub hv)).resolve_right (h.outside a.symm)
  obtain ⟨_,hi,_⟩ := a
  exact joins_diff hi (ux.trans vx.symm)

theorem Residue.cleanTwo (h : Residue G F r S M) (x y : Fin n) (sub : T ⊆ insert x (insert y S))
    (no : ¬ Adj G M x y) : Clean G M T := by
  intro u v hu hv a
  have p := sub hu
  have q := sub hv
  simp only [mem_insert,h.outside a,h.outside a.symm,or_false] at p q
  have ne : u ≠ v := by
    obtain ⟨_,hi,_⟩ := a
    exact joins_diff hi
  rcases p with rfl|rfl <;> rcases q with eq|eq <;> subst_vars
  · exact ne rfl
  · exact no a
  · exact no a.symm
  · exact ne rfl

end FourRestricted.Obstruction
