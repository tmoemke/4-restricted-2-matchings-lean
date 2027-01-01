-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Jump
public import TriangleFree.DualRows

@[expose] public section

/-! Lifting simultaneous unit exchanges to paired flips of slots. Groups
may be empty. Padding positions outside all groups must remain zero. -/
namespace FourRestricted
open TriangleFree Finset

structure Layout (α : Type) (r : ℕ) where
  group : α → Finset (Fin r)
  unique : ∀ {i a b}, i ∈ group a → i ∈ group b → a = b

namespace Layout
variable {α : Type} {r : ℕ} (L : Layout α r)

def counts (X : Word r) (a : α) : ℕ := ∑ i ∈ L.group a, (X i).toNat

def Active (X : Word r) : Prop := ∀ i, X i = true → ∃ a, i ∈ L.group a

noncomputable def domain (J : (α → ℕ) → Prop) : Finset (Word r) := by
  classical
  exact univ.filter (fun X => L.Active X ∧ J (L.counts X))

variable {L} {i j : Fin r} {a b : α} {X Y : Word r} {J : (α → ℕ) → Prop}

@[simp] theorem mem_domain :
    X ∈ L.domain J ↔ L.Active X ∧ J (L.counts X) := by simp [domain]

private def toggle (X : Word r) (i : Fin r) : Word r :=
  fun k => if k = i then !(X k) else X k

private theorem different (h : X i ≠ Y i) : toggle X i i = Y i := by
  cases ex : X i <;> cases ey : Y i <;> simp_all [toggle]

private theorem pair (X : Word r) (h : j ≠ i) :
    toggle (toggle X i) j = TriangleFree.flip X i j := by
  funext k
  by_cases hk : k = j
  · subst k; simp [toggle, TriangleFree.flip, h]
  · simp [toggle, TriangleFree.flip, hk]

private theorem active_toggle (hx : L.Active X) (hi : i ∈ L.group a) :
    L.Active (toggle X i) := by
  intro k hk
  by_cases e : k = i
  · exact ⟨a, e.symm ▸ hi⟩
  · exact hx k (by simpa [toggle, e] using hk)

private theorem update (hi : i ∈ L.group a) (X : Word r) :
    L.counts (toggle X i) a + (X i).toNat = L.counts X a + (!X i).toNat := by
  unfold counts
  rw [← sum_erase_add _ _ hi, ← sum_erase_add (L.group a) (fun k => (X k).toNat) hi]
  have e : ∑ k ∈ (L.group a).erase i, (toggle X i k).toNat =
      ∑ k ∈ (L.group a).erase i, (X k).toNat :=
    sum_congr rfl fun k hk => by simp [toggle, (mem_erase.mp hk).1]
  rw [e]
  simp [toggle, Nat.add_right_comm]

private theorem unchanged (hi : i ∈ L.group a) (ne : b ≠ a) (X : Word r) :
    L.counts (toggle X i) b = L.counts X b := by
  apply sum_congr rfl
  intro k hk
  have nki : k ≠ i := by rintro rfl; exact ne (L.unique hk hi)
  simp [toggle, nki]

private theorem swap (hi : i ∈ L.group a) (hj : j ∈ L.group a)
    (h : X j ≠ X i) : L.counts (toggle (toggle X i) j) = L.counts X := by
  have nji : j ≠ i := by rintro rfl; exact h rfl
  funext k
  by_cases e : k = a
  · subst k
    have d := update hj (toggle X i)
    have f : toggle X i j = X j := by simp [toggle, nji]
    rw [f] at d
    have u := update hi X
    cases ex : X i <;> cases ey : X j <;> simp [ex, ey] at d u h <;> omega
  · rw [unchanged hj e, unchanged hi e]

private theorem witness (h : L.counts X a < L.counts Y a) :
    ∃ i ∈ L.group a, X i = false ∧ Y i = true := by
  by_contra! no
  apply h.not_ge
  apply sum_le_sum
  intro k hk
  specialize no k hk
  cases e : X k <;> cases f : Y k <;> simp_all

private theorem orient (hi : i ∈ L.group a) (ex : X i = false) (ey : Y i = true)
    (no : ¬∃ j ∈ L.group a, X j ≠ Y j ∧ X j ≠ X i) :
    L.counts X a < L.counts Y a := by
  apply sum_lt_sum _ ⟨i, hi, by simp [ex, ey]⟩
  intro k hk
  have h : ¬ (X k ≠ Y k ∧ X k ≠ X i) := fun h => no ⟨k, hk, h⟩
  cases e : X k <;> cases f : Y k <;> simp_all

variable [DecidableEq α]

private theorem up (hi : i ∈ L.group a) (ex : X i = false)
    {z : α → ℕ} (h : L.counts X a < z a) :
    L.counts (toggle X i) = advance (L.counts X) z a := by
  funext k
  by_cases e : k = a
  · subst k
    simpa [ex, advance, h] using update hi X
  · simp [unchanged hi e, advance, e]

private theorem down (hi : i ∈ L.group a) (ex : X i = true)
    {z : α → ℕ} (h : z a < L.counts X a) :
    L.counts (toggle X i) = advance (L.counts X) z a := by
  funext k
  by_cases e : k = a
  · subst k
    have u := update hi X
    simp [ex] at u
    simp [advance, h.not_gt]
    omega
  · simp [unchanged hi e, advance, e]

private theorem first (hi : i ∈ L.group a) (d : X i ≠ Y i)
    (no : ¬∃ j ∈ L.group a, X j ≠ Y j ∧ X j ≠ X i) :
    L.counts (toggle X i) = advance (L.counts X) (L.counts Y) a ∧
    L.counts (toggle Y i) = advance (L.counts Y) (L.counts X) a ∧
    L.counts X a ≠ L.counts Y a := by
  cases ex : X i
  · have ey : Y i = true := by cases ey : Y i <;> simp_all
    have e := orient hi ex ey no
    exact ⟨up hi ex e, down hi ey e, e.ne⟩
  · have ey : Y i = false := by cases ey : Y i <;> simp_all
    have e := orient hi ey ex (by
      rintro ⟨k, hk, dk, ek⟩
      apply no
      exact ⟨k, hk, dk.symm, by cases exk : X k <;> cases eyk : Y k <;> simp_all⟩)
    exact ⟨down hi ex e, up hi ey e, e.ne'⟩

private theorem second (d : X i ≠ Y i) (hi : i ∈ L.group a)
    (ne : L.counts (toggle X i) b ≠ L.counts Y b) :
    ∃ j ∈ L.group b, j ≠ i ∧ X j ≠ Y j ∧
      L.counts (toggle (toggle X i) j) = advance (L.counts (toggle X i)) (L.counts Y) b ∧
      L.counts (toggle (toggle Y i) j) = advance (L.counts (toggle Y i)) (L.counts X) b := by
  have bal : L.counts (toggle X i) b + L.counts (toggle Y i) b =
      L.counts X b + L.counts Y b := by
    by_cases h : b = a
    · subst b
      have u := update hi X
      have v := update hi Y
      cases ex : X i <;> cases ey : Y i <;> simp [ex, ey] at d u v <;> omega
    · rw [unchanged hi h, unchanged hi h]
  rcases ne.lt_or_gt with lt|lt
  · obtain ⟨j, hj, ex, ey⟩ := witness lt
    have nji : j ≠ i := by rintro rfl; rw [different d, ey] at ex; contradiction
    have xj : X j = false := by simpa [toggle, nji] using ex
    have yj : toggle Y i j = true := by simp [toggle, nji, ey]
    exact ⟨j, hj, nji, by simp [xj, ey], up hj ex lt, down hj yj (by omega)⟩
  · obtain ⟨j, hj, ey, ex⟩ := witness lt
    have nji : j ≠ i := by rintro rfl; rw [different d, ey] at ex; contradiction
    have xj : X j = true := by simpa [toggle, nji] using ex
    have yj : toggle Y i j = false := by simp [toggle, nji, ey]
    exact ⟨j, hj, nji, by simp [xj, ey], down hj ex lt, up hj yj (by omega)⟩

theorem lift (hj : JumpExchange J) {F : Word r → ℚ}
    (add : ∀ X Y : Word r, ∀ i j, X i ≠ Y i → X j ≠ Y j →
      F X + F Y = F (TriangleFree.flip X i j) + F (TriangleFree.flip Y i j)) :
    TriangleFree.Exchange (L.domain J) F := by
  intro X hx Y hy i d
  obtain ⟨ax, cx⟩ := mem_domain.mp hx
  obtain ⟨ay, cy⟩ := mem_domain.mp hy
  obtain ⟨a, hi⟩ : ∃ a, i ∈ L.group a := by
    cases ex : X i
    · apply ay; cases ey : Y i <;> simp_all
    · exact ax _ ex
  have finish (b) (j) (hj : j ∈ L.group b) (nji : j ≠ i) (dj : X j ≠ Y j)
      (ux : J (L.counts (toggle (toggle X i) j)))
      (uy : J (L.counts (toggle (toggle Y i) j))) :
      ExchangeAt (L.domain J) F X Y i := by
    refine ⟨j, nji, dj, ?_, ?_, (add _ _ _ _ d dj).le⟩
    · rw [← pair X nji]
      exact mem_domain.mpr ⟨active_toggle (active_toggle ax hi) hj, ux⟩
    · rw [← pair Y nji]
      exact mem_domain.mpr ⟨active_toggle (active_toggle ay hi) hj, uy⟩
  by_cases some : ∃ j ∈ L.group a, X j ≠ Y j ∧ X j ≠ X i
  · obtain ⟨j, h, dj, e⟩ := some
    have ne : j ≠ i := by rintro rfl; exact e rfl
    have f : Y j ≠ Y i := by
      intro bad
      rw [bad] at dj
      cases ei : X i <;> cases ej : X j <;> cases yi : Y i <;> simp_all
    exact finish a j h ne dj (by rwa [swap hi h e]) (by rwa [swap hi h f])
  obtain ⟨fx, fy, diff⟩ := first hi d some
  obtain ⟨b, ne, ux, uy⟩ := hj cx cy a diff
  rw [← fx] at ne ux
  rw [← fy] at uy
  obtain ⟨j, h, nji, dj, sx, sy⟩ := second d hi ne
  exact finish b j h nji dj (by rwa [sx]) (by rwa [sy])

omit [DecidableEq α] in
theorem total_add (L : Layout α r) (a : α) (X Y : Word r) (i j : Fin r)
    (di : X i ≠ Y i) (dj : X j ≠ Y j) :
    L.counts X a + L.counts Y a =
      L.counts (TriangleFree.flip X i j) a + L.counts (TriangleFree.flip Y i j) a := by
  unfold counts
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases e : k = i ∨ k = j
  · have d : X k ≠ Y k := by rcases e with rfl|rfl <;> assumption
    simp only [TriangleFree.flip, e, ↓reduceIte]
    cases ex : X k <;> cases ey : Y k <;> simp_all
  · simp [TriangleFree.flip, e]

end Layout
end FourRestricted
