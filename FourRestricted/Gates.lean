-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.Cells
public import FourRestricted.Slots
public import FourRestricted.Moves

@[expose] public section

/-! The auxiliary parity instance used to certify a negative answer.
There are two slots between each vertex and each block, and two between
each vertex and the slack gate. Empty cells and absent incidences have
count zero. The choice of a gate numbering is immaterial. -/
noncomputable section
namespace FourRestricted.Gates
open TriangleFree TriangleFree.Dual Finset

abbrev Node (n m : ℕ) := Fin n ⊕ Option (Fin m)
abbrev Slot (n m : ℕ) := Fin n × Option (Fin m) × Fin 2
abbrev gates (n m : ℕ) := Fintype.card (Node n m)
abbrev arity (n m : ℕ) := Fintype.card (Slot n m)

variable {n m : ℕ}

def code : Node n m ≃ Fin (gates n m) := Fintype.equivFin _
def pos : Slot n m ≃ Fin (arity n m) := Fintype.equivFin _

def vertex (v : Fin n) : Layout Unit (arity n m) where
  group _ := univ.image fun t : Option (Fin m) × Fin 2 => pos (v, t)
  unique := fun _ _ => Subsingleton.elim _ _

def block (e : Fin m) : Layout (Fin n) (arity n m) where
  group v := univ.image fun c : Fin 2 => pos (v, some e, c)
  unique := by
    intro i a b x y
    obtain ⟨c, _, rfl⟩ := mem_image.mp x
    obtain ⟨d, _, eq⟩ := mem_image.mp y
    exact (congrArg Prod.fst (pos.injective eq)).symm

def slack : Layout Unit (arity n m) where
  group _ := univ.image fun t : Fin n × Fin 2 => pos (t.1, none, t.2)
  unique := fun _ _ => Subsingleton.elim _ _

def pairCount (X : Word (arity n m)) (v : Fin n) (q : Option (Fin m)) : ℕ :=
  ∑ c : Fin 2, (X (pos (v, q, c))).toNat

theorem vertex_count (X : Word (arity n m)) (v : Fin n) :
    (vertex v).counts X () =
      pairCount X v none + ∑ e : Fin m, pairCount X v (some e) := by
  unfold Layout.counts vertex
  dsimp only
  rw [sum_image, Fintype.sum_prod_type, Fintype.sum_option]
  · rfl
  · intro a _ b _ h
    exact congrArg Prod.snd (pos.injective h)

theorem block_count (X : Word (arity n m)) (e : Fin m) (v : Fin n) :
    (block e).counts X v = pairCount X v (some e) := by
  unfold Layout.counts block
  dsimp only
  rw [sum_image]
  · rfl
  · intro a _ b _ h
    exact congrArg (fun t => t.2.2) (pos.injective h)

theorem slack_count (X : Word (arity n m)) :
    slack.counts X () = ∑ v : Fin n, pairCount X v none := by
  unfold Layout.counts slack
  dsimp only
  rw [sum_image, Fintype.sum_prod_type]
  · rfl
  · intro a _ b _ h
    exact congrArg (fun t => (t.1, t.2.2)) (pos.injective h)

def wires : Wires (gates n m) (arity n m) where
  rev p := (Equiv.swap (code (.inl (pos.symm p.2).1))
    (code (.inr (pos.symm p.2).2.1)) p.1, p.2)
  inv := by rintro ⟨v, i⟩; simp [Equiv.swap_apply_self]

theorem agrees_pairs {A : Assignment (gates n m) (arity n m)} (h : Agrees wires A)
    (v : Fin n) (q : Option (Fin m)) :
    pairCount (A (code (.inl v))) v q = pairCount (A (code (.inr q))) v q := by
  apply sum_congr rfl
  intro c _
  exact congrArg Bool.toNat (by simpa [wires] using h (code (.inl v), pos (v, q, c)))

variable (G : Graph n m) (ℱ : Cycles m) (b : Fin n → ℕ)

def domains : Domain (gates n m) (arity n m) := fun g =>
  match code.symm g with
  | .inl v => (vertex v).domain fun x => x () = b v
  | .inr (some e) => (block e).domain fun x =>
      ∃ M, Matching G ℱ b M ∧ Deletion.Allowed (cell ℱ e) M ∧ degree G M = x
  | .inr none => slack.domain fun x => x () = 2 ∨ x () = 0

def z : Fin (gates n m) := code (.inr none)

def value : Table (gates n m) (arity n m) ℚ :=
  fun g X => if g = z then -((slack.counts X () : ℕ) : ℚ) else 0

@[simp] theorem value_z (X : Word (arity n m)) :
    value z X = -((slack.counts X () : ℕ) : ℚ) := by simp [value]

theorem objective (A : Assignment (gates n m) (arity n m)) :
    eval A value = -((slack.counts (A z) () : ℕ) : ℚ) := by
  unfold eval
  rw [sum_eq_single_of_mem z (mem_univ _) (fun g _ h => by simp [value, h]), value_z]

variable {G ℱ b}
private theorem fixed (d : ℕ) : JumpExchange (fun x : Unit → ℕ => x () = d) := by
  rintro x y hx hy ⟨⟩ h
  exact False.elim (h (hx.trans hy.symm))

private theorem even : JumpExchange (fun x : Unit → ℕ => x () = 2 ∨ x () = 0) := by
  rintro x y hx hy ⟨⟩ h
  refine ⟨(), ?_⟩
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp_all [advance]

theorem exchange (hex : MaskedExchange G ℱ b) (g : Fin (gates n m)) :
    TriangleFree.Exchange (domains G ℱ b g) (value g) := by
  obtain ⟨v|(_|e), rfl⟩ := code.surjective g
  · simp only [domains, Equiv.symm_apply_apply]
    apply Layout.lift (fixed _)
    intros
    simp [value, z]
  · simp only [domains, Equiv.symm_apply_apply]
    apply Layout.lift even
    intro X Y i j di dj
    simp only [value, z, ↓reduceIte, ← neg_add, ← Nat.cast_add]
    rw [slack.total_add () X Y i j di dj]
  · simp only [domains, Equiv.symm_apply_apply]
    apply Layout.lift (hex (cell ℱ e))
    intros
    simp [value, z]

theorem factor_of_zero (hs : Short G ℱ) {A : Assignment (gates n m) (arity n m)}
    (ha : Feasible wires (domains G ℱ b) A) (hz : slack.counts (A z) () = 0) :
    ∃ M, Factor G ℱ b M := by
  have real (e : Fin m) : ∃ M, Matching G ℱ b M ∧ Deletion.Allowed (cell ℱ e) M ∧
      degree G M = (block e).counts (A (code (.inr (some e)))) := by
    have mem := ha.1 (code (.inr (some e)))
    simp only [domains, Equiv.symm_apply_apply, Layout.mem_domain] at mem
    exact mem.2
  choose words hw using real
  obtain ⟨M, ok, part⟩ := assemble hs words (fun e => (hw e).2.1) (fun e => (hw e).1.1)
  refine ⟨M, ok, funext fun v => ?_⟩
  have mem := ha.1 (code (.inl v))
  simp only [domains, Equiv.symm_apply_apply, Layout.mem_domain, vertex_count] at mem
  rw [slack_count] at hz
  have empty : pairCount (A z) v none = 0 := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _)).mp hz v (mem_univ _)
  have hv := mem.2
  rw [agrees_pairs ha.2 v none, show code (.inr none : Node n m) = z from rfl,
    empty, zero_add] at hv
  rw [degree_pick_sum G ℱ M v, ← hv]
  apply sum_congr rfl
  intro e _
  rw [part, (hw e).2.2, block_count, agrees_pairs ha.2]

theorem optimum (hs : Short G ℱ) (no : ¬∃ M, Factor G ℱ b M)
    {A : Assignment (gates n m) (arity n m)} (ha : Feasible wires (domains G ℱ b) A) :
    eval A value = -2 := by
  have mem := ha.1 z
  simp only [domains, z, Equiv.symm_apply_apply, Layout.mem_domain] at mem
  have two : slack.counts (A z) () = 2 :=
    mem.2.resolve_right fun h => no (factor_of_zero hs ha h)
  rw [objective, two]
  simp

end FourRestricted.Gates
