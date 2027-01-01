-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.LPNames

@[expose] public section

namespace FourRestricted.LP
open TriangleFree Finset

variable {n m ℓ t : ℕ} {G : Graph n m} {b : Fin n → ℕ} {𝒞 : Cycles m} {M : Word m}
    {U T : Finset (Fin n)}

variable {I J : Finset (Name n)} {x y : Record n m} {k : MoveKind} {p q : Proposal G k}
    {a : Joint G b ℓ I} {c : Joint G b ℓ J}

def proj (sub : J ⊆ I) (a : Joint G b ℓ I) : Joint G b ℓ J :=
  fun i => a ⟨i.val, sub i.property⟩

def Has (a : Joint G b ℓ I) (i : Name n) (v : Value m i) : Prop :=
  ∃ h : i ∈ I, (a ⟨i, h⟩).val = v

theorem Has.unique {i : Name n} {v w : Value m i} (h : Has a i v) (g : Has a i w) :
    v = w := by
  obtain ⟨hi, hv⟩ := h
  obtain ⟨_, hw⟩ := g
  exact hv.symm.trans hw

theorem Has.extend {i : Name n} {v : Value m i} (h : Has c i v)
    (sub : J ⊆ I) (eq : proj sub a = c) : Has a i v := by
  subst c
  obtain ⟨hi, hv⟩ := h
  exact ⟨sub hi, hv⟩

theorem Has.restrict {i : Name n} {v : Value m i} (h : Has a i v)
    (sub : J ⊆ I) (hi : i ∈ J) : Has (proj sub a) i v :=
  ⟨hi, h.choose_spec⟩

/-- All the displayed stars agree with a single record. -/
structure Reports (a : Joint G b ℓ I) (t : ℕ) (U : Finset (Fin n)) (x : Record n m) : Prop where
  deficit : Has a (.deficit t) x.missing
  stars : ∀ v ∈ U, Has a (.star t v) (selectedStar G x.bits v)

theorem Reports.extend (h : Reports c t U x)
    (sub : J ⊆ I) (eq : proj sub a = c) : Reports a t U x :=
  ⟨h.deficit.extend sub eq, fun v hv => (h.stars v hv).extend sub eq⟩

theorem Reports.smaller (h : Reports a t U x) (ht : T ⊆ U) :
    Reports a t T (Record.restrict G T x) := by
  refine ⟨h.deficit, fun v hv => ?_⟩
  rw [Record.restrict_star _ _ hv]
  exact h.stars v (ht hv)

theorem Reports.restrict (h : Reports a t U x) (sub : frame t U ⊆ I) :
    Reports (proj sub a) t U x :=
  ⟨h.deficit.restrict sub (mem_insert_self _ _),
    fun v hv => (h.stars v hv).restrict sub (mem_insert_of_mem (mem_image_of_mem _ hv))⟩

/-- No choices of unreported bits can distinguish two legal records on
the same names, since every selected edge must be reported. -/
theorem Reports.unique (h : Reports a t U x) (h' : Reports a t U y)
    (hx : x.Legal G 𝒞 b U) (hy : y.Legal G 𝒞 b U) : x = y := by
  have sub : ∀ {x y : Record n m}, Reports a t U x → Reports a t U y → x.Legal G 𝒞 b U →
      ∀ e, x.bits e = true → y.bits e = true := by
    intro x y rx ry lx e he
    obtain ⟨v, hv, inc⟩ : ∃ v ∈ U, (G.edge e).1 = v ∨ (G.edge e).2 = v := by
      rcases lx.reported e he with h₁ | h₂
      · exact ⟨_, h₁, .inl rfl⟩
      · exact ⟨_, h₂, .inr rfl⟩
    have eq : selectedStar G x.bits v = selectedStar G y.bits v :=
      (rx.stars v hv).unique (ry.stars v hv)
    have mem : e ∈ selectedStar G x.bits v := mem_selectedStar.mpr ⟨he, inc⟩
    rw [eq] at mem
    exact (mem_selectedStar.mp mem).1
  have bits : x.bits = y.bits := funext fun e =>
    Bool.eq_iff_iff.mpr ⟨sub h h' hx e, sub h' h hy e⟩
  exact congrArg₂ Record.mk bits (h.deficit.unique h'.deficit)

/-- A proposal is determined once the old deficit and the change of
edges are fixed. The same choice must work for every extension. -/
structure Specifies (a : Joint G b ℓ I) (t : ℕ) (p : Proposal G k) : Prop where
  move : Has a (.move t) (p.add, p.drop)
  old : Has a (.deficit t) p.old

theorem Specifies.extend (h : Specifies c t p) (sub : J ⊆ I) (eq : proj sub a = c) :
    Specifies a t p :=
  ⟨h.move.extend sub eq, h.old.extend sub eq⟩

theorem Specifies.unique (h : Specifies a t p) (g : Specifies a t q) : p = q := by
  have mov : (p.add, p.drop) = (q.add, q.drop) := h.move.unique g.move
  have old : p.old = q.old := h.old.unique g.old
  cases p
  cases q
  simp only [Prod.mk.injEq] at mov
  simp only at old
  obtain ⟨rfl, rfl⟩ := mov
  obtain rfl := old
  rfl

theorem exists_proposal (a : Joint G b ℓ (bridge t U)) :
    ∃ p : Proposal G (phase ℓ t), Specifies a t p := by
  let d := a ⟨.deficit t, mem_insert_of_mem (mem_insert_self _ _)⟩
  let q := a ⟨.move t, mem_insert_self _ _⟩
  have valid : q.val ∈ Search.valid G (phase ℓ t) := q.property
  obtain ⟨kind, small⟩ := (mem_filter.mp valid).2
  have h : ∀ k, Search.Kind k q.val.1 q.val.2 →
      ∃ p : Proposal G k, Specifies a t p := by
    intro k hk
    refine ⟨⟨d.val, q.val.1, q.val.2, ?_, small⟩, ?_, ?_⟩
    · cases k <;> exact hk
    · exact ⟨mem_insert_self _ _, rfl⟩
    · exact ⟨mem_insert_of_mem (mem_insert_self _ _), rfl⟩
  exact h _ kind

end FourRestricted.LP
