-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.RawTime
public import FourRestricted.BitCycles
public import FourRestricted.BitSAT
public import RationalLP.Tidy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

@[expose] public section

/-! A single input format covers both prescribed families and graph-only
instances. With the generation flag set, the machine constructs every
square and optionally every triangle. The output is a feasibility bit
followed by the incidence vector of a maximum matching. -/
namespace FourRestricted.Raw
open Turing.MultiTapeTM BitMatch.Scan TriangleFree

abbrev Request := Bool × Bool × Input

def decoder : Decoder (enc (α := Request)) :=
  Decoder.bool.pair (Decoder.bool.pair
    ((Decoder.unary.pair Decoder.unary).list.pair (Decoder.bool.list.list.pair Decoder.unary.list)))

def prepare (r : Request) : Input :=
  let x := r.2.2
  if r.1 then
    (x.1, if r.2.1 then generate true x.1 x.2.2.length else generate false x.1 x.2.2.length,
     x.2.2)
  else x

theorem prepare_time : Timed prepare := by
  have p := two (two (now (α := Request)))
  have g (t : Bool) := (generate_time t).comp (pair (one p) (sizeL (two (two p))))
  exact iteB (one now) (pair (one p)
    (pair (iteB (one (two now)) (g true) (g false)) (two (two p)))) p

def output (a : Answer) := a.1 :: a.2

def program (test : Near → Bool) (s : List Bool) : List Bool :=
  output (run test finish (prepare (decoder.decode s)))

theorem program_time {test : Near → Bool} (ht : Timed test) :
    RationalLP.TidyPolyTime (program test) := by
  apply RationalLP.tidy
  have out : Timed output := consL (one now) (two now)
  have f := out.comp ((run_time ht finish_time).comp prepare_time)
  exact (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.comp f decoder.computableInPolyTime)

variable {n m : ℕ}

def explicitInput (G : Graph n m) (cs : Family) (b : Fin n → ℕ) : List Bool :=
  enc (false,false,input G cs b)

def generatedInput (G : Graph n m) (inc : Bool) (b : Fin n → ℕ) : List Bool :=
  enc (true,inc,input G [] b)

def CorrectOutput (G : Graph n m) (𝒞 : Cycles m) (b : Fin n → ℕ) (s : List Bool) : Prop :=
  ∃ M, Maximum G 𝒞 b M ∧
    ((s = true :: List.ofFn M ∧ Factor G 𝒞 b M) ∨
     (s = false :: List.ofFn M ∧ ¬∃ N, Factor G 𝒞 b N))

def Specification (f : List Bool → List Bool) : Prop :=
  (∀ {n m : ℕ} (G : Graph n m) (𝒞 : Cycles m) (cs : Family) (b : Fin n → ℕ),
    Represents 𝒞 cs → Short G 𝒞 → (∀ v, b v ≤ 2) →
    CorrectOutput G 𝒞 b (f (explicitInput G cs b))) ∧
  (∀ {n m : ℕ} (G : Graph n m) (inc : Bool) (b : Fin n → ℕ),
    (∀ v, b v ≤ 2) →
    CorrectOutput G (enumerate G inc) b (f (generatedInput G inc b)))

theorem solves_output {test : Near → Bool} (ht : Decides test) {G : Graph n m}
    {𝒞 : Cycles m} {b : Fin n → ℕ} {cs : Family}
    (hr : Represents 𝒞 cs) (hs : Short G 𝒞) (hb : ∀ v, b v ≤ 2) :
    CorrectOutput G 𝒞 b (output (run test finish (input G cs b))) := by
  obtain ⟨M, eq, hm, yes, no⟩ := run_correct ht finish_correct hr hs hb
  refine ⟨M,hm,?_⟩
  rw [output,eq]
  cases h : (run test finish (input G cs b)).1
  · exact .inr ⟨rfl,no.mp h⟩
  · exact .inl ⟨rfl,yes.mp h⟩

theorem program_spec {test : Near → Bool} (ht : Decides test) :
    Specification (program test) := by
  constructor
  · intro n m G 𝒞 cs b hr hs hb
    rw [program, explicitInput, decoder.decode_enc]
    exact solves_output ht hr hs hb
  · intro n m G inc b hb
    have e : prepare (true, inc, input G [] b) =
        input G (generate inc (edges G) n) b := by
      cases inc <;> simp [prepare,input]
    rw [program, generatedInput, decoder.decode_enc, e]
    exact solves_output ht (generate_correct G inc) (short_enumerate G inc) hb

end FourRestricted.Raw
