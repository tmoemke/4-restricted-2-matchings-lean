-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.RawTargets

@[expose] public section

/-! A bounded sequence of improvements, with explicit controls on the
length of the intermediate state on arbitrary inputs. -/
namespace FourRestricted.Raw
open TriangleFree

variable {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {cs : Family}
    {M : Word m} {b : Fin n → ℕ} {test : Near → Bool} {last : Trial → List Bool}

def advanceWord (test : Near → Bool) (last : Trial → List Bool) (x : Near) : List Bool :=
  let ts := targets test x
  if decide (ts.length = 0) then x.2 else
    let nxt := recover test last (replace (x, ts.getD 0 []))
    if decide (nxt.length = x.2.length) then nxt else x.2

def startWord (x : Input) : List Bool := (List.range x.1.length).map fun _ => false

def rounds (test : Near → Bool) (last : Trial → List Bool) (x : Input) (k : ℕ) :
    List Bool := (fun w => advanceWord test last (x,w))^[k] (startWord x)

def run (test : Near → Bool) (last : Trial → List Bool) (x : Input) : Answer :=
  let w := rounds test last x x.2.2.length
  (decide (deg (x,w) = x.2.2), w)

theorem rounds_length (test : Near → Bool) (last : Trial → List Bool) (x : Input) (k : ℕ) :
    (rounds test last x k).length = x.1.length := by
  induction k with
  | zero => simp [rounds,startWord]
  | succ k ih =>
    rw [rounds, Function.iterate_succ_apply']
    change (advanceWord test last (x, rounds test last x k)).length = _
    unfold advanceWord
    dsimp only
    split
    · exact ih
    · split
      · next h => exact (of_decide_eq_true h).trans ih
      · exact ih

theorem maximal_of_empty (ht : Decides test) (hr : Represents 𝒞 cs) (hs : Short G 𝒞)
    (hb : ∀ i, b i ≤ 2) (hm : Matching G 𝒞 b M)
    (empty : targets test (near G cs b M) = []) : Maximum G 𝒞 b M := by
  refine ⟨hm, fun N hn => ?_⟩
  by_contra! h
  obtain ⟨s,t,le,U,hf⟩ := improving_pair (degree_exchange hs hb) hm hn h
  let a := augment (degree G M) s t
  have ha : Matching G 𝒞 a M := ⟨hm.1, fun i => by dsimp [a,augment]; omega⟩
  have gap : (∑ i, a i) = 2 * size M + 2 := by rw [sum_augment, handshaking]
  have yes := (ht hr hs (fun i => (le i).trans (hb i)) ha gap).mpr ⟨U,hf⟩
  have mem := (mem_targets test G cs b M (List.ofFn a)).mpr ⟨s,t,rfl,le,yes⟩
  rw [empty] at mem
  exact List.not_mem_nil mem

theorem round_correct (ht : Decides test) (hl : Finishes last) (hr : Represents 𝒞 cs)
    (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2) (hm : Matching G 𝒞 b M) :
    ∃ U, advanceWord test last (near G cs b M) = List.ofFn U ∧ Matching G 𝒞 b U ∧
      (size U = size M + 1 ∨ Maximum G 𝒞 b U) := by
  unfold advanceWord
  cases eq : targets test (near G cs b M) with
  | nil => exact ⟨M, rfl, hm, .inr (maximal_of_empty ht hr hs hb hm eq)⟩
  | cons z zs =>
    have mem : z ∈ targets test (near G cs b M) := by rw [eq]; exact List.mem_cons_self
    obtain ⟨s,t,rfl,le,yes⟩ := (mem_targets test G cs b M z).mp mem
    let a := augment (degree G M) s t
    have ha : Matching G 𝒞 a M := ⟨hm.1, fun i => by dsimp [a,augment]; omega⟩
    have gap : (∑ i, a i) = 2 * size M + 2 := by rw [sum_augment, handshaking]
    obtain ⟨U,hu,hf⟩ := recover_correct ht hl hr hs (fun i => (le i).trans (hb i)) ha gap yes
    refine ⟨U, ?_, ⟨hf.1, hf.2.le.trans le⟩, .inl ?_⟩
    · change (if decide ((recover test last (near G cs a M)).length = (List.ofFn M).length)
        then recover test last (near G cs a M) else List.ofFn M) = _
      simp [a,hu]
    · have h := hf.matching.factor_iff.mp hf
      dsimp [a] at gap
      omega

theorem rounds_correct (ht : Decides test) (hl : Finishes last) (hr : Represents 𝒞 cs)
    (hs : Short G 𝒞) (hb : ∀ i, b i ≤ 2) (k : ℕ) :
    ∃ U, rounds test last (input G cs b) k = List.ofFn U ∧ Matching G 𝒞 b U ∧
      (k ≤ size U ∨ Maximum G 𝒞 b U) := by
  induction k with
  | zero =>
    refine ⟨_, ?_, hs.empty_matching b, .inl (Nat.zero_le _)⟩
    change startWord _ = List.ofFn _
    simp only [startWord,input,edges,List.length_ofFn,range_fin m,List.map_map]
    rw [List.ofFn_eq_map]
    rfl
  | succ k ih =>
    obtain ⟨X,hx,hM,he⟩ := ih
    obtain ⟨U,hu,hN,hsz⟩ := round_correct ht hl hr hs hb hM
    refine ⟨U, ?_, hN, ?_⟩
    · rw [rounds, Function.iterate_succ_apply']
      change advanceWord test last (_, rounds test last (input G cs b) k) = _
      rw [hx]
      exact hu
    rcases hsz with p|p
    · rcases he with e|e
      · exact .inl (by omega)
      · have := e.2 U hN
        omega
    · exact .inr p

/-- The first bit records whether a factor exists. The remaining bits
give a maximum matching, which is a factor whenever one exists. -/
def Solves (f : Input → Answer) : Prop :=
  ∀ {n m : ℕ} {G : Graph n m} {𝒞 : Cycles m} {cs : Family} {b : Fin n → ℕ},
    Represents 𝒞 cs → Short G 𝒞 → (∀ v, b v ≤ 2) →
    ∃ U, (f (input G cs b)).2 = List.ofFn U ∧ Maximum G 𝒞 b U ∧
      ((f (input G cs b)).1 = true ↔ Factor G 𝒞 b U) ∧
      ((f (input G cs b)).1 = false ↔ ¬ ∃ N, Factor G 𝒞 b N)

theorem run_correct (ht : Decides test) (hl : Finishes last) : Solves (run test last) := by
  intro n m G 𝒞 cs b hr hs hb
  obtain ⟨U,eq,hm,hh⟩ := rounds_correct ht hl hr hs hb n
  have max : Maximum G 𝒞 b U := hh.elim
    (fun h => ⟨hm, fun N hn => (hn.size_le hb).trans h⟩) id
  have len : (input G cs b).2.2.length = n := List.length_ofFn
  have yes : (run test last (input G cs b)).1 = true ↔ Factor G 𝒞 b U := by
    simp only [run, len, eq, decide_eq_true_eq]
    change deg (near G cs b U) = List.ofFn b ↔ _
    rw [deg_eq, List.ofFn_injective.eq_iff]
    exact ⟨fun h => ⟨hm.1,h⟩, fun h => h.2⟩
  refine ⟨U, by simp only [run, len, eq], max, yes, ?_⟩
  rw [max.factor_iff, ← yes]
  exact Bool.eq_false_iff

end FourRestricted.Raw
