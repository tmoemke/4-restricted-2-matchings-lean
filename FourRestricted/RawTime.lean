-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.RawLoop
public import BitMatch.ScreenRange
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

@[expose] public section

/-! Polynomial bit cost of constructing the queries and running the outer
loops. The same size invariant covers every list input, even when the
endpoints, capacities or lengths are inconsistent. -/
namespace FourRestricted.Raw
open Turing.MultiTapeTM ComputableInPolyTime BitMatch.Scan

theorem thin_time {α : Type} [Code α] (a : α) : Timed (thin a) := by
  unfold thin
  sc_time

theorem kept_time : Timed kept := by unfold kept; sc_time

theorem trim_time : Timed trim := by
  unfold trim
  dsimp only
  sc_time (thin_time (0,0)) (thin_time false) kept_time

theorem eraseBit_time : Timed eraseBit := by unfold eraseBit; sc_time

variable {test : Near → Bool} {last : Trial → List Bool}

theorem pruneStep_time (ht : Timed test) :
    Timed (fun p : (Near × List Bool) × ℕ => pruneStep test p.1.1 p.1.2 p.2) := by
  unfold pruneStep
  sc_time ht trim_time eraseBit_time

theorem prune_time (ht : Timed test) : Timed (prune test) := by
  have xs : Timed (fun x : Near => List.range x.2.length) := by (sc_time)
  have init : Timed (fun x : Near => (List.range x.2.length).map fun _ => true) := by (sc_time)
  have size : Timed (fun x : Near => x.2.length * 3) := by (sc_time)
  refine foldlWith_inv (encA := encUnary) (encL := encList encUnary) (step := pruneStep test) now xs init (pruneStep_time ht)
    (fun x d => d.length = x.2.length) (by simp) ?_ (polyBounded size) ?_
  · intro x d a _ h
    exact (pruneStep_length _ _ _ _).trans h
  · intro x d h
    change (encList encBool d).length ≤ _
    rw [length_encList_of_forall _ _ (k := 1) (fun _ _ => rfl), h]

theorem recover_time (ht : Timed test) (hl : Timed last) : Timed (recover test last) := by
  unfold recover
  sc_time hl (prune_time ht)

theorem countAt_time : Timed countAt := by unfold countAt; sc_time
theorem deg_time : Timed deg := by unfold deg; sc_time countAt_time
theorem target_time : Timed target := by unfold target; sc_time countAt_time
theorem fits_time : Timed fits := by unfold fits; sc_time
theorem replace_time : Timed replace := by unfold replace; sc_time

theorem targets_time (ht : Timed test) : Timed (targets test) := by
  unfold targets
  dsimp only
  sc_time fits_time ht replace_time target_time

theorem advanceWord_time (ht : Timed test) (hl : Timed last) : Timed (advanceWord test last) := by
  unfold advanceWord
  dsimp only
  sc_time (targets_time ht) (recover_time ht hl) replace_time

theorem startWord_time : Timed startWord := by unfold startWord; sc_time

theorem rounds_time (ht : Timed test) (hl : Timed last) :
    Timed (fun x : Input => rounds test last x x.2.2.length) := by
  have size : Timed (fun x : Input => x.1.length * 3) := by (sc_time)
  have len : Timed (fun x : Input => x.2.2.length) := by (sc_time)
  refine iterateWith (step := fun x w => advanceWord test last (x,w))
    now len startWord_time (advanceWord_time ht hl) (polyBounded size) ?_
  intro x i _
  change (encList encBool (rounds test last x i)).length ≤ _
  rw [length_encList_of_forall _ _ (k := 1) (fun _ _ => rfl), rounds_length]

theorem run_time (ht : Timed test) (hl : Timed last) : Timed (run test last) := by
  exact pair (eqB (deg_time.comp (pair now (rounds_time ht hl))) (two (two now)))
    (rounds_time ht hl)

end FourRestricted.Raw
