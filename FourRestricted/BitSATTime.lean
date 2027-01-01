-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSATTableTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
meta import BitMatch.ScreenTime

@[expose] public section

/-! Polynomial time for both bounded iterations. During pruning the
encoded table only shrinks. During greedy extension the accumulator
has exactly as many bits as the number of completed steps. -/
namespace FourRestricted.Raw
open BitMatch.Scan
namespace BitSAT
open Turing.MultiTapeTM ComputableInPolyTime

theorem prune_time : Timed (fun z : ℕ × Table => prune z.1 z.2) := by
  unfold prune fits agrees
  sc_time

theorem grow_time : Timed (fun z : Table × List Bool => grow z.1 z.2) := by
  unfold grow accept agrees lit
  dsimp only
  sc_time

theorem close_time : Timed (fun z : ℕ × Table => close z.1 z.2) := by
  have n : Timed (fun z : ℕ × Table => z.1) := one now
  have r : Timed (fun z : ℕ × Table => z.2) := two now
  refine iterateWith (step := prune) n (sizeL r) r prune_time
    (polyBounded_length r) ?_
  intro x i _
  exact length_encList_sublist _ (prune_sublist _ _ _)

theorem greedy_time : Timed (fun z : ℕ × Table => greedy z.1 z.2) := by
  have n : Timed (fun z : ℕ × Table => z.1) := one now
  have r : Timed (fun z : ℕ × Table => z.2) := two now
  have size := unary_mul' n (const 3)
  refine iterateWith (step := grow) r n (hold ([] : List Bool)) grow_time size.polyBounded ?_
  intro x i hi
  refine length_encList_le_mul encBool (b := 1) ?_ (fun _ _ => le_rfl)
  exact (greedy_length i x.2).trans_le hi

theorem solve_time : Timed (fun z : ℕ × Table => solve z.1 z.2) :=
  greedy_time.comp (pair (one now) close_time)

end BitSAT

private theorem pair_comp_time {α β γ δ : Type} [Code α] [Code β] [Code γ] [Code δ]
    {f : α → β → γ} {g : δ → α} {h : δ → β}
    (hf : Timed (fun z : α × β => f z.1 z.2)) (hg : Timed g) (hh : Timed h) :
    Timed (fun x => f (g x) (h x)) := hf.comp (pair hg hh)

theorem finish_time : Timed finish := by
  unfold finish
  exact pair_comp_time (f := BitSAT.solve) BitSAT.solve_time
    (sizeL BitSAT.edgeList_time) BitSAT.initial_time

end FourRestricted.Raw
