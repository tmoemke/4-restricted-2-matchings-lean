-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSearch
public import BitMatch.ScreenRange
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
meta import BitMatch.ScreenTime

@[expose] public section

/-!
Multitape polynomial time for the encoded augmentation test.
Each stage is a bounded list computation. The iteration is certified
using a common upper bound on the encoded size of every intermediate
table, valid even for malformed inputs.
-/
namespace FourRestricted.Raw
open BitMatch.Scan Turing.MultiTapeTM

namespace BitSearch

theorem masks_time (k : ℕ) : Timed (masks k) := by
  change Timed (fun n => (BitMatch.bounded k (List.range n)).map
    fun l => (List.range n).map fun i => decide (i ∈ l))
  scan_step
  · have h : Timed (BitMatch.bounded (α := ℕ) k) := BitMatch.bounded_time encUnary k
    exact h.comp (indices now)
  · scan_step
    · exact indices (one now)
    · exact memL (two now) (two (one now))

theorem raiseVec_time : Timed raiseVec := by unfold raiseVec; sc_time

theorem vectors_time (k : ℕ) : Timed (vectors k) := by
  induction k with
  | zero =>
    rw [show vectors 0 = fun n => [(List.range n).map fun _ => 0] from funext (vectors.eq_1)]
    sc_time
  | succ k ih =>
    rw [funext (fun n => vectors.eq_2 n k)]
    sc_time ih raiseVec_time

theorem observations_time (k : ℕ) : Timed (observations k) := by
  unfold observations
  sc_time (masks_time k) (vectors_time 2)

theorem sees_time : Timed sees := by unfold sees; sc_time
theorem touches_time : Timed touches := by unfold touches; sc_time
theorem deg_time : Timed deg := by unfold deg; sc_time touches_time
theorem sub_time : Timed sub := by unfold sub; sc_time
theorem avoids_time : Timed avoids := by unfold avoids; sc_time sub_time
theorem total_time : Timed total := by
  unfold total
  scan_step
  scan_step
  · exact now
  · exact toInt (two now)
theorem meets_time : Timed meets := by unfold meets; sc_time deg_time

set_option maxHeartbeats 800000 in
theorem legal_time : Timed legal := by unfold legal; sc_time meets_time sees_time avoids_time total_time

theorem restrict_time : Timed restrict := by unfold restrict; sc_time sees_time

theorem diff_time : Timed diff := ComputableInPolyTime.unary_sub

theorem start_time : Timed start := by unfold start; sc_time diff_time deg_time

theorem point_time : Timed point := by unfold point; sc_time touches_time
theorem points_time : Timed points := by unfold points; sc_time point_time
theorem valid_time : Timed valid := by unfold valid; sc_time point_time

theorem plans_time : Timed plans := by
  unfold plans
  sc_time (vectors_time 2) valid_time

theorem outside_time : Timed outside := by unfold outside; sc_time point_time
theorem erase_time : Timed erase := by unfold erase; sc_time
theorem fixed_time : Timed fixed := by unfold fixed; sc_time

set_option maxHeartbeats 1400000 in
theorem step_time : Timed step := by
  unfold step
  dsimp only
  sc_time total_time erase_time outside_time fixed_time legal_time

private theorem consistent_eq : consistent = fun p => (masks 6 p.1.2.2.length).all fun t =>
    !(sub (t,p.2.2.1)) || p.2.1.any fun a => decide ((t,restrict (p.1.1,t,p.2.2.2)) = a) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp [consistent]

theorem consistent_time : Timed consistent := by
  rw [consistent_eq]
  scan_step
  sc_time (masks_time 6) sub_time restrict_time

theorem applyMove_time : Timed applyMove := by unfold applyMove; sc_time

set_option maxHeartbeats 1200000 in
theorem witness_time : Timed witness := by
  unfold witness
  dsimp only
  sc_time (observations_time 30) restrict_time applyMove_time step_time consistent_time

theorem extend_time : Timed extend := by
  unfold extend
  sc_time (masks_time 15) sub_time points_time witness_time

theorem pass_time : Timed pass := by unfold pass; sc_time plans_time extend_time

theorem pool_time : Timed pool := by
  unfold pool
  sc_time (masks_time 6) (observations_time 12)

theorem init_time : Timed init := by
  unfold init
  sc_time (masks_time 6) restrict_time start_time

theorem update_time : Timed update := by unfold update; sc_time pool_time pass_time
theorem close_time : Timed close := by unfold close; sc_time (observations_time 0) pass_time

theorem iterate_sublist (d : Near) (i : ℕ) :
    (iterate (d,i)).Sublist (init d ++ pool d.1) := by
  cases i with
  | zero => exact List.sublist_append_left _ _
  | succ i =>
    simp only [iterate, Function.iterate_succ_apply', update]
    exact List.filter_sublist.trans (List.sublist_append_right _ _)

theorem iterate_time : Timed iterate := by
  have h : Timed (fun p : Near × ℕ => init p.1 ++ pool p.1.1) :=
    appendL (init_time.comp (one now)) (pool_time.comp (one (one now)))
  refine ComputableInPolyTime.iterateWith (par := fun p : Near × ℕ => p.1.1)
    (count := fun p => p.2) (init := fun p => init p.1)
    (step := fun d t => update (d,t))
    (encPar := enc) (encState := enc)
    (one (one now)) (two now) (init_time.comp (one now)) update_time
    (ComputableInPolyTime.polyBounded_length h) ?_
  intro p i _
  exact length_encList_sublist enc (iterate_sublist p.1 i)

end BitSearch

theorem decide_time : Timed decideNear := by
  unfold decideNear
  sc_time BitSearch.close_time BitSearch.iterate_time

end FourRestricted.Raw
