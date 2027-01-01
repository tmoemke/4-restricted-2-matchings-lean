-- SPDX-License-Identifier: Apache-2.0
module

public import FourRestricted.BitSATTable
public import BitMatch.ScreenRange
meta import BitMatch.ScreenTime

@[expose] public section

/-! Multitape polynomial time for computing the initial table. -/
namespace FourRestricted.Raw.BitSAT
open BitMatch.Scan

theorem literals_time : Timed literals := by unfold literals; sc_time
theorem entries_time : Timed entries := by unfold entries; sc_time literals_time
theorem covered_time : Timed covered := by unfold covered; sc_time
theorem selected_time : Timed selected := by unfold selected; sc_time

theorem edgeList_time : Timed edgeList := by unfold edgeList; sc_time
theorem demand_time : Timed demand := by unfold demand; sc_time
theorem pool_time : Timed pool := by unfold pool; sc_time
theorem position_time : Timed position := by unfold position; sc_time edgeList_time
theorem star_time : Timed star := by unfold star; sc_time edgeList_time

theorem available_time : Timed available := by
  unfold available
  sc_time position_time star_time

theorem incumbent_time : Timed incumbent := by
  unfold incumbent
  sc_time star_time

theorem scope_time : Timed scope := by
  unfold scope
  sc_time position_time incumbent_time covered_time

theorem picked_time : Timed picked := by
  unfold picked
  sc_time position_time incumbent_time selected_time

theorem fixed_time : Timed fixed := by
  unfold fixed
  sc_time position_time star_time incumbent_time

theorem degreeCheck_time : Timed degreeCheck := by
  unfold degreeCheck
  sc_time scope_time demand_time picked_time fixed_time

theorem unitCheck_time : Timed unitCheck := by unfold unitCheck; sc_time

theorem tight_time : Timed tight := by
  unfold tight
  sc_time available_time demand_time

theorem free_time : Timed free := by
  unfold free
  sc_time tight_time edgeList_time

theorem inMask_time : Timed inMask := by unfold inMask; sc_time position_time

theorem cycleCheck_time : Timed cycleCheck := by
  unfold cycleCheck
  sc_time inMask_time position_time free_time selected_time

theorem inspect_time : Timed inspect := by
  unfold inspect
  sc_time unitCheck_time degreeCheck_time cycleCheck_time demand_time pool_time

theorem initial_time : Timed initial := by
  unfold initial
  sc_time entries_time edgeList_time inspect_time

end FourRestricted.Raw.BitSAT
