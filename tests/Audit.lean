-- SPDX-License-Identifier: Apache-2.0
module

-- Include private, generated and exported declarations in the audit.
import Lean
meta import Lean
import all FourRestrictedSolution
import all FourRestricted
import all FourRestricted.Augment
import all FourRestricted.AugmentationLP
import all FourRestricted.BitCycles
import all FourRestricted.BitCyclesScan
import all FourRestricted.BitSAT
import all FourRestricted.BitSATCorrect
import all FourRestricted.BitSATEntries
import all FourRestricted.BitSATGreedy
import all FourRestricted.BitSATLocal
import all FourRestricted.BitSATPrune
import all FourRestricted.BitSATScans
import all FourRestricted.BitSATTable
import all FourRestricted.BitSATTableTime
import all FourRestricted.BitSATTime
import all FourRestricted.BitSearch
import all FourRestricted.BitSearchLists
import all FourRestricted.BitSearchPass
import all FourRestricted.BitSearchPlans
import all FourRestricted.BitSearchRecord
import all FourRestricted.BitSearchStep
import all FourRestricted.BitSearchTime
import all FourRestricted.BlockCover
import all FourRestricted.BlockCoverCycles
import all FourRestricted.BlockCoverLarge
import all FourRestricted.BlockCoverMixed
import all FourRestricted.BlockCoverPairs
import all FourRestricted.BlockCoverPropagation
import all FourRestricted.BlockCoverSix
import all FourRestricted.BlockCoverStructure
import all FourRestricted.BlockCoverWalk
import all FourRestricted.Blocks
import all FourRestricted.CallBound
import all FourRestricted.Cells
import all FourRestricted.Certificate
import all FourRestricted.ClauseBound
import all FourRestricted.CompletionCycles
import all FourRestricted.CompletionEdges
import all FourRestricted.CompletionParallel
import all FourRestricted.CompletionPaths
import all FourRestricted.CompletionProjection
import all FourRestricted.CompletionSquare
import all FourRestricted.CompletionWitness
import all FourRestricted.CyclePacking
import all FourRestricted.Decision
import all FourRestricted.DegreeExchange
import all FourRestricted.DegreeJump
import all FourRestricted.DegreePath
import all FourRestricted.Deletion
import all FourRestricted.Elimination
import all FourRestricted.Encoding
import all FourRestricted.Enumerate
import all FourRestricted.Examples
import all FourRestricted.Exchange
import all FourRestricted.Gates
import all FourRestricted.Interpretation
import all FourRestricted.Jump
import all FourRestricted.LP
import all FourRestricted.LPBounds
import all FourRestricted.LPFromPath
import all FourRestricted.LPJoint
import all FourRestricted.LPMarginals
import all FourRestricted.LPNames
import all FourRestricted.LPToTables
import all FourRestricted.LPTrajectory
import all FourRestricted.Length
import all FourRestricted.LocalPreservation
import all FourRestricted.Machine
import all FourRestricted.Mask
import all FourRestricted.Merge
import all FourRestricted.Moves
import all FourRestricted.Obstruction
import all FourRestricted.Path
import all FourRestricted.PathBasic
import all FourRestricted.PathBlocked
import all FourRestricted.PathClosure
import all FourRestricted.PathEdges
import all FourRestricted.PathMoves
import all FourRestricted.PathPotential
import all FourRestricted.PathStep
import all FourRestricted.Problem
import all FourRestricted.Raw
import all FourRestricted.RawLoop
import all FourRestricted.RawMask
import all FourRestricted.RawPrune
import all FourRestricted.RawTargets
import all FourRestricted.RawTime
import all FourRestricted.Readout
import all FourRestricted.Records
import all FourRestricted.Recovery
import all FourRestricted.Reduction
import all FourRestricted.ResidualCycles
import all FourRestricted.ResidualDegrees
import all FourRestricted.RowChange
import all FourRestricted.Search
import all FourRestricted.SearchBounds
import all FourRestricted.SearchCost
import all FourRestricted.SearchPass
import all FourRestricted.SearchStep
import all FourRestricted.Signatures
import all FourRestricted.Slots
import all FourRestricted.Solution
import all FourRestricted.Specialize
import all FourRestricted.TableSoundness
import all FourRestricted.TwoSAT

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot == `FourRestricted || mod == `FourRestrictedSolution then
      modules := modules + 1
      for name in data.constNames do
        if let some info := env.find? name then
          if info.isAxiom then throwError "Local axiom {name}"
          if info.isTheorem then
            count := count + 1
            for ax in ← collectAxioms name do
              unless allowed.contains ax do
                throwError "{name} uses the unexpected axiom {ax}"
  if count == 0 then throwError "No project theorems found"
  logInfo m!"Checked {count} theorem declarations across {modules} local modules."

#check FourRestricted.optimize_correct
#check FourRestricted.findFactor_correct
#check FourRestricted.SparseTables.rejects

#check FourRestricted.degree_exchange
#check FourRestricted.accepts_of_factor
#check FourRestricted.rejects_of_cover

#check FourRestricted.minimal_block_cover
#check FourRestricted.search_iff
#check FourRestricted.maximumMatching_correct
#check FourRestricted.factor_correct
#check FourRestricted.four_restricted

#check FourRestricted.LP.augmentation_iff
#check FourRestricted.LP.combined_variables_le
#check FourRestricted.LP.combined_terms_le
#check FourRestricted.Raw.finish_correct
#check FourRestricted.Raw.run_time

#check FourRestricted.block_structure
#check FourRestricted.CallBound.decision_calls
#check FourRestricted.Raw.decide_correct
#check FourRestricted.prescribed
#check FourRestricted.four_restricted_machine
#check FourRestricted.square_free_machine
#check FourRestricted.turing_machine
#print axioms FourRestricted.turing_machine
#print axioms FourRestricted.LP.augmentation_iff
#check FourRestricted.LP.augmentation_iff_field
#check FourRestricted.LP.one_length_iff_real
#print axioms FourRestricted.LP.augmentation_iff_real

#print axioms FourRestrictedPublication.polynomial_time
