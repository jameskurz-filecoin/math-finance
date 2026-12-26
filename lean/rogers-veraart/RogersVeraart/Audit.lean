module

import all RogersVeraart.Defs
import all RogersVeraart.ClearingEquiv
import all RogersVeraart.Faithfulness
import all RogersVeraart.RecordScore
import all RogersVeraart.RecordDuality
import all RogersVeraart.Boundary
import all RogersVeraart.SharpnessAndBoundary
import all RogersVeraart.Main
import all RogersVeraart.Unbalanced
import all RogersVeraart.FullSquare
import all RogersVeraart.PalomarBridge
import all PalomarSolution
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Axiom audit

The first command fails the build if *any* declaration whose name starts with `RogersVeraart` or
`PalomarRogersVeraart` (including private and auxiliary ones) depends on an axiom outside
`propext`, `Classical.choice`, `Quot.sound`, or if one of these declarations is itself an axiom. The
modules are imported with `import all`, so that proofs are visible. The rest prints the axioms of
the main theorems and of the seven Palomar statements.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (root, minThms) in [(`RogersVeraart, 700), (`PalomarRogersVeraart, 7)] do
    let names := env.constants.fold (init := #[]) fun acc nm _ =>
      if root.isPrefixOf ((privateToUserName? nm).getD nm) then acc.push nm else acc
    let mut thms : Nat := 0
    for nm in names do
      let axs ← liftCoreM (collectAxioms nm)
      for ax in axs do
        unless allowed.contains ax do
          throwError "{nm} depends on the forbidden axiom {ax}"
      match env.find? nm with
      | some (.thmInfo _) => thms := thms + 1
      | some (.axiomInfo _) => throwError "{nm} is an axiom, or its proof is not visible"
      | _ => pure ()
    if thms < minThms then throwError "audit of {root} found only {thms} theorems"
    logInfo m!"audited {names.size} declarations of {root} ({thms} theorems): only {allowed}"

namespace RogersVeraart

#print axioms clearing_order_equivalence
#print axioms record_formula
#print axioms reverse_pair_inequality
#print axioms bailout_guarantee
#print axioms sharp_constant
#print axioms boundary_positive_recovery
#print axioms boundary_zero_recovery
#print axioms netted_lower_bound
#print axioms netted_corner
#print axioms nonneg_of_super
#print axioms isUnit_one_sub
#print axioms inv_one_sub_nonneg
#print axioms score_eq_recScore
#print axioms score_add_score_rev_le
#print axioms Network.isUnit_res
#print axioms Network.res_nonneg
#print axioms Network.res_submatrix
#print axioms Network.isUnit_A
#print axioms Network.sStar_nonneg
#print axioms Network.short_sStar_bounds
#print axioms Network.sStar_clearing
#print axioms Network.exists_least_fixed
#print axioms Network.isClearing_iff_isLeast
#print axioms Network.exists_order_of_clearing
#print axioms Network.pathE_one
#print axioms Network.pathE_shift
#print axioms Network.pathE_score
#print axioms Network.At_dualY
#print axioms Network.dualY_eq
#print axioms Network.dualF_eq
#print axioms Network.dualY_nonneg
#print axioms Network.recU_rec
#print axioms Network.H_transpose_eq
#print axioms Network.orderCost_eq
#print axioms Network.isLeast_orderCost
#print axioms Network.tendsto_pathE_score
#print axioms Network.record_sum_le_of_le
#print axioms Network.record_sum_le_of_ge
#print axioms Network.reverse_pair_le
#print axioms Network.min_reverse_pair_le
#print axioms Network.isLeast_bailoutCost
#print axioms Network.bailoutCost_eq_iInf
#print axioms Network.exists_clearing_bailout_le
#print axioms isLeast_K2
#print axioms bailoutCost_K2
#print axioms isLeast_C3
#print axioms bailoutCost_C3
#print axioms K2_boundary_zero
#print axioms C3_boundary_zero
#print axioms Network.bailoutCost_boundary_pos
#print axioms Network.isLeast_boundary_zero
#print axioms Network.bailoutCost_boundary_zero_le
#print axioms Network.bailoutCost_boundary_zero_netted_le
#print axioms OpenNetwork.reduce_clearing
#print axioms OpenNetwork.reduce_isReduced
#print axioms OpenNetwork.reduce_c
#print axioms OpenNetwork.reduce_S
#print axioms OpenNetwork.S_le_W
#print axioms OpenNetwork.isClearing_iff_isLeast
#print axioms OpenNetwork.bailoutCost_le_reduce
#print axioms OpenNetwork.IsReduced.excessive
#print axioms OpenNetwork.sStar_nonneg
#print axioms OpenNetwork.short_sStar_bounds
#print axioms OpenNetwork.sStar_clearing
#print axioms OpenNetwork.exists_order_of_clearing
#print axioms OpenNetwork.isLeast_orderCost
#print axioms OpenNetwork.orderCost_eq
#print axioms OpenNetwork.tendsto_orderCost
#print axioms OpenNetwork.bailoutCost_eq_iInf
#print axioms OpenNetwork.pair_le_of_ge
#print axioms OpenNetwork.pair_val_diag
#print axioms OpenNetwork.IsReduced.alive_convex
#print axioms OpenNetwork.telescope_le
#print axioms OpenNetwork.pair_le_of_le
#print axioms OpenNetwork.bailoutCost_le
#print axioms OpenNetwork.phaseOne_iff
#print axioms OpenNetwork.pairConst_phaseOne
#print axioms OpenNetwork.pairConst_phaseTwoThree
#print axioms OpenNetwork.toOpen_bailoutCost
#print axioms OpenNetwork.toOpen_S
#print axioms OpenNetwork.two_orderCost
#print axioms OpenNetwork.bailoutCost_two
#print axioms OpenNetwork.two_identity
#print axioms OpenNetwork.bailoutCost_two_le
#print axioms OpenNetwork.exists_pairRatio
#print axioms OpenNetwork.isLUB_two_bank
#print axioms OpenNetwork.cConst_lt_twoBankConst
#print axioms OpenNetwork.bailoutCost_anti
#print axioms OpenNetwork.bailoutCost_boundary_le
#print axioms OpenNetwork.pairNet_boundary_lower
#print axioms OpenNetwork.isLUB_boundary
#print axioms OpenNetwork.isGreatest_phaseOne
#print axioms OpenNetwork.balanced_survives_iff
#print axioms OpenNetwork.phaseTwoThree_bounds
#print axioms OpenNetwork.cert_Z
#print axioms OpenNetwork.fixed_product
#print axioms OpenNetwork.first_step
#print axioms OpenNetwork.pot_fresh
#print axioms OpenNetwork.plackettLuceWeight_symm
#print axioms OpenNetwork.sum_plackettLuceWeight
#print axioms OpenNetwork.prob_first
#print axioms OpenNetwork.prob_first_second
#print axioms OpenNetwork.tendsto_back_sStar
#print axioms OpenNetwork.back_le
#print axioms OpenNetwork.perBank_expectation_le
#print axioms OpenNetwork.perBank_expectation_le_list
#print axioms OpenNetwork.bailoutCost_le_twoBankConst
#print axioms OpenNetwork.bailoutCost_le_pad
#print axioms OpenNetwork.isLUB_solvent_all
#print axioms OpenNetwork.isLUB_ratios_all
#print axioms PalomarBridge.isLUB_solvent_all
#print axioms PalomarBridge.balanced_survives_iff
#print axioms PalomarBridge.sharp_constant
#print axioms PalomarBridge.netted_corner

end RogersVeraart

#print axioms PalomarRogersVeraart.bailoutCost_le_twoBankConst
#print axioms PalomarRogersVeraart.isLUB_solvent_all
#print axioms PalomarRogersVeraart.perBank_expectation_le
#print axioms PalomarRogersVeraart.balanced_survives_iff
#print axioms PalomarRogersVeraart.reverse_pair_inequality
#print axioms PalomarRogersVeraart.sharp_constant
#print axioms PalomarRogersVeraart.netted_corner
