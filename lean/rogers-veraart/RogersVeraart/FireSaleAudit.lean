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
import all RogersVeraart.FireSale
import all RogersVeraart.FireSaleBridge
import all PalomarFireSaleSolution
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Axiom audit of the fire-sale development

The first command fails the build if any declaration of the fire-sale files (including private and
auxiliary ones) depends on an axiom outside `propext`, `Classical.choice`, `Quot.sound`, or if one
of these declarations is itself an axiom. The modules are imported with `import all`, so that the
proofs are visible, also those of the interbank development that the fire-sale results use.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (root, minThms) in [(`RogersVeraart.FireSaleNetwork, 51), (`RogersVeraart.FireSaleBridge, 2),
      (`PalomarFireSale, 4)] do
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

#print axioms FireSaleNetwork.W_eff_le_W
#print axioms FireSaleNetwork.bddBelow_clearingCostsFS
#print axioms FireSaleNetwork.mark_nonneg
#print axioms FireSaleNetwork.mark_mono
#print axioms FireSaleNetwork.volume_nonneg
#print axioms FireSaleNetwork.volume_anti
#print axioms FireSaleNetwork.payment_mono
#print axioms FireSaleNetwork.PhiFS_mono
#print axioms FireSaleNetwork.PhiFS_lower
#print axioms FireSaleNetwork.payment_eq_debt
#print axioms FireSaleNetwork.price_eq_one
#print axioms FireSaleNetwork.PhiFS_top
#print axioms FireSaleNetwork.PhiFS_mem
#print axioms FireSaleNetwork.exists_fixed_below
#print axioms FireSaleNetwork.hedge_clears
#print axioms FireSaleNetwork.bailoutCostFS_le_hedge
#print axioms FireSaleNetwork.loss_covers
#print axioms FireSaleNetwork.firesale_decoupling_le
#print axioms FireSaleNetwork.gammaMax_spec
#print axioms FireSaleNetwork.exposed_nonneg
#print axioms FireSaleNetwork.exposed_covers
#print axioms FireSaleNetwork.firesale_decoupling_max
#print axioms FireSaleNetwork.clearingCostsFS_nonempty
#print axioms FireSaleNetwork.par_of_price_bound
#print axioms FireSaleNetwork.holding_le_volume
#print axioms FireSaleNetwork.cashOnly_cost
#print axioms FireSaleNetwork.pureAsset_S
#print axioms FireSaleNetwork.pureAsset_cost
#print axioms FireSaleNetwork.firesale_decoupling_sharp
#print axioms FireSaleNetwork.firstSafe_of_clears
#print axioms FireSaleNetwork.loop_debt
#print axioms FireSaleNetwork.loop_resources
#print axioms FireSaleNetwork.loop_price
#print axioms FireSaleNetwork.loop_fixed
#print axioms FireSaleNetwork.loop_default
#print axioms FireSaleNetwork.loop_both_default
#print axioms FireSaleNetwork.loop_debtor_pays
#print axioms FireSaleNetwork.loop_all_pay
#print axioms FireSaleNetwork.loop_clears
#print axioms FireSaleNetwork.loop_loss_le
#print axioms FireSaleNetwork.loop_clears_or
#print axioms FireSaleNetwork.single_nonneg
#print axioms FireSaleNetwork.loop_safe_one
#print axioms FireSaleNetwork.loop_of_safe_one
#print axioms FireSaleNetwork.loop_of_safe_zero
#print axioms FireSaleNetwork.kappa_spec
#print axioms FireSaleNetwork.le_iff_of_sub_eq
#print axioms FireSaleNetwork.kappa_pos_lt_iff
#print axioms FireSaleNetwork.firesale_order_independent_triage_penalty
#print axioms FireSaleNetwork.firesale_triage_penalty_half
#print axioms FireSaleNetwork.firesale_one_order_triage_penalty
#print axioms FireSaleBridge.firesale_decoupling_sharp
#print axioms FireSaleBridge.firesale_order_independent_triage_penalty

end RogersVeraart

#print axioms PalomarFireSale.firesale_decoupling_le
#print axioms PalomarFireSale.firesale_decoupling_max
#print axioms PalomarFireSale.firesale_decoupling_sharp
#print axioms PalomarFireSale.firesale_order_independent_triage_penalty
