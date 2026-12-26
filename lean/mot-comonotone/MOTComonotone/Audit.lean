module

import all MOTComonotone.Defs
import all MOTComonotone.SharpMarket
import all MOTComonotone.ScalarLemma
import all MOTComonotone.Coupling
import all MOTComonotone.Kernel
import all MOTComonotone.TwoAssetReduction
import all MOTComonotone.MixtureBound
import all MOTComonotone.MainTheorem
import all MOTComonotone.GeneralD
import all MOTComonotone.BasketCallExact
import all MOTComonotone.Flagship
import all MOTComonotone
import all PalomarSolution
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
# Axiom audit of `MOTComonotone` and `PalomarSolution`

Each `#print axioms` line must report a subset of `[propext, Classical.choice, Quot.sound]`.
The final command checks every declaration of both libraries and fails the build otherwise.  The
modules are loaded with `import all`, so that proofs, and not only statements, are inspected.
-/

open MOTComonotone

#print axioms main_upper_bound
#print axioms main_upper_bound_three
#print axioms main_sharpness
#print axioms sharp_gap
#print axioms two_asset_reduction
#print axioms mixture_bound
#print axioms scalar_lemma
#print axioms extreme_reduction
#print axioms isGreatest_M
#print axioms sharp_unrestricted_optimum
#print axioms sharp_comonotone_optimum
#print axioms pair_shortcut_fails
#print axioms M_eq_layerMoment
#print axioms isGreatest_Mreal
#print axioms Mreal_eq_M
#print axioms Mreal_concave
#print axioms excess_nonneg
#print axioms excess_concave
#print axioms averaged_excess
#print axioms two_asset_reduction_real
#print axioms averaged_mixture
#print axioms exists_optimal_pair
#print axioms isGreatest_Vd
#print axioms isGreatest_VdUp
#print axioms general_gap_bounds
#print axioms general_gap_volatility
#print axioms star_market
#print axioms star_Stau
#print axioms starFree_card
#print axioms general_sharpness
#print axioms isLUB_gap_ratio
#print axioms MOTComonotone.scalar_swap
#print axioms MOTComonotone.Exchangeable.add_separable
#print axioms MOTComonotone.exchangeable_basketCall
#print axioms MOTComonotone.Exchangeable.uncross
#print axioms MOTComonotone.exists_comonotone_of_exchangeable
#print axioms MOTComonotone.basket_call_exact_comonotone
#print axioms MOTComonotone.basket_call_exact_comonotone_unit
#print axioms MOTComonotone.basket_call_separable_exact_comonotone
#print axioms MOTComonotone.two_branch_exact_comonotone
#print axioms MOTComonotone.two_branch_exact_comonotone_unit
#print axioms MOTComonotone.two_branch_optimum
#print axioms MOTComonotone.two_branch_sSup_eq
#print axioms MOTComonotone.basket_call_optimum
#print axioms MOTComonotone.basket_call_sSup_eq
#print axioms MOTComonotone.two_kink_gap
#print axioms MOTComonotone.spread_call_gap
#print axioms MOTComonotone.sharp_dichotomy
#print axioms MOTComonotone.three_asset_sharp_gap
#print axioms MOTComonotone.quadratic_gap
#print axioms MOTComonotone.volatility_gap_bound
#print axioms MOTComonotone.volatility_gap_sharp
#print axioms MOTComonotone.two_branch_gap_eq_zero
#print axioms MOTComonotone.basket_call_gap_eq_zero

-- the twelve statements of the challenge
#print axioms PalomarMOTComonotone.basket_call_exact_comonotone
#print axioms PalomarMOTComonotone.two_branch_exact_comonotone
#print axioms PalomarMOTComonotone.basket_call_separable_exact_comonotone
#print axioms PalomarMOTComonotone.two_branch_optimum
#print axioms PalomarMOTComonotone.basket_call_gap_eq_zero
#print axioms PalomarMOTComonotone.two_kink_gap
#print axioms PalomarMOTComonotone.spread_call_gap
#print axioms PalomarMOTComonotone.two_asset_exact_comonotone
#print axioms PalomarMOTComonotone.quadratic_gap
#print axioms PalomarMOTComonotone.three_asset_sharp_gap
#print axioms PalomarMOTComonotone.volatility_gap_bound
#print axioms PalomarMOTComonotone.volatility_gap_sharp

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let expected : List Name := [`MOTComonotone.Defs, `MOTComonotone.SharpMarket,
    `MOTComonotone.ScalarLemma, `MOTComonotone.Coupling, `MOTComonotone.Kernel,
    `MOTComonotone.TwoAssetReduction, `MOTComonotone.MixtureBound, `MOTComonotone.MainTheorem,
    `MOTComonotone.GeneralD, `MOTComonotone.BasketCallExact, `MOTComonotone.Flagship,
    `PalomarSolution]
  let mut seen : List Name := []
  let mut thms : Nat := 0
  let mut decls : Nat := 0
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`MOTComonotone).isPrefixOf name || name == `PalomarSolution do continue
    let mut t : Nat := 0
    for n in data.constNames do
      let some c := env.find? n | throwError "missing declaration {n}"
      if c matches ConstantInfo.axiomInfo _ then throwError "axiom declared: {n}"
      if c matches ConstantInfo.thmInfo _ then t := t + 1
      for a in ← liftCoreM (collectAxioms n) do
        unless allowed.contains a do throwError "{n} depends on {a}"
    if t > 0 then seen := name :: seen
    decls := decls + data.constNames.size
    thms := thms + t
    logInfo m!"{name}: {data.constNames.size} declarations, {t} theorems"
  for m in expected do
    unless seen.contains m do throwError "no theorems found in {m}"
  logInfo m!"checked {decls} declarations, {thms} of them theorems: standard axioms only"
