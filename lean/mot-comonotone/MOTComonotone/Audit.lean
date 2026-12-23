import MOTComonotone.MainTheorem
import MOTComonotone.GeneralD

/-!
# Axiom audit

Each `#print axioms` line must report a subset of `[propext, Classical.choice, Quot.sound]`.
The final command checks every declaration of the library, and fails the build otherwise. It also
counts the part of the library that does not involve `GeneralD.lean`.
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

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut thms : Nat := 0
  let mut decls : Nat := 0
  let mut newThms : Nat := 0
  let mut newDecls : Nat := 0
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`MOTComonotone).isPrefixOf name do continue
    for n in data.constNames do
      let some c := env.find? n | throwError "missing declaration {n}"
      if c matches ConstantInfo.axiomInfo _ then throwError "axiom declared: {n}"
      decls := decls + 1
      if c matches ConstantInfo.thmInfo _ then thms := thms + 1
      if name == `MOTComonotone.GeneralD then
        newDecls := newDecls + 1
        if c matches ConstantInfo.thmInfo _ then newThms := newThms + 1
      for a in ← liftCoreM (collectAxioms n) do
        unless allowed.contains a do throwError "{n} depends on {a}"
  if thms == 0 then throwError "no theorems found"
  logInfo m!"three-asset part: {decls - newDecls} declarations, {thms - newThms} theorems; {
    ""}general part: {newDecls} declarations, {newThms} theorems"
  logInfo m!"checked {decls} declarations, {thms} of them theorems: standard axioms only"
