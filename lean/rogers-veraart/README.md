# Sharp liquidity commitments in Rogers–Veraart clearing networks: Lean 4 formalization

Lean 4.37.0, Mathlib v4.37.0. Build with `lake build --wfail`. The default targets are the library
`RogersVeraart`, the pure term-mode `PalomarSolution` and `PalomarFireSaleSolution`, and the axiom
audits `RogersVeraart.Audit` and `RogersVeraart.FireSaleAudit`, which fail if any declaration uses an axiom other than `propext`, `Classical.choice`, `Quot.sound`.
All files use the Lean `module` system.

## Palomar statements

| File | Role |
|---|---|
| `PalomarChallenge.lean` | standalone Mathlib-only definitions and the seven flagship statements, with `sorry` stubs |
| `PalomarSolution.lean` | the same definitions and statements, proved with explicit terms |
| `RogersVeraart/PalomarBridge.lean` | transfer lemmas along the repackaging of the network structures |
| `comparator_rogers_veraart.json` | configuration for both comparators below |
| `scripts/KernelComparator.lean` | compares the compiled terms, traverses the axioms, replays the proofs in the kernel |

After `lake build PalomarChallenge PalomarSolution`:

    lake env lean --run scripts/KernelComparator.lean comparator_rogers_veraart.json
    lake comparator --config comparator_rogers_veraart.json

`lake comparator` is the judge bundled with Lean; it needs Linux for its sandbox. For it,
`definition_names` means *definition holes*, which the challenge has to leave as `sorry`. This
challenge has none, so that list is empty, and `lake comparator` compares every definition reachable
from the statements in full. The definitions are listed under `shared_definition_names`, which only
`scripts/KernelComparator.lean` reads.

## Model (`RogersVeraart/Defs.lean`)

| Paper | Lean |
|---|---|
| Balanced zero-diagonal network, `W > 0`; zero-debt banks allowed | `Network n` |
| `w_i`, `W`, `P`, `Q`, `μ` | `N.O`, `N.W`, `N.P`, `N.Q`, `N.mu` |
| Clearing map `Φ_s` (ties solvent, no outside assets except `s`) | `N.Phi a b s` |
| `s` clears | `N.IsClearing a b s`; same as "least fixed point is full" by `isClearing_iff_isLeast` |
| `B` | `N.bailoutCost a b`, an infimum over `N.clearingCosts a b` |
| `T_i`, `H`, `A`, `h`, `s*`, `B_π` | `N.res`, `N.H`, `N.A`, `N.h`, `N.sStar`, `N.orderCost` |
| `c(a,b)` | `cConst a b` |

An order is a permutation `σ` with `σ i` the *position* of bank `i`; `revOrder σ` reverses it.
`res` is padded to all banks; `res_submatrix` shows it is the inverse of the usual submatrix.

## Headline theorems (`RogersVeraart/Main.lean`)

| Theorem | Content |
|---|---|
| `clearing_order_equivalence` | `s* ≥ 0`, clears and is LP optimal for every order; every clearing `s ≥ 0` is feasible for some order LP |
| `record_formula` | `(1-b) E_T[score] → B_σ / W` over finite stationary paths |
| `reverse_pair_inequality` | `B_σ + B_σrev ≤ W (1-b²)/(1-b²+ab)` |
| `bailout_guarantee` | a clearing `s ≥ 0` with `∑ s ≤ c(a,b) W` exists |
| `sharp_constant` | exact maximum of `B/W` for all `a, b ∈ [0,1]`: `c(a,b)` if `b < 1`; `0` if `b = 1, a > 0`; `1/2` if `b = 1, a = 0` |
| `boundary_positive_recovery` | `b = 1, a > 0`: infimum `0`, not attained; `s = 0` does not clear |
| `boundary_zero_recovery` | `b = 1, a = 0`: least cost is `∑_SCC min w`, attained |
| `netted_lower_bound` | `B(C₃)/W = (1-b³)/(3(1-b³+ab²))` exactly, and `C₃` has no 2-cycle |
| `netted_corner` | worst netted ratio at `b = 1, a = 0` is exactly `1/3` |

## Solvent networks with outside assets and creditors (`RogersVeraart/Unbalanced.lean`)

`OpenNetwork n` has debts `L`, outside assets `e`, outside creditors `d`, and every bank is solvent when
all debts are paid. `S` is the total shortfall `∑ (c i - e i)⁺`. All names below are in
`RogersVeraart.OpenNetwork`.

| Theorem | Content |
|---|---|
| `reduce_clearing`, `reduce_isReduced`, `reduce_S` | reduction to zero surplus; `IsReduced.excessive` is `c P ≤ c` |
| `isLeast_orderCost`, `sStar_clearing`, `bailoutCost_eq_iInf` | order programs, and `B = min_σ B_σ` |
| `orderCost_eq`, `tendsto_orderCost` | `B_σ = ∑ k f`, a limit of expected record scores of the killed walk |
| `pair_le_of_ge` | `b ≤ a`: `B_σ + B_σrev ≤ S (1-b²)/(1-b²+ab)` |
| `pair_le_of_le` | `a ≤ b < 1`: `B_σ + B_σrev ≤ S max((1-b²)/(1-b²+ab), (2-a-ab)/2)` |
| `isGreatest_phaseOne`, `balanced_survives_iff` | the balanced constant is exact iff `a = 0` or `b(1+b)(b-a) ≤ 1-b` |
| `bailoutCost_two`, `isLUB_two_bank` | exact two-bank cost and the three-phase constant `twoBankConst` |
| `phaseTwoThree_bounds` | every size in phases II and III: `twoBankConst ≤ sup ≤ (2-a-ab)/4` |
| `isLUB_boundary` | `b = 1`: the supremum is `(1-a)/2`, for two banks and for every size |
| `toOpen_bailoutCost` | balanced networks are a special case |

## Full recovery square (`RogersVeraart/FullSquare.lean`)

Closes the entire recovery square `[0, 1]²` for every solvent network of every size `n ≥ 2` via the
unified clipped rational clock rate, finite Plackett-Luce permutation weights (no measure theory),
a two-level backward-path potential induction, and a 144-term Bernstein polynomial checked by `ring`
and `positivity`. All names below are in `RogersVeraart.OpenNetwork`.

| Theorem | Content |
|---|---|
| `clippedRate`, `plackettLuceWeight` | clipped rational clock rate `T(z)` with `Q = min(b(b-a), 1-b)` and exact permutation probability weights |
| `perBank_expectation_le` | `0 ≤ a < b < 1`: for every reduced solvent network and every bank `i`, `E_T[s*_i] ≤ twoBankConst a b * r_i` |
| `bailoutCost_le_twoBankConst` | every `(a, b) ∈ [0, 1]²` and every solvent network (with arbitrary surplus/outside positions): `B ≤ c*(a, b) S` |
| `isLUB_solvent_all`, `isLUB_ratios_all` | exact supremum `c_sol(a, b) = c*(a, b)` for every fixed `n ≥ 2` and over all sizes across all of `[0, 1]²` |

The audited build verifies **941 declarations (767 theorems)** of `RogersVeraart` using only
`propext`, `Classical.choice`, and `Quot.sound`.

## Fire sales (`RogersVeraart/FireSale.lean`)

`FireSaleNetwork n m` adds holdings `q` of `m` illiquid assets with monotone inverse demand and largest
discounts `gamma`. Defaulting banks sell everything. Clearing is a joint fixed point in payments and
prices. All names below are in `RogersVeraart.FireSaleNetwork`, with `κ = a / (1 - b (b - a))`.

| Theorem | Content |
|---|---|
| `firesale_decoupling_le` | `B_FS ≤ ∑ γ_k Q_k + c*(a, b) W_eff` |
| `firesale_decoupling_max` | `B_FS ≤ max(γ_max, c*(a, b)) S_FS` |
| `firesale_decoupling_sharp` | that constant is the exact supremum for every `n ≥ 2` and every fixed discount vector |
| `firesale_order_independent_triage_penalty` | a two-bank loop where both sequential orders cost `1 - b` and a joint rescue costs `(1 - b)(1 - κ + κ²)` |
| `firesale_triage_penalty_half` | the case `a = b = 1/2`: `1/2` in either order against `3/8` |
| `firesale_one_order_triage_penalty` | a loop with factor `1 + κ` for the order starting with bank 1 and no penalty for the other order |

A joint rescue that funds one bank only is also a sequential rescue starting with that bank
(`firstSafe_of_clears`). A penalty in both orders therefore needs a joint rescue that funds both banks.

The Palomar files are `PalomarFireSaleChallenge.lean`, `PalomarFireSaleSolution.lean`,
`RogersVeraart/FireSaleBridge.lean`, `RogersVeraart/FireSaleAudit.lean` and `comparator_firesale.json`:

    lake comparator --config comparator_firesale.json

## Supporting results

| File | Main declarations |
|---|---|
| `ClearingEquiv.lean` | `nonneg_of_super`, `isUnit_res`, `res_nonneg`, `isUnit_A`, `backward_step`, `sStar_nonneg`, `short_sStar_bounds`, `sStar_clearing`, `exists_least_fixed`, `exists_order_of_clearing` |
| `Faithfulness.lean` | `res_submatrix` |
| `RecordScore.lean` | `IsRecord`, `score`, `score_eq_recScore`, `score_add_score_rev_le` (pathwise bound, `a ≤ b`) |
| `RecordDuality.lean` | `pathE_one`, `pathE_shift`, `pathE_score`, `H_transpose_eq` (`Hᵀ = K(I-bK)⁻¹`), `dualF_eq`, `dualY_eq`, `dualY_nonneg`, `recU_rec`, `tendsto_val`, `isLeast_orderCost`, `orderCost_eq`, `record_sum_le_of_le`, `record_sum_le_of_ge`, `bailoutCost_eq_iInf` |
| `Boundary.lean` | `reach_back`, `boundary_fixed`, `boundary_spread`, `isLeast_boundary_zero`, `two_mul_compMin_le`, `three_mul_compMin_le` |
| `SharpnessAndBoundary.lean` | `K2`, `C3`, `isLeast_K2`, `isLeast_C3`, `K2_boundary_zero`, `C3_boundary_zero` |
| `PalomarBridge.lean` | transfer lemmas for the Palomar statements |
| `Audit.lean` | axiom check of every declaration, and `#print axioms` for the main ones |

## Where the Lean proof differs from the paper

* Resolvents come from a contraction and maximum-principle argument, not a Neumann series.
* No infinite paths or measure theory. The dual vector solves the score recursion exactly
  (`recU_rec`), and finite-horizon scores converge to it (`tendsto_val`).
* For `a > b` the stationary recurrence is applied to these limits (`record_sum_le_of_ge`), rather
  than at each finite horizon before letting `T → ∞`.

Not formalized: the rest of the section on netting in the paper (the constant `D(a,b)`, the tournament
construction, the small-parameter upper bound and the improvement `Δ`).
