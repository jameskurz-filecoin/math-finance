# Sharp comonotonicity errors in multi-asset martingale optimal transport: Lean 4 formalization

Lean 4.37.0 and Mathlib v4.37.0. Build with `lake build --wfail`. Every file is a `module`.

The library and `PalomarSolution.lean` have no `sorry`, no added axiom and no `native_decide`. The last
command in `MOTComonotone/Audit.lean` checks every declaration of both and fails the build if one depends on
anything except `propext`, `Classical.choice` and `Quot.sound`. `PalomarChallenge.lean` states 12 theorems
with `sorry` by design and is not a default target.

The library has 669 declarations, 535 of them theorems. `PalomarSolution.lean` adds 71 and 32.

## Payoffs with one kink have no gap, for any number of assets (`BasketCallExact.lean`)

All laws are finitely supported on `ℝ`, with no bound on the supports, and `d` is arbitrary.

| Theorem | Content |
|---|---|
| `basket_call_exact_comonotone` | If `w ≥ 0`, every martingale law is dominated, for `(∑ wᵢ yᵢ - K)₊`, by a martingale law with the same `2d` marginals and a comonotone date-one law. |
| `two_branch_exact_comonotone` | The same for `max (∑ aᵢ yᵢ + c₀) (∑ bᵢ yᵢ + c₁)` with `a ≤ b`. |
| `basket_call_separable_exact_comonotone` | The same for a basket call plus any payoff `∑ fᵢ(yᵢ) + c₀`. |
| `..._unit` | The basket call and two-branch theorems inside the class `IsMartingaleLaw` of laws on `[0,1]`. |
| `two_branch_optimum`, `basket_call_optimum` | In a feasible market both optimal values are attained and equal. |
| `two_branch_sSup_eq`, `basket_call_sSup_eq` | The two suprema agree in every market. |
| `two_kink_gap` | For `(y₁+y₂+y₃-1)₊ + (y₁+y₂+y₃-2)₊` on the sharp market the optima are `1` and `7/8`. |
| `spread_call_gap` | For `(y₁+y₂-y₃-1)₊` and three fair coins (the same marginals at both dates) the optima are `1/2` and `0`. |
| `sharp_dichotomy` | On the sharp market all basket calls with `w ≥ 0` have equal optima, while two kinks and the quadratic payoff lose `1/8`. |

The proof is a primal exchange argument and uses no duality. For a one-kink payoff only the exercise
probability of a row and the first moments on the exercise event matter, asset by asset. So replacing two
rows `x, x'` by `x ⊓ x'` and `x ⊔ x'` splits into scalar problems (`scalar_swap`), which are solved by moving
mass between four measures. A payoff with this exchange property is called `Exchangeable`, and
`exists_comonotone_of_exchangeable` shows that it has no gap: maximizers of `E c(Y) + ε E(∑ Xᵢ)²` are
comonotone for every `ε > 0`.

## What is proved for `d ≥ 2` assets on `ℝ` (`GeneralD.lean`)

All laws are finitely supported. There is no bound on the supports. Write `W` for the sum of the optimal
pair values, `B` for the comonotone product sum at date one, `G = V - V↑`, `H = W - V↑` and `a = (d-2)/(d-1)`.

| Theorem | Content |
|---|---|
| `isGreatest_Mreal`, `Mreal_concave`, `excess_nonneg` | The maximal product moment `Mreal P Q` on `ℝ` is attained, jointly concave, and at least the product of the means. |
| `averaged_excess` | At one rank, the averages of the `d-1` available laws keep the fraction `1/(d-1)` of the excess of every pair. |
| `averaged_mixture` | Every family of comonotone pair models gives a comonotone `d`-asset martingale law with the same `2d` marginals. Its rows are the common quantile couplings of the averaged laws, and it loses at most `a (pair sum - B)`. |
| `general_gap_bounds` | `0 ≤ G ≤ H ≤ a (W - B)`, `W - B ≤ S_τ` and `S_τ ≤ S_σ`. |
| `general_gap_volatility` | `H ≤ a S_τ` and `H ≤ a S_σ`. |
| `star_market`, `star_Stau` | Exact values of the moving-leaf market for `h = 1/(d-1)`, `p = 1/2` and every scale `c ≥ 0`. |
| `general_sharpness` | In that market `G = H = a (W - B)`, an unrestricted optimizer has at most `d` paths, and `G / S_τ → a` as `c → ∞`. |
| `isLUB_gap_ratio` | `a` is the supremum of `G / S_τ` and of `H / S_τ`. |

Not formalized: sharpness of `a` for `H / S_σ`, attainment questions, the unit-range bounds for `d ≥ 4`,
the three-path theorem, and marginals without finite support.

## What is proved for three assets on `[0,1]`

| Theorem | Content |
|---|---|
| `main_upper_bound` | For all two-asset martingale laws `π₁₂, π₂₃, π₃₁` with matching marginals on `[0,1]` there is a comonotone date-one three-asset martingale law `ρ` with the same six marginals and `E₁₂[Y₁Y₂] + E₂₃[Y₂Y₃] + E₃₁[Y₃Y₁] - E_ρ[c(Y)] ≤ 1/8`. |
| `main_upper_bound_three` | The same bound for `E_π[c(Y)] - E_ρ[c(Y)]`, for every three-asset martingale law `π`. |
| `main_sharpness` | A market where an unrestricted law attains `1`, and the comonotone date-one optimum is attained and equals `7/8`. |
| `sharp_gap` | `1/8` is the greatest value of `V - V↑` over all feasible markets. |

All laws in this part are finitely supported on `[0,1]`. The only hypotheses of the upper bounds are that the
input laws are martingale laws with the stated marginals.

## Definitions (`Defs.lean`)

* A finitely supported measure on `α` is `α →₀ ℝ`, and `E π f` is the integral of `f`.
* `IsUnitLaw P`: probability law on `ℝ` supported in `[0,1]`.
* `PathLaw n`: measure on pairs `(X, Y)` of points of `Fin n → ℝ`.
* `IsMartingaleLaw μ ν π`: probability, values in `[0,1]`, marginals `X i ∼ μ i` and `Y i ∼ ν i`, and
  `E[Y | X] = X`. The last condition is stated without division; `IsMartingaleLaw.condMean` gives the
  usual form.
* `IsComonotone π`: the support of `X` is a coordinatewise chain.
* `payoff`, `pairValue`, `value`: `c(y)`, `E[Y₁Y₂]` and `E[c(Y)]`.
* `IsLayer`, `layerMoment`: discrete layer-cake integration. `M P Q` is in `Coupling.lean`.

## Files

| File | Paper | Main declarations |
|---|---|---|
| `Defs.lean` | Setup | definitions above, calculus of `E`, `IsMartingaleLaw.of_test` |
| `SharpMarket.lean` | Sections 6, 10 | `sharp_unrestricted_optimum`, `sharp_comonotone_optimum`, `sharp_comonotone_le` (dual certificate), `pair_shortcut_fails` |
| `ScalarLemma.lean` | Section 7 | `extreme_reduction`, `cyc_compl`, `caseI`, `boxed_bound`, `caseII`, `scalar_lemma` |
| `Coupling.lean` | Section 2 | `exists_chain_coupling`, `exists_isLayer`, `E_mul_eq_layerMoment`, `isGreatest_M`, `M_eq_layerMoment`, `chain_unique` |
| `Kernel.lean` | Sections 3, 4 | `kernel`, `disintegration`, `IsMartingaleLaw.kernel_mean` |
| `TwoAssetReduction.lean` | Section 3 | `exchange`, `uncross`, `exists_max_initial`, `two_asset_reduction` |
| `MixtureBound.lean` | Sections 4, 6 | `mix_at_rank`, `mixture_bound` |
| `MainTheorem.lean` | Theorem 1.2(a) | the four theorems above |
| `GeneralD.lean` | Theorem 1.1, Sections 2 to 5 | the theorems for `d` assets above |
| `BasketCallExact.lean` | new | the one-kink theorems and the two counterexamples above |
| `Flagship.lean` | | the headline results in terms of `freeValues`, `comonotoneValues` and `gap` |
| `Audit.lean` | | axiom checks |

`Coupling.lean` and `Kernel.lean` are shared support files.

## Where the proof differs from the paper

* Uniform variables and quantile functions are replaced by finite couplings supported on chains.
* On `[0,1]` the maximal product moment is a finite sum over a discrete law of thresholds. On `ℝ` it is a
  supremum over couplings, and its properties are carried over from `[0,1]` by an affine change of variables.
* The reduction to deterministic slots in the scalar lemma is an induction that shrinks the supports. The
  estimates in Case II are pointwise affine bounds on `min(t,c) - min(t,b)`.
* The rank intervals are the atoms of the chain coupling of the date-one marginals, matched to each pair law
  by `chain_unique`.

## Challenge and solution

`PalomarChallenge.lean` imports only Mathlib and states 12 theorems. `PalomarSolution.lean` proves them in term
mode by forwarding to the library. `comparator_mot_comonotone.json` is the configuration for

```
lake comparator --config comparator_mot_comonotone.json
```

which needs Linux with `bubblewrap`.
