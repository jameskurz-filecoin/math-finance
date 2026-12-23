# Sharp comonotonicity errors in multi-asset martingale optimal transport: Lean 4 formalization

Lean 4.37.0 and Mathlib v4.37.0. Build with `~/.elan/bin/lake build`.

There is no `sorry`, no added axiom and no `native_decide`. The last command in `Audit.lean` checks every
declaration of the library and fails the build if one depends on anything except `propext`,
`Classical.choice` and `Quot.sound`.

The library has 603 declarations, 486 of them theorems. `GeneralD.lean` contributes 293 and 238.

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
