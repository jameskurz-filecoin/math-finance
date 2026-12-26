# Duffie–Zhu clearing thresholds in Lean

A dealer trades `K` classes with `M` other dealers and may clear one class. This package proves the exact dealer counts at which clearing lowers expected exposure for **every** symmetric unimodal law with finite mean.

| Classes | Exact condition on other dealers | Theorem |
| --- | --- | --- |
| `K ≥ 3` | `M ≥ 4K - 1` | `unimodal_threshold` |
| `K = 2` | `M ≥ 8` | `unimodal_threshold_two` |

These are "if and only if" statements about native Mathlib measures. They take no certificate, numerical bound or external computation as a hypothesis.

## Build

Lean and Mathlib v4.37.0.

```sh
lake build --wfail
lake build PalomarChallenge
```

The library has 395 theorems. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `admit`, custom `axiom` or `native_decide`, except for the deliberate stubs in `PalomarChallenge.lean`.

## What is proved without extra hypotheses

- **The unimodal class.** `IsUnimodalLaw` is the law of `U * Y` with `U` uniform on `[-1,1]` and `Y ≥ 0` independent with mean in `(0,∞)`. `density_isUnimodal` shows it contains every law with an even density that is nonincreasing on `(0,∞)` and has finite mean. `gaussian_isUnimodal` is an instance.
- **Characteristic functions.** `unimodal_cf` gives `E sinc(tY)`. `sinc_floor` gives `sinc ≥ -0.2174`, and `unimodal_cf_floor` passes it to every law in the class.
- **Fourier comparison.** `gain_fourier` holds for every symmetric law with finite mean, with the exact constant `π/2`.
- **Failure below the threshold.** The uniform law fails at `M = 4K - 2` for every `K ≥ 3` (`uniform_fails`) and at `(2, 7)` (`uniform_two_seven`).
- **Unequal weights.** Two counterparties suffice for every symmetric unimodal law exactly when `∑ √|w j / w₀| ≤ 1/2` (`two_counterparty_threshold`). Sufficiency holds for all symmetric laws. Every `M < 1 + 2 ∑ √|w j / w₀|` fails for some bounded unimodal law (`rare_scales_failure`).
- **Common factor across dealers.** One pair of bounded unit-variance unimodal laws fails at every `M ≥ 1` (`common_factor_impossibility`).

## What remains conditional or is not covered

- **General symmetric laws, upper bound.** `general_clearing_of_certificate` (odd `K`, or a nonnegative characteristic function) and `general_clearing_of_floor` still take the kernel certificate as a hypothesis. The paper checks those certificates with 140-bit Arb arithmetic outside Lean. The unimodal theorems do not use them.
- **Not formalized.** The formula for large cleared classes, the small-weight expansion, the 56-cell table, the within-pair common factor, and the triangular witness (the uniform law is used instead).

## How the unimodal proof works

The paper compares inverse-sinc coordinates and checks integrals numerically. The Lean proof uses a rational substitute.

1. `9 sinc x + 3 sinc² x ≤ 5 cos x + 7` for all real `x` (`sinc_curve`).
2. Hence `x² (1/(1 - sinc x) - 3/10)` is nondecreasing, which bounds `1 - sinc(l x)` by a concave rational function of `1 - sinc x` for every real `l ≥ 1` (`sinc_dilation`). Concavity passes the bound to mixtures (`unimodal_dilation`).
3. The layer density divided by `1 - 3/20 s²` is therefore nonincreasing (`density_weight`), so a kernel with one sign change is controlled by one integral (`crossing_compare`).
4. That integral is a rational combination of `β n = ∫₀¹ (1-x²)ⁿ`. The comparison for all `K ≥ 3` follows because `β n² (n + 4/5)` is nonincreasing (`beta_sq_antitone`).

`K = 4` also needs a bound for the oscillating tail (`TailLoss`). `K = 2` needs a sharper cubic curve and an exact tail estimate (`CubicCurve`, `TwoClasses`).

## Files

| File in `DuffieZhu` | Content |
| --- | --- |
| `Defs`, `Monotonicity`, `RademacherAndEven`, `GaussianRefutation`, `CoreReduction`, `Floor` | Original library for finite symmetric laws |
| `General` | Moments, Fourier comparison and the conditional reductions for general measures |
| `Unimodal`, `Khintchine` | The unimodal class, its characteristic function and the density criterion |
| `SincCurve`, `Stopped`, `UnconditionalCerts`, `TailLoss` | Sufficiency for `K ≥ 3` |
| `CubicCurve`, `ScaleValue`, `TwoClasses` | Sufficiency for `K = 2` |
| `UniformUpper`, `Sharpness` | Failure of the uniform law and the exact thresholds |
| `UnequalWeights`, `RareScales`, `CommonFactor` | Unequal weights and the common factor |
| `Audit` | One `#print axioms` per library theorem |

At the top level, `PalomarChallenge.lean` states 20 theorems using Mathlib only, `PalomarSolution.lean` proves them with explicit terms, `comparator_duffie_zhu.json` configures the comparison, and `Audit.lean` reports their axioms.
