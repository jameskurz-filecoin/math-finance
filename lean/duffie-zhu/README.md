# Duffie–Zhu thresholds in Lean

Run these commands from this directory with Lean and Mathlib v4.37.0.

```sh
~/.elan/bin/lake build
~/.elan/bin/lake env lean DuffieZhu/Audit.lean
```

## What this does and does not prove

The development has 130 theorems. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `admit`, custom `axiom` or `native_decide`.

- **Proved for finite symmetric laws (`SymLaw`):** monotonicity in the number of dealers, the fair-sign and even-K impossibility results, the even-K exclusion bound, exact rational refutations, and the Fourier reduction.
- **Proved conditionally:** the upper bounds. `clearing_pl`, `clearing_dyadic` and `clearing_of_floor` take a certificate and its inequalities as hypotheses. The certificates themselves are checked outside Lean with 140-bit Arb arithmetic.
- **Not covered:** the theorems for unimodal laws, unequal weights and common factors. No nondegenerate finite law is unimodal, so no `SymLaw` theorem applies to any nondegenerate unimodal law. Those proofs are analytic arguments in the manuscript.

## Conventions

Import `DuffieZhu` and open the `DuffieZhu` namespace. All moment and gain theorems use finite symmetric laws. The parameter `M` counts other dealers. The nondegeneracy condition is `0 < a X 1`.

## Declaration map

| File in DuffieZhu | Main declarations |
| --- | --- |
| Defs | `SymLaw` represents expectation by a finite normalized sum. `SymLaw.iid` iterates convolution. The model uses `a`, `G`, `phi`, `h`, `theta`. |
| Monotonicity | `leaveOne`, `moment_step`, `moment_antitone`, `gain_monotone`, `gain_nonpos`. |
| RademacherAndEven | `rad_recurrence`, `mass_binomial`, `rad_even_closed`, `even_impossible`, `odd_sharp`, `kernel_strict`, `even_kernel`, `sparse_expansion`, `sparse_sharp`. |
| GaussianRefutation | `gaussian_cutoff`, `lattice_gain`, `lattice_negative`, `uniform_sign`, `triangular_sign`. The law on −3 through 3 has weights (2,3,3,4,3,3,2)/20 and gain −302163729/128000000000 at (3,10). The two rational signs evaluate inclusion–exclusion sums. |
| CoreReduction | `angle`, `negative_removal`, `gain_cost`, `even_gain_nonpos`, `kernel_integral`, `density_valid`, `layer_fubini`, `gain_reduction`. The Fourier normalization `scale` is proved positive, which suffices for signs. |
| CoreReduction | `truncation`, `pl_positive`, `dyadic_summation`, `dyadic_positive`, `dyadic_pK`, `clearing_pl`, `clearing_dyadic`. The bounded primitive `U` equals the dyadic sum divided by its argument. Doubling removes half the density's integral, giving strictness without a limiting argument. |
| CoreReduction | `power_separation`, `log_separation`, `integer_distance`, `sine_separation`, `asymptotic_margins`, `sign_change`, `uniform_margin`, `Triangular.derivative`, `Triangular.crossing`, `Triangular.middle_bound`, `Triangular.uniform_negative`. |
| Floor | `clearing_of_floor`: a conditional bound for laws with characteristic function at least −c, for K ≥ 3. |
| Audit | One `#print axioms` per theorem. The permitted dependencies are `propext`, `Classical.choice`, and `Quot.sound`. |

## Scope of certification

The upper reductions take explicit certificate functions and inequalities. The resulting gain bounds cover odd K ≥ 3 and laws with nonnegative characteristic function for K ≥ 3. The density has positive integral, as required for strictness. Its normalization is √K times the density in the notes.

The lower comparison requires an integrable weighted derivative and a nonnegative tail weight. The final triangular estimate takes the transformed integral identity, weight conditions and scaled bounds as hypotheses. The continuous-law transformation and the external Arb checks are outside this development. No result imports Python output into Lean.
