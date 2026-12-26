# Central Clearing Without Normality: Sharp Distribution-Free Thresholds in the Duffie-Zhu Model

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/duffie-zhu/) · [Arb verifiers](verify/)  
**Zenodo:** [`10.5281/zenodo.25661750`](https://doi.org/10.5281/zenodo.25661750) (v2; Concept DOI [`10.5281/zenodo.25570848`](https://doi.org/10.5281/zenodo.25570848)) · **SSRN:** [`7858401`](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7858401)

## Plain-English Summary

Moving one derivatives or fixed-income asset class onto a central counterparty (CCP) pools multilateral exposures within that class, while giving up bilateral netting against uncleared classes. Duffie and Zhu (2011) found the classic dealer count at which clearing lowers expected counterparty exposure under Gaussian positions.

This paper drops normality and computes the exact distribution-free dealer cutoffs across symmetric unimodal (single-peaked) distributions, arbitrary symmetric laws, unequal class sizes, and common-factor correlation. For equal-sized symmetric unimodal exposures across $K \ge 2$ classes, clearing lowers expected exposure for every law if and only if there are at least $9$ dealers for $K = 2$ and at least $4K$ dealers for every $K \ge 3$ (odd or even), only one dealer above the Gaussian count for $K \ge 3$. When the cleared class is $w \ge 3$ times larger than each remaining class, the sharp unimodal count drops to $\lceil 1 + 2(K-1)/\sqrt{w}\rceil$ other dealers, and an across-dealer common factor eliminates every finite distribution-free guarantee. Section 5 includes an exact dealer-count table calibrated to equal and dominant cleared classes, relevant to the U.S. Treasury clearing mandate (cash compliance December 31, 2026; repo compliance June 30, 2027).

In **v2**, the equal-weight unimodal thresholds (Theorem 1), the arbitrary-weight two-counterparty criterion (Theorem 3(b)), and the across-dealer common-factor impossibility (Theorem 4(b)) are proved **unconditionally in Lean 4 on native Mathlib measures** with zero external interval-arithmetic certificates, using the elementary inequality $9\,\mathrm{sinc}(x) + 3\,\mathrm{sinc}^2(x) \le 5\cos(x) + 7$.

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| Equal-weight unimodal cutoff: $M \ge 8$ ($K=2$) and $M \ge 4K-1$ (all $K \ge 3$; $N = M+1$) | All nondegenerate symmetric unimodal Mathlib measures (odd and even $K$) | Unconditional Lean 4 (`PalomarDuffieZhu.unimodal_threshold`, `unimodal_threshold_two`) |
| Arbitrary-weight two-counterparty criterion: $M = 2$ helps all unimodal laws iff $\sum_{j<K}\sqrt{|w_j/w_K|} \le 1/2$ | Symmetric unimodal Mathlib measures, arbitrary weights | Unconditional Lean 4 (`PalomarDuffieZhu.two_counterparty_threshold`) |
| Common factor across dealers defeats every $M \ge 1$ | Symmetric unimodal factor laws on Mathlib measures | Unconditional Lean 4 (`PalomarDuffieZhu.common_factor_impossibility`) |
| Characteristic-function floor $\mathrm{sinc}(x) \ge -0.2174$, Fourier identity, and Gaussian unimodality | Native Mathlib `MeasureTheory.Measure ℝ` | Unconditional Lean 4 (`sinc_floor`, `unimodal_cf_floor`, `gain_fourier`, `gaussian_isUnimodal`) |
| Unrestricted symmetric cutoff: $M \ge 4K-1$ for odd $K \ge 3$; impossible for even $K$ | Finite and general symmetric laws | Lean 4 (`even_impossible`, `general_clearing_of_certificate` conditional on Arb) + `verify/verify_arb.py` |
| Unequal class sizes ($w \ge 3$): exact cutoff $\lceil 1 + 2(K-1)/\sqrt{w}\rceil$ and 56-cell table | Symmetric unimodal laws, arbitrary $K \ge 2$ | Written proof + 140-bit Arb (`verify/verify_unimodal.py`, `verify/verify_unequal_factor.py`) |

## Lean 4 Verification Summary

All **417 audited declarations** (395 library declarations plus 22 Palomar solution declarations across 26 `module` files, including **20 standalone flagship theorems** in `PalomarChallenge.lean` / `PalomarSolution.lean`) compile with `lake build --wfail` (0 errors, 0 warnings) and depend strictly on `[propext, Classical.choice, Quot.sound]`:

- `PalomarDuffieZhu.unimodal_threshold` (`DuffieZhu/Sharpness.lean`): for $K \ge 3$, clearing helps every symmetric unimodal law iff $M \ge 4K - 1$.
- `PalomarDuffieZhu.unimodal_threshold_two` (`DuffieZhu/Sharpness.lean`): for $K = 2$, clearing helps every symmetric unimodal law iff $M \ge 8$.
- `PalomarDuffieZhu.two_counterparty_threshold` (`DuffieZhu/UnequalWeights.lean`, `RareScales.lean`): exact $M = 2$ criterion $\sum \sqrt{|w_j/w_0|} \le 1/2$.
- `PalomarDuffieZhu.common_factor_impossibility` (`DuffieZhu/CommonFactor.lean`): across-dealer common factor defeats every $M \ge 1$.
- `PalomarDuffieZhu.density_isUnimodal`, `gaussian_isUnimodal` (`DuffieZhu/Khintchine.lean`): every finite-mean even decreasing density (including every nondegenerate centered Gaussian) belongs to the formal unimodal class.

## Reproducing Locally

```sh
(cd ../../lean/duffie-zhu && lake build --wfail && lake env lean Audit.lean)
python3 -B verify/verify_arb.py
python3 -B verify/verify_unimodal.py
python3 -B verify/verify_unequal_factor.py
```
