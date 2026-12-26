# Formalized Mathematical Finance in Lean 4

Research papers, machine-checked **Lean 4** proofs over Mathlib, and exact verification scripts by **James Kurz** ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675), `james.kurz@gmail.com`).

This repository pairs four self-contained manuscripts in central clearing, systemic liquidity, fire-sale contagion, and model-free option pricing with the Lean 4 libraries and exact checkers needed to reproduce their results. Across the three Lean packages indexed in [formalization.yaml](formalization.yaml), **2,403 audited declarations across 61 `module` files** (including **43 standalone Palomar-packaged flagship theorems**) compile under Lean `v4.37.0` with `lake build --wfail` (zero warnings, zero errors), zero `sorry` outside the four intentional challenge stubs, zero `native_decide`, zero custom axioms, and `#print axioms` reporting strictly `[propext, Classical.choice, Quot.sound]`.

---

## Papers and Exhibits

| # | Paper | Headline Result | Formalization & Verification | Links |
| :--- | :--- | :--- | :--- | :--- |
| **01** | **Central Clearing Without Normality: Sharp Distribution-Free Thresholds in the Duffie-Zhu Model** *(v2)* | Replaces the Gaussian assumption in Duffie and Zhu (2011) with exact distribution-free dealer cutoffs. For equal-sized symmetric unimodal exposures across $K \ge 2$ classes, clearing lowers expected exposure for every law if and only if there are at least $9$ dealers ($K = 2$) or $4K$ dealers ($K \ge 3$, odd or even), just one dealer above the Gaussian rule. Adds the exact square-root rule $\lceil 1 + 2(K-1)/\sqrt{w}\rceil$ when the cleared class is $w \ge 3$ times larger, two-counterparty criteria, common-factor limits, and a calibration table for the U.S. Treasury clearing phases (cash Dec 31, 2026; repo June 30, 2027). | Unconditional Lean 4 on native Mathlib measures for unimodal equal-weight thresholds, two-counterparty weights, and across-dealer common-factor impossibility (**417 audited declarations, 20 Palomar theorems**; no external Arb needed for unimodal laws) + 140-bit Arb verifiers for general odd-$K$ and large-weight theorems | [Folder](papers/01-duffie-zhu-clearing/) · [PDF](papers/01-duffie-zhu-clearing/paper.pdf) · [Lean](lean/duffie-zhu/) · [Zenodo](https://doi.org/10.5281/zenodo.25570848) · [SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7858401) |
| **02** | **Sharp Liquidity Commitments in Rogers-Veraart Networks: Exact Constants on the Full Recovery Square** | Extends Jackson and Pernoud (*RFS*, 2024)'s 50% liquidity bound at zero recovery to the exact three-phase constant $c^*(a, b)$ across the entire recovery square $[0, 1]^2$ for every solvent network of every size $n \ge 2$, with arbitrary outside assets and outside creditors. Two banks attain or approach the worst case at every point of the square. For $0 \le a < b < 1$, a single randomized rescue order bounds every bank's expected commitment by $c^*(a, b)\,r_i$. Also covers balanced two-order duality and bilateral netting ($c_{\mathrm{net}}(0, 1) = 1/3$). | End-to-end Lean 4 across all of $[0, 1]^2$ (**1,024 audited declarations, 790 theorems, 7 Palomar theorems**, including a kernel-checked 144-entry Bernstein certificate) + exact rational verifiers | [Folder](papers/02-rogers-veraart-liquidity/) · [PDF](papers/02-rogers-veraart-liquidity/paper.pdf) · [Lean](lean/rogers-veraart/) · [Zenodo](https://doi.org/10.5281/zenodo.25570879) · [SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7858486) |
| **03** | **Exact Basket-Call Dimension Reduction and Sharp Comonotonicity Errors in Multi-Asset Martingale Optimal Transport** *(v2)* | Proves that for every dimension $d \ge 1$ and every single-strike basket call $(w \cdot Y - K)_+$ with nonnegative weights (plus ordered two-branch payoffs, separable terms, and signed weights after reflection), restricting date-one asset prices to a single comonotone factor incurs **zero pricing error**. This collapses an exponential $(m_x m_y)^d$ linear program into an exact $O(d^2 m_x m_y)$ LP (solving 20-asset baskets in 18.8 ms) with a sparse $O(d^2 m_x m_y)$-path optimizer. Pricing two strikes together, or pricing the quadratic cross-product $\sum_{i<j} y_i y_j$, already loses $1/8$ for three assets on $[0, 1]$ and at most $\frac{d-2}{d-1}\sum_{i<j}\tau_i\tau_j$ in observable forward volatilities (sharp for every $d \ge 2$). | End-to-end Lean 4 for finitely supported marginals (**740 audited declarations, 567 theorems, 12 Palomar theorems**) + exact rational and polynomial-LP verifier (`verify_basket_collapse.py`) + continuous first-moment and second-moment proofs in the manuscript | [Folder](papers/03-mot-comonotone-gap/) · [PDF](papers/03-mot-comonotone-gap/paper.pdf) · [Lean](lean/mot-comonotone/) · [Zenodo](https://doi.org/10.5281/zenodo.25570890) · [SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7858402) |
| **04** | **Joint Interbank and Fire-Sale Contagion: Exact Liquidity Decoupling and the Cost of Sequential Triage** | Combines Rogers-Veraart interbank clearing with multi-asset fire-sale liquidation under arbitrary monotone inverse demand curves (including jumps). For every fixed $n \ge 2$ and every discount vector $\gamma$, the sharp worst-case liquidity fraction of the cash shortfall is $\max(\max_k \gamma_k, c^*(a, b))$, and the gross-loss decoupling bound $\sum_k \gamma_k Q_k + c^*(a, b) W_{\mathrm{eff}}$ holds unconditionally. Shows further that timing matters under fire sales: committing funds jointly to two banks can beat both sequential rescue orders by an exact ratio $1/(1 - \kappa + \kappa^2)$ ($4/3$ at half recovery: $3/8$ vs. $1/2$), with a sharp two-bank cap of $3/2$ ($4/3$ when one bank needs nothing once the other pays) and ratios above $3/2$ for three banks ($839/499$). | End-to-end Lean 4 directly from the joint payment-price clearing operator (`RogersVeraart/FireSale.lean`: **51 named library theorems, 222 audited declarations, 4 Palomar theorems**) + exact rational verifier across 63,000 networks and calibrated stress scenarios (`verify_firesale.py`) | [Folder](papers/04-firesale-interbank-liquidity/) · [PDF](papers/04-firesale-interbank-liquidity/paper.pdf) · [Lean](lean/rogers-veraart/RogersVeraart/FireSale.lean) · [Zenodo](https://doi.org/10.5281/zenodo.25662294) |

---

## Repository Layout

- `papers/`: Self-contained folders for each paper, holding the compiled PDF, single-file `pdflatex`/`tectonic` LaTeX source, plain-English `README.md`, and the verification scripts cited in the manuscript.
- `lean/`: Three standalone Lean 4 packages (`duffie-zhu/`, `rogers-veraart/`, `mot-comonotone/`) pinned to Lean `v4.37.0` and Mathlib `v4.37.0`, each containing `module`-header sources, standalone Mathlib-only `Palomar*Challenge.lean` stubs, pure term-mode `Palomar*Solution.lean` wrappers, comparator configs, and v0.4 `formalization.yaml` files.
- `formalization.yaml`: Master catalog mapping headline theorems across all four papers to their Lean modules, declarations, explicit hypotheses, and verification scope.
- `.github/workflows/verify.yml`: Automated CI running module-header and comment-stripping hygiene checks, `lake build --wfail`, and `#print axioms` verification across all packages.
- `.github/workflows/palomar-preflight.yml`: Dispatch workflow running the official Palomar Registry sandboxed comparator preflight on all four formalization targets.

## Verifying Locally

Each Lean 4 package builds and audits independently with zero warnings:

```sh
# Paper 01: Duffie-Zhu unconditional continuous unimodal clearing thresholds
(cd lean/duffie-zhu && lake build --wfail && lake env lean Audit.lean)

# Paper 02 & Paper 04: Rogers-Veraart full-square liquidity & multi-asset fire-sale contagion
(cd lean/rogers-veraart && lake build --wfail && lake build --wfail RogersVeraart.FireSale PalomarFireSaleSolution RogersVeraart.FireSaleAudit && lake env lean RogersVeraart/Audit.lean && lake env lean RogersVeraart/FireSaleAudit.lean)

# Paper 03: Multi-asset MOT exact basket-call reduction and sharp comonotonicity errors
(cd lean/mot-comonotone && lake build --wfail && lake env lean MOTComonotone/Audit.lean)
```

Exact rational, linear-programming, and 140-bit Arb verification scripts live in each paper's `verify/` directory.

## About and Scope

This collection was developed by James Kurz with extensive AI assistance (large language models used for proof discovery, Lean 4 formalization, rational and interval certificate generation, independent adversarial auditing, and manuscript editing). The author takes responsibility for the repository and manuscripts.

Each paper states its exact formalization boundary explicitly in its README, manuscript Scope section, and [formalization.yaml](formalization.yaml):
- **Paper 01 (`lean/duffie-zhu`)** proves the equal-weight symmetric unimodal thresholds ($M \ge 4K - 1$ for $K \ge 3$, $M \ge 8$ for $K = 2$), the arbitrary-weight $M = 2$ criterion, and across-dealer common-factor impossibility unconditionally on native Mathlib measures with no external interval-arithmetic certificates. General non-unimodal odd-$K$ symmetric laws remain conditional on certificate hypotheses verified in 140-bit Arb, and the $w \ge 3$ large-class rule and 56-cell grid remain proved in the manuscript with 140-bit Arb scripts.
- **Paper 02 (`lean/rogers-veraart`)** proves all seven headline interbank theorems end to end directly from the Rogers-Veraart clearing operator, including the full-square classification $c_{\mathrm{sol}}(a, b) = c^*(a, b)$ for all $n \ge 2$ and $(a, b) \in [0, 1]^2$. Small-recovery bilateral netting bounds outside the $(0, 1)$ corner are proved in the manuscript with exact Python checks.
- **Paper 03 (`lean/mot-comonotone`)** proves the all-dimensions basket-call and two-branch zero-gap theorems, the two-kink and spread-call counterexamples, the arbitrary-dimension volatility bound $\frac{d-2}{d-1} S_\tau$, and the three-asset $1/8$ unit-interval theorem end to end for finitely supported marginals. Continuous extensions (first-moment basket calls and second-moment quadratic payoffs), the polynomial-time bit-complexity theorem, unit-cube bounds for $d \ge 4$, and the three-path constant $1/\sqrt{6}$ are proved in the manuscript with exact Python LP verifiers.
- **Paper 04 (`lean/rogers-veraart/RogersVeraart/FireSale.lean`)** proves both multi-asset fire-sale decoupling bounds, full-parameter sharpness for every $n \ge 2$, and the explicit two-bank reciprocal loop across all $(a, b) \in [0, 1] \times [0, 1)$ (ratio $1/(1 - \kappa + \kappa^2)$, hitting $4/3$ at half recovery) end to end from the joint payment-price clearing operator. The sharp two-bank upper cap of $3/2$ (and $4/3$ without outside-creditor deficits), three-bank ratios exceeding $3/2$, and calibrated central-bank stress scenarios are proved in the manuscript and checked in `verify/verify_firesale.py`.

## License

Code, Lean 4 formalizations, and verification scripts are released under the **MIT License** (see [LICENSE](LICENSE)). Manuscripts and documentation (`papers/**/*.tex`, `papers/**/*.pdf`, `README.md`) are released under **CC BY 4.0**.
