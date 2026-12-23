# Formalized Mathematical Finance in Lean 4

Research papers, machine-checked **Lean 4** proofs over Mathlib, and exact rational and interval verification scripts by **James Kurz** ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675), `james.kurz@gmail.com`).

This repository pairs self-contained manuscripts in clearing, systemic liquidity, and model-free option pricing with the Lean 4 libraries and exact checkers needed to reproduce every theorem. Across the three packages listed in [formalization.yaml](formalization.yaml), **1,377 theorems across 1,668 declarations** compile under Lean `v4.37.0` with zero `sorry`, zero `native_decide`, zero custom axioms, and `#print axioms` reporting strictly `[propext, Classical.choice, Quot.sound]`.

---

## Papers and Exhibits

| # | Paper | Headline Result | Scope & Verification | Links |
| :--- | :--- | :--- | :--- | :--- |
| **01** | **Central Clearing Without Normality: Sharp Distribution-Free Thresholds in the Duffie-Zhu Model** | Replaces the Gaussian assumption in Duffie and Zhu (2011) with exact distribution-free dealer cutoffs. For equal-sized single-peaked exposures across $K \ge 2$ asset classes, clearing lowers expected exposure for every distribution iff $N \ge 9$ ($K = 2$) or $N \ge 4K$ ($K \ge 3$, odd or even), just one dealer above the Gaussian rule. Adds the exact square-root cutoff $\lceil 1 + 2(K-1)/\sqrt{w}\rceil$ when the cleared class is $w \ge 3$ times larger, plus common-factor correlation limits. | 130 Lean 4 theorems for finite symmetric laws (`DuffieZhu`, upper reductions conditional on Arb inequalities) + 140-bit Arb verifiers (`verify_arb.py`, `verify_unimodal.py`, `verify_unequal_factor.py`) | [Folder](papers/01-duffie-zhu-clearing/) · [PDF](papers/01-duffie-zhu-clearing/paper.pdf) · [Lean](lean/duffie-zhu/) · [Zenodo](https://doi.org/10.5281/zenodo.25570849) · [SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7858401) |
| **02** | **Sharp Liquidity Commitments in Rogers-Veraart Networks: Exact Constants on the Full Recovery Square** | Generalizes Jackson and Pernoud (*RFS*, 2024)'s 50% liquidity bound at zero recovery to the exact three-phase constant $c^*(a, b)$ across the entire recovery square $[0, 1]^2$ for every solvent network of every size $n \ge 2$, with arbitrary outside assets and creditors. Two banks attain or approach the worst case at every point of the square. For $0 \le a < b < 1$, a single randomized rescue order bounds every individual bank's expected commitment by $c^*(a, b)\,r_i$. Also covers balanced two-order duality and bilateral netting ($c_{\mathrm{net}}(0, 1) = 1/3$). | End-to-end Lean 4 across all of $[0, 1]^2$ (**935 declarations, 761 theorems**, `OpenNetwork.isLUB_solvent_all`, `OpenNetwork.perBank_expectation_le`) + exact rational and 144-entry Bernstein verifiers | [Folder](papers/02-rogers-veraart-liquidity/) · [PDF](papers/02-rogers-veraart-liquidity/paper.pdf) · [Lean](lean/rogers-veraart/) · [Zenodo](https://doi.org/10.5281/zenodo.25570879) · [SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7858486) |
| **03** | **Sharp Comonotonicity Pricing Errors in Multi-Asset Martingale Optimal Transport** | Quantifies the exact option value lost when collapsing a $d$-asset model-free basket pricing problem to a single date-one risk factor (comonotone coupling), without requiring bounded asset prices. For any $d \ge 2$ assets on $\mathbb{R}$ with finite second moments, the error is at most $\frac{d-2}{d-1}\sum_{i<j}\tau_i\tau_j$ in observable forward volatilities $\tau_i$, with exact sharp constant $\frac{d-2}{d-1}$ ($0$ for $d=2$, $1/2$ for $d=3$, $2/3$ for $d=4$). On bounded intervals of length $R$, gives exact $R^2/8$ for three assets and quadratic bounds for general $d$. | End-to-end Lean 4 for finitely supported marginals (**603 declarations, 486 theorems**, `MOTComonotone.isLUB_gap_ratio`, `MOTComonotone.sharp_gap`) + 504 exact rational LPs | [Folder](papers/03-mot-comonotone-gap/) · [PDF](papers/03-mot-comonotone-gap/paper.pdf) · [Lean](lean/mot-comonotone/) · [Zenodo](https://doi.org/10.5281/zenodo.25570891) · [SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7858402) |

---

## Repository Layout

- `papers/`: Self-contained folders for each paper, holding the compiled PDF, single-file `pdflatex` LaTeX source, plain-English `README.md`, and the exact verification scripts cited in the manuscript.
- `lean/`: Standalone Lean 4 packages (`duffie-zhu/`, `rogers-veraart/`, `mot-comonotone/`) built against Lean `v4.37.0` and Mathlib `v4.37.0`.
- `formalization.yaml`: Machine-readable catalog mapping every headline theorem to its Lean module, exact declaration name, explicit hypotheses, verification scope, Zenodo DOI, and SSRN ID.
- `.github/workflows/verify.yml`: Automated CI workflow running comment-stripping source hygiene checks, full `lake build`, and `#print axioms` verification for every Lean package.

## Verifying Locally

Each Lean 4 package can be built and audited independently:

```sh
# Paper 01: Duffie-Zhu distribution-free clearing thresholds
(cd lean/duffie-zhu && lake build && lake env lean DuffieZhu/Audit.lean)

# Paper 02: Rogers-Veraart full-square liquidity commitments
(cd lean/rogers-veraart && lake build RogersVeraart RogersVeraart.Audit && lake env lean RogersVeraart/Audit.lean)

# Paper 03: Multi-asset martingale optimal transport comonotonicity errors
(cd lean/mot-comonotone && lake build MOTComonotone MOTComonotone.Audit && lake env lean MOTComonotone/Audit.lean)
```

Exact rational, linear-programming, and 140-bit Arb verification scripts live in each paper's `verify/` directory.

## About and Scope

This collection was developed by James Kurz with extensive AI assistance (large language models used for mathematical derivation, Lean 4 formalization, rational and interval certificate generation, independent adversarial checking, and manuscript editing). The author takes responsibility for the repository and manuscripts.

Different theorems carry different formalization boundaries, recorded explicitly in each paper's README and in [formalization.yaml](formalization.yaml):
- In **Paper 02 (`lean/rogers-veraart`)**, the balanced theorems, the unbalanced Phase I characterization, the per-bank expected commitment bound for $0 \le a < b < 1$, and the full-square classification $c_{\mathrm{sol}}(a, b) = c^*(a, b)$ for every $n \ge 2$ and every $(a, b) \in [0, 1]^2$ are proved end to end in Lean 4 directly from the Rogers-Veraart clearing operator, including a `ring`/`positivity` proof of the 144-entry Bernstein certificate. Small-recovery bilateral netting bounds outside the $(0, 1)$ corner are written proofs with exact Python checks.
- In **Paper 03 (`lean/mot-comonotone`)**, both the arbitrary-dimension scale-free theorem on $\mathbb{R}$ and the three-asset unit-interval theorem are proved end to end in Lean 4 for finitely supported marginals. Continuous-support extensions, unit-cube bounds for $d \ge 4$, and the three-path terminal-volatility constant $1/\sqrt{6}$ are written proofs backed by exact rational LP scripts.
- In **Paper 01 (`lean/duffie-zhu`)**, Lean 4 formalizes finite symmetric laws (`SymLaw`), including the even-$K$ impossibility theorem, exact rational refutations, and the Fourier reduction. The upper threshold theorems (`clearing_pl`, `clearing_dyadic`, `clearing_of_floor`) take the certificate inequalities as explicit hypotheses, and those inequalities are checked outside Lean with 140-bit Arb interval arithmetic in `verify/`. The symmetric unimodal, unequal-weight, and common-factor theorems are analytic proofs in the manuscript verified with 140-bit Arb scripts.

## License

Code, Lean 4 formalizations, and verification scripts are released under the **MIT License**. Manuscripts and documentation are released under **CC BY 4.0**. See [LICENSE](LICENSE).
