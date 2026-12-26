# Joint Interbank and Fire-Sale Contagion: Exact Liquidity Decoupling and the Cost of Sequential Triage

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**DOI:** [10.5281/zenodo.25662295](https://doi.org/10.5281/zenodo.25662295) (Concept DOI: [10.5281/zenodo.25662294](https://doi.org/10.5281/zenodo.25662294))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/rogers-veraart/RogersVeraart/FireSale.lean) · [Exact verifier](verify/verify_firesale.py)

## Plain-English Summary

When a banking system faces a run, two contagion channels operate together: defaults on interbank loans (the Rogers-Veraart clearing model) and forced fire sales of shared illiquid securities (Cifuentes-Ferrucci-Shin price impact). How much emergency liquidity must a central bank commit upfront to guarantee that full payment at par is the unique clearing outcome?

This paper proves an exact decoupling law across arbitrary multi-asset monotone inverse demand curves (including discontinuous jumps). For every fixed network size $n \ge 2$, every recovery pair $(a, b) \in [0, 1]^2$, and every vector of maximum asset discounts $\gamma_1, \dots, \gamma_m \in [0, 1]$, the worst-case liquidity commitment as a share of total cash shortfall is exactly $\max(\max_k \gamma_k, c^*(a, b))$, where $c^*(a, b)$ is the sharp full-square interbank constant from Paper 02. The proof charges the price discount only on the part of each bank's debt that actually relies on illiquid holdings at par, avoiding double-counting surplus collateral.

Timing also matters once fire sales operate. At fixed prices, two-bank rescues cost the same sequentially or jointly. With fire sales, committing funds jointly to both banks simultaneously can beat **both** sequential rescue orders: on an explicit two-bank reciprocal loop across all $(a, b) \in [0, 1] \times [0, 1)$, both sequential orders cost $1 - b$ against $(1 - b)(1 - \kappa + \kappa^2)$ jointly where $\kappa = a / (1 - b(b - a))$, giving an exact $4/3$ ratio at half recovery ($1/2$ sequentially vs. $3/8$ jointly). The paper proves that $3/2$ is the sharp upper cap for the better sequential order across all two-bank networks ($4/3$ when one bank needs nothing once the other pays), and exhibits three-bank networks exceeding $3/2$ (up to $839/499 \approx 1.681$).

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| Gross-loss decoupling $B_{\mathrm{FS}} \le \sum_k \gamma_k Q_k + c^*(a, b) W_{\mathrm{eff}}$ | All $n \ge 1$, $m \ge 0$, arbitrary monotone impact curves | End-to-end Lean 4 (`PalomarFireSale.firesale_decoupling_le`) |
| Uniform cash-shortfall decoupling $B_{\mathrm{FS}} \le \max(\gamma_{\max}, c^*(a, b)) S_{\mathrm{FS}}$ | All $n \ge 1$, $m \ge 0$, arbitrary monotone impact curves | End-to-end Lean 4 (`PalomarFireSale.firesale_decoupling_max`) |
| Exact sharpness of $\max(\gamma_{\max}, c^*(a, b))$ | Every fixed $n \ge 2$, $m \ge 1$, $\gamma \in [0, 1]^m$, $(a, b) \in [0, 1]^2$ | End-to-end Lean 4 (`PalomarFireSale.firesale_decoupling_sharp`) |
| Order-independent sequential triage penalty $1 / (1 - \kappa + \kappa^2)$ ($4/3$ at $a = b = 1/2$) | Explicit two-bank loop across all $a \in [0, 1], b \in [0, 1)$ | End-to-end Lean 4 (`PalomarFireSale.firesale_order_independent_triage_penalty`) |
| Sharp two-bank cap of $3/2$ ($4/3$ without outside-creditor deficits) & three-bank ratio $839/499$ | General two-bank and three-/four-bank networks | Written proof (Proposition 1) + exact rational verifier (`verify/verify_firesale.py`, 63,000 draws) |

## Lean 4 Verification Summary

`RogersVeraart/FireSale.lean` builds on `RogersVeraart/FullSquare.lean` with **51 named library theorems** (**222 audited declarations** across library, bridge, and solution namespaces via `import all`), packaged as **4 standalone flagship theorems** in `PalomarFireSaleChallenge.lean` / `PalomarFireSaleSolution.lean` (`comparator_firesale.json`, `firesale/formalization.yaml`). Every file starts with `module`, compiles with `lake build --wfail` (0 errors, 0 warnings), and depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Reproducing Locally

```sh
(cd ../../lean/rogers-veraart && lake build --wfail RogersVeraart.FireSale PalomarFireSaleSolution RogersVeraart.FireSaleAudit && lake env lean RogersVeraart/FireSaleAudit.lean)
python3 -B -W error verify/verify_firesale.py
```
