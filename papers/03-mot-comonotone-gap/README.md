# Exact Basket-Call Dimension Reduction and Sharp Comonotonicity Errors in Multi-Asset Martingale Optimal Transport

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/mot-comonotone/) · [Exact verifiers](verify/)  
**Zenodo:** [`10.5281/zenodo.25661851`](https://doi.org/10.5281/zenodo.25661851) (v2; Concept DOI [`10.5281/zenodo.25570890`](https://doi.org/10.5281/zenodo.25570890)) · **SSRN:** [`7858402`](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7858402)

## Plain-English Summary

Model-free pricing of a $d$-asset option via two-date martingale optimal transport (MOT) leads to a linear program whose state space grows exponentially in $d$. Restricting the first-date asset vector to be comonotone (driven by a single risk factor) collapses that date-one state space from exponential to linear. Hiew, Lim, Pass, and Souza (2023/2026) proved that this single-factor reduction is exact for two assets under supermodular payoffs and showed that it can fail for three assets.

This paper settles both sides of the question across every dimension $d$. First (new in **v2**), for **every single-strike basket call** $(w \cdot Y - K)_+$ with nonnegative weights (and more generally any ordered two-branch affine maximum plus integrable single-asset terms, or arbitrary signed weights after reflecting negatively weighted assets), imposing single-factor comonotonicity at date one incurs **zero pricing error in every dimension $d \ge 1$**. Because only a single exercise probability per date-one row and scalar terminal sub-measures enter the proof, the entire $(m_x m_y)^d$ pricing program collapses to an **exact polynomial-size linear program with $O(d^2 m_x m_y)$ variables** and an explicit sparse optimizer with $O(d^2 m_x m_y)$ paths. In our benchmark verifier, 20-asset baskets solve to exact optimality in 18.8 ms.

Second, pricing two basket calls together, flipping a weight without reflecting, or pricing the quadratic payoff $\sum_{i<j} y_i y_j$ already breaks comonotone reduction at $d = 3$ (the two-call sum and quadratic payoff both lose $1/8$ on $[0, 1]^3$). For the quadratic payoff on $\mathbb{R}$ with finite second moments, the loss is at most $\frac{d-2}{d-1}\sum_{i<j}\tau_i\tau_j$ in observable forward volatilities $\tau_i = \sqrt{\mathrm{Var}(Y_i) - \mathrm{Var}(X_i)}$, and the coefficient $\frac{d-2}{d-1}$ is sharp for every $d \ge 2$.

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| Exact basket-call and two-branch reduction ($V_d = V_d^\uparrow$, zero gap) | All $d \ge 1$, weights $w \ge 0$ (arbitrary signs via reflection), finite first moments | End-to-end Lean 4 for finite supports on $\mathbb{R}$ (`PalomarMOTComonotone.basket_call_exact_comonotone`, `two_branch_exact_comonotone`, `basket_call_gap_eq_zero`); Borel first-moment extension in manuscript |
| Exact polynomial-time LP ($O(d^2 m_x m_y)$ variables) and sparse $O(d^2 m_x m_y)$-path optimizer | All $d \ge 1$, finitely supported marginals | Written proof (Theorem 4.1, Corollary 4.2) + exact LP verifier (`verify/verify_basket_collapse.py`: 32 binding markets agree to $2.84 \times 10^{-14}$; 20-asset median 18.8 ms) |
| Failure with two kinks ($1$ vs. $7/8$, gap $1/8$) and mixed-sign spread ($1/2$ vs. $0$) | $d = 3$ explicit markets | End-to-end Lean 4 (`PalomarMOTComonotone.two_kink_gap`, `spread_call_gap`) |
| Scale-free quadratic volatility bound $0 \le G_d \le H_d \le \frac{d-2}{d-1}S_\tau$ and sharp constant $\frac{d-2}{d-1}$ | All $d \ge 2$, unbounded marginals on $\mathbb{R}$ | End-to-end Lean 4 for finite supports (`volatility_gap_bound`, `volatility_gap_sharp`); continuous extension in manuscript |
| Sharp three-asset bounded-range error $D_3 = R^2/8$ and general $d \ge 4$ unit-cube bounds | Three assets on $[a, a+R]$ and $d \ge 4$ on $[0, 1]$ | End-to-end Lean 4 for $d = 3$ (`three_asset_sharp_gap`); written proof + `verify/verify_general_d.py` for $d \ge 4$ and 3-path $1/\sqrt{6}$ |

## Lean 4 Verification Summary

All **740 audited declarations (567 theorems)** across 15 `module` files in `lean/mot-comonotone/` (including **12 standalone flagship theorems** in `PalomarChallenge.lean` / `PalomarSolution.lean`) compile with `lake build --wfail` (0 errors, 0 warnings) and depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Reproducing Locally

```sh
(cd ../../lean/mot-comonotone && lake build --wfail && lake env lean MOTComonotone/Audit.lean)
python3 -B -W error verify/verify_basket_collapse.py
python3 -B verify/verify.py
python3 -B verify/verify_general_d.py
```
