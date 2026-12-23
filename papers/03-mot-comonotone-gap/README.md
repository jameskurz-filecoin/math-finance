# Sharp Comonotonicity Pricing Errors in Multi-Asset Martingale Optimal Transport

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/mot-comonotone/) · [Exact verifiers](verify/)  
**Zenodo DOI:** [`10.5281/zenodo.25570891`](https://doi.org/10.5281/zenodo.25570891) · **SSRN:** [`7858402`](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7858402)

## Plain-English Summary

Model-free pricing of a $d$-asset basket option via martingale optimal transport (MOT) produces a linear program whose state space grows exponentially in $d$. Restricting date-one asset prices to be comonotone (driven by a single risk factor) collapses that dimension from exponential to linear. Hiew, Lim, Pass, and Souza (2023) proved this reduction is exact for two assets under irreducibility, but fails qualitatively for three or more assets.

This paper pins down the exact worst-case pricing loss in every dimension $d \ge 2$ without imposing artificial price caps. For any $d$ assets on $\mathbb{R}$ with finite second moments and squared-basket cross-product payoff $\sum_{i<j} y_i y_j$, single-factor reduction lowers the robust upper price by at most $\frac{d-2}{d-1}\sum_{i<j}\tau_i\tau_j$, where $\tau_i = \sqrt{\mathrm{Var}(Y_i) - \mathrm{Var}(X_i)}$ is each asset's forward volatility (observable directly from quoted variance swaps). The constant $\frac{d-2}{d-1}$ is sharp in every dimension ($0$ for $d=2$, $1/2$ for $d=3$, $2/3$ for $d=4$). On bounded price intervals of length $R$, the sharp three-asset error is $R^2/8$, and the volatility bound beats $R^2/8$ whenever $R > \sqrt{12}\,\tau$.

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| Scale-free bound $0 \le G_d \le H_d \le \frac{d-2}{d-1}(W-B) \le \frac{d-2}{d-1}S_\tau \le \frac{d-2}{d-1}S_\sigma$ | All $d \ge 2$, unbounded marginals on $\mathbb{R}$ | End-to-end Lean 4 for finite supports (`general_gap_bounds`, `general_gap_volatility`); continuous extension in manuscript |
| Exact sharp constant $\sup G_d/S_\tau = \sup H_d/S_\tau = \frac{d-2}{d-1}$ (attained on $W-B$ by a $d$-path star market) | All $d \ge 2$ | End-to-end Lean 4 (`general_sharpness`, `isLUB_gap_ratio`) |
| Exact three-asset bounded-range error $D_3 = R^2/8$ (attained by a 4-path market) | Three assets on $[a, a+R]$ | End-to-end Lean 4 for finite supports (`main_upper_bound`, `main_upper_bound_three`, `sharp_gap`) |
| Quadratic unit-cube bounds $\lfloor d^2/8\rfloor/8 \le D_d \le E_d \le d(d-2)/24$ and 3-path terminal-volatility constant $1/\sqrt{6}$ | General $d \ge 4$ on $[0, 1]$ and 3-path markets | Written proof + exact rational LP verifier (`verify/verify_general_d.py`) |

## Verbatim Lean 4 Signatures

All 603 declarations (486 theorems) in `lean/mot-comonotone/` depend strictly on `[propext, Classical.choice, Quot.sound]`:

```lean
@MOTComonotone.general_gap_bounds : ∀ {d : ℕ},
  2 ≤ d →
    ∀ {μ ν : Fin d → ℝ →₀ ℝ} {π₀ : MOTComonotone.PathLaw d},
      MOTComonotone.IsRealMartingaleLaw μ ν π₀ →
        0 ≤ MOTComonotone.Gd μ ν ∧
          MOTComonotone.Gd μ ν ≤ MOTComonotone.Hd μ ν ∧
            MOTComonotone.Hd μ ν ≤ (↑d - 2) / (↑d - 1) * (MOTComonotone.Wsum μ ν - MOTComonotone.Bsum μ) ∧
              MOTComonotone.Wsum μ ν - MOTComonotone.Bsum μ ≤ MOTComonotone.Stau μ ν ∧
                MOTComonotone.Stau μ ν ≤ MOTComonotone.Ssigma ν

@MOTComonotone.isLUB_gap_ratio : ∀ {d : ℕ},
  2 ≤ d →
    IsLUB
        {r |
          ∃ μ ν,
            (∃ π, MOTComonotone.IsRealMartingaleLaw μ ν π) ∧
              0 < MOTComonotone.Stau μ ν ∧ r = MOTComonotone.Gd μ ν / MOTComonotone.Stau μ ν}
        ((↑d - 2) / (↑d - 1)) ∧
      IsLUB
        {r |
          ∃ μ ν,
            (∃ π, MOTComonotone.IsRealMartingaleLaw μ ν π) ∧
              0 < MOTComonotone.Stau μ ν ∧ r = MOTComonotone.Hd μ ν / MOTComonotone.Stau μ ν}
        ((↑d - 2) / (↑d - 1))

MOTComonotone.sharp_gap : IsGreatest
  {g | ∃ μ ν, (∃ π, MOTComonotone.IsMartingaleLaw μ ν π) ∧ g = MOTComonotone.V μ ν - MOTComonotone.Vup μ ν} (1 / 8)
```

## Reproducing Locally

```sh
(cd ../../lean/mot-comonotone && lake build MOTComonotone MOTComonotone.Audit && lake env lean MOTComonotone/Audit.lean)
python3 verify/verify.py
python3 verify/verify_general_d.py
```
