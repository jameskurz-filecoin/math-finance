# Central Clearing Without Normality: Sharp Distribution-Free Thresholds in the Duffie-Zhu Model

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/duffie-zhu/) · [Arb verifiers](verify/)  
**Zenodo DOI:** [`10.5281/zenodo.25570849`](https://doi.org/10.5281/zenodo.25570849) · **SSRN:** [`7858401`](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7858401)

## Plain-English Summary

Moving a derivatives asset class onto a central counterparty (CCP) pools multilateral exposures within that class, but breaks bilateral netting across different asset classes. Duffie and Zhu (2011) derived the classic dealer-count cutoff for when clearing lowers expected counterparty risk, assuming every exposure follows a bell curve (Gaussian distribution).

This paper drops normality and computes the exact worst-case dealer thresholds across realistic single-peaked (symmetric unimodal) distributions, arbitrary symmetric distributions, unequal class sizes, and correlated exposures. Under equal-sized single-peaked exposures across $K \ge 2$ classes, central clearing is guaranteed to lower risk if and only if there are at least $9$ dealers for $K = 2$ and at least $4K$ dealers for every $K \ge 3$ (odd or even), only one dealer above the Gaussian rule for $K \ge 3$. Once class sizes diverge ($w \ge 3$), however, the robust cutoff shifts to a new square-root law $\lceil 1 + 2(K-1)/\sqrt{w}\rceil$, and positive correlation across dealers removes every finite distribution-free guarantee.

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| Equal-weight unimodal cutoff: $N \ge 9$ ($K=2$) and $N \ge 4K$ (all $K \ge 3$) | All nondegenerate symmetric unimodal laws (odd and even $K$) | Written proof + 140-bit Arb (`verify/verify_unimodal.py`) |
| Unrestricted symmetric cutoff: $N \ge 4K$ for odd $K \ge 3$; impossible for even $K$ | Finite symmetric laws (`SymLaw`) and general integrable laws | Lean 4 (`even_impossible`, `clearing_pl`, `clearing_dyadic`, conditional on Arb inequalities) + `verify/verify_arb.py` |
| Characteristic-function floors: $\phi \ge 0$ ($K \ge 4$) and $\phi \ge -0.2174$ ($K \ge 6$) | Symmetric laws with bounded negative Fourier tail | Lean 4 (`clearing_of_floor`, conditional on Arb inequalities) + `verify/verify_unimodal.py` |
| Unequal class sizes ($w \ge 3$): exact cutoff $\lceil 1 + 2(K-1)/\sqrt{w}\rceil$; two-counterparty iff $\sum_{j<K}\sqrt{|w_j/w_K|} \le 1/2$ | Symmetric unimodal laws, arbitrary $K \ge 2$ | Written proof + 140-bit Arb (`verify/verify_unequal_factor.py`) |
| Common-factor correlation separation (cross-class vs. within-dealer) | Equal-weight common-factor portfolios | Written proof + 140-bit Arb (`verify/verify_unequal_factor.py`) |

## Verbatim Lean 4 Signatures

All declarations in `lean/duffie-zhu/` depend strictly on `[propext, Classical.choice, Quot.sound]`. Note that `clearing_pl`, `clearing_dyadic`, and `clearing_of_floor` take their certificate inequalities as explicit hypotheses (checked externally in 140-bit Arb):

```lean
@DuffieZhu.even_impossible : ∀ {K M : ℕ},
  2 ≤ K →
    Even K → 1 ≤ M → DuffieZhu.G K M DuffieZhu.rad = -DuffieZhu.a DuffieZhu.rad M ∧ DuffieZhu.G K M DuffieZhu.rad < 0

DuffieZhu.uniform_sign : DuffieZhu.uniformGain 1 = -1163 / 199584 ∧ DuffieZhu.uniformGain 1 < 0

DuffieZhu.triangular_sign : DuffieZhu.uniformGain 2 = -514143048943631 / 29028944415744000 ∧ DuffieZhu.uniformGain 2 < 0

@DuffieZhu.clearing_pl : ∀ {K M : ℕ},
  3 ≤ K →
    4 * K - 1 ≤ M →
      ∀ {X : DuffieZhu.SymLaw},
        0 < DuffieZhu.a X 1 →
          (Odd K ∨ ∀ (t : ℝ), 0 ≤ DuffieZhu.phi X t) →
            ∀ {g₂ g₃ : ℝ → ℝ},
              DuffieZhu.Test g₂ →
                DuffieZhu.Test g₃ →
                  (∀ s > 0, 0 ≤ g₂ s) →
                    (∀ s > 0, 0 ≤ g₃ s) →
                      (∀ s ∈ Set.Ioo 0 (DuffieZhu.cap K),
                          0 < DuffieZhu.pK K s - DuffieZhu.cob 2 g₂ s - DuffieZhu.cob 3 g₃ s) →
                        0 < DuffieZhu.G K M X
```

## Reproducing Locally

```sh
(cd ../../lean/duffie-zhu && lake build && lake env lean DuffieZhu/Audit.lean)
python3 verify/verify_arb.py
python3 verify/verify_unimodal.py
python3 verify/verify_unequal_factor.py
```
