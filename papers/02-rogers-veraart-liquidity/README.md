# Sharp Liquidity Commitments in Rogers-Veraart Networks: Exact Constants on the Full Recovery Square

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/rogers-veraart/) · [Exact verifiers](verify/)  
**Zenodo DOI:** [`10.5281/zenodo.25570879`](https://doi.org/10.5281/zenodo.25570879) · **SSRN:** [`7858486`](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7858486)

## Plain-English Summary

When defaulting banks suffer liquidation losses, even a fully solvent banking system can get trapped in a self-fulfilling credit freeze if every bank waits for its debtors to pay. Under the Rogers-Veraart (2013) clearing model (recovery rate $a$ on outside assets and injected cash, recovery rate $b$ on interbank receipts), Jackson and Pernoud (*Review of Financial Studies*, 2024) showed that an upfront recoverable liquidity commitment of at most 50% of total debt breaks every freeze at zero recovery ($a = b = 0$).

This paper determines the exact sharp liquidity commitment across the **entire two-dimensional recovery square $[0, 1]^2$** for every network size $n \ge 2$, allowing arbitrary outside assets and outside creditors. Two banks attain or approach the worst case at every point of $[0, 1]^2$, tracing three exact regimes (balanced reciprocal pair, asymmetric interior optimum, and one-sided limit). For every $0 \le a < b < 1$, one explicit randomized rescue order also controls **each bank's individual expected commitment** at $c^*(a, b)\,r_i$. Every main theorem across the full square is formalized end to end in Lean 4 directly from the clearing operator.

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| Complete full-square classification $\sup B/S = c^*(a, b)$ | Every $n \ge 2$, every $(a, b) \in [0, 1]^2$, arbitrary solvent networks with outside assets and creditors | End-to-end Lean 4 (`OpenNetwork.bailoutCost_le_twoBankConst`, `OpenNetwork.isLUB_solvent_all`) |
| Per-bank expected liquidity bound $\mathbb{E}_T[s_i^*] \le c^*(a, b)\,r_i$ | Every reduced solvent network, $0 \le a < b < 1$, clipped rational Plackett-Luce clocks | End-to-end Lean 4 (`OpenNetwork.perBank_expectation_le`) + exact rational replay (`verify/verify_unbalanced.py`) |
| Exact balanced-constant survival boundary: $a = 0$ or $b(1+b)(b-a) \le 1-b$ | All solvent networks ($b < 1$) | End-to-end Lean 4 (`OpenNetwork.balanced_survives_iff`) |
| Balanced two-order guarantee $B_\pi + B_{\pi^{\mathrm{rev}}} \le W\frac{1-b^2}{1-b^2+ab}$ and exact $c(a, b)$ | Balanced networks, all $(a, b) \in [0, 1]^2$ | End-to-end Lean 4 (`reverse_pair_inequality`, `sharp_constant`) |
| Bilateral netting corner $c_{\mathrm{net}}(0, 1) = 1/3$ and strict improvement $\Delta > 0$ | Balanced bilaterally netted networks ($L_{ij}L_{ji} = 0$) | Lean 4 (`netted_corner`) + written proof and exact scripts (`verify/verify_independent.py`) |

## Verbatim Lean 4 Signatures

All 1,024 audited declarations (790 theorems across `RogersVeraart` and `PalomarRogersVeraart`) in `lean/rogers-veraart/` depend strictly on `[propext, Classical.choice, Quot.sound]`:

```lean
@RogersVeraart.OpenNetwork.perBank_expectation_le : ∀ {n : ℕ} (U : RogersVeraart.OpenNetwork n) {a b : ℝ},
  U.IsReduced →
    0 ≤ a →
      a < b →
        b < 1 →
          ∀ (i : Fin n),
            ∑ σ,
                RogersVeraart.OpenNetwork.plackettLuceWeight
                    (fun v => RogersVeraart.OpenNetwork.clippedRate a b (U.z v)) σ *
                  U.sStar a b σ i ≤
              RogersVeraart.OpenNetwork.twoBankConst a b * U.r i

@RogersVeraart.OpenNetwork.bailoutCost_le_twoBankConst : ∀ {n : ℕ} (U : RogersVeraart.OpenNetwork n) {a b : ℝ},
  0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → U.bailoutCost a b ≤ RogersVeraart.OpenNetwork.twoBankConst a b * U.S

@RogersVeraart.OpenNetwork.isLUB_solvent_all : ∀ {a b : ℝ},
  0 ≤ a →
    a ≤ 1 →
      0 ≤ b →
        b ≤ 1 →
          ∀ {n : ℕ},
            2 ≤ n → IsLUB {x | ∃ N, 0 < N.S ∧ x = N.bailoutCost a b / N.S} (RogersVeraart.OpenNetwork.twoBankConst a b)

@RogersVeraart.reverse_pair_inequality : ∀ {n : ℕ} {a b : ℝ} (N : RogersVeraart.Network n),
  0 ≤ a →
    a ≤ 1 →
      0 ≤ b →
        b < 1 →
          ∀ (σ : Equiv.Perm (Fin n)),
            N.orderCost a b σ + N.orderCost a b (RogersVeraart.revOrder σ) ≤ N.W * ((1 - b ^ 2) / (1 - b ^ 2 + a * b))
```

## Reproducing Locally

```sh
(cd ../../lean/rogers-veraart && lake build --wfail && lake env lean RogersVeraart/Audit.lean)
python3 verify/verify_unbalanced.py
python3 verify/verify_certificates.py
python3 verify/paper_checks.py
```
