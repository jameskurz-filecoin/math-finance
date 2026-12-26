module

public import RogersVeraart.FireSale

/-!
# Transfer lemmas for the standalone Palomar fire-sale statements

`PalomarFireSaleSolution.lean` has its own copy of the structure `FireSaleNetwork`. The repackaging
map between the copies is surjective. The lemmas below carry the theorems that quantify over
networks along any such surjective map `φ`.
-/

@[expose] public section

namespace RogersVeraart.FireSaleBridge

/-- `firesale_decoupling_sharp` along a surjective reparametrization of the networks. -/
theorem firesale_decoupling_sharp {n m : ℕ} {ι : Type*} (φ : ι → FireSaleNetwork n m)
    (hφ : φ.Surjective) (γ : Fin m → ℝ) (h0 : ∀ k, 0 ≤ γ k) (h1 : ∀ k, γ k ≤ 1) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    IsLUB {x : ℝ | ∃ i, (φ i).gamma = γ ∧ 0 < (φ i).S_FS ∧
      x = (φ i).bailoutCostFS a b / (φ i).S_FS}
      (max (FireSaleNetwork.gammaMax γ) (OpenNetwork.twoBankConst a b)) := by
  have h := FireSaleNetwork.firesale_decoupling_sharp γ h0 h1 ha0 ha1 hb0 hb1 hn hm
  simpa only [hφ.exists] using h

open FireSaleNetwork (kappa) in
/-- `firesale_order_independent_triage_penalty` along a surjective reparametrization of the
networks. -/
theorem firesale_order_independent_triage_penalty {ι : Type*} (φ : ι → FireSaleNetwork 2 1)
    (hφ : φ.Surjective) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∃ i, ((φ i).L = ![![0, 1], ![kappa a b, 0]] ∧ (φ i).e = 0 ∧ (φ i).d = 0 ∧
        (φ i).q = ![![1 - kappa a b], ![0]] ∧ (φ i).gamma = (fun _ => 1 - b) ∧
        ∀ x, 0 ≤ x → (φ i).price 0 x = max b (1 - (1 - b) / (1 - kappa a b) * x)) ∧
      (φ i).bailoutCostFS a b = (1 - b) * (1 - kappa a b + kappa a b ^ 2) ∧
      (φ i).B_seq a b 0 = 1 - b ∧ (φ i).B_seq a b 1 = 1 - b ∧
      (φ i).B_seq_opt a b = (1 + kappa a b * (1 - kappa a b) / (1 - kappa a b + kappa a b ^ 2)) *
        (φ i).bailoutCostFS a b ∧
      ((φ i).bailoutCostFS a b < (φ i).B_seq_opt a b ↔ 0 < a ∧ (a < 1 ∨ 0 < b)) :=
  hφ.exists.1 (FireSaleNetwork.firesale_order_independent_triage_penalty ha0 ha1 hb0 hb1)

end RogersVeraart.FireSaleBridge
