module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
import RogersVeraart.FireSale
import RogersVeraart.FireSaleBridge

/-!
# Fire Sales and Rescue Orders in Rogers-Veraart Clearing Networks: Palomar Solution

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves the four statements of `PalomarFireSaleChallenge.lean` from `RogersVeraart.FireSale` with
explicit terms. The definitions and statements repeat the challenge verbatim. The structure is
repackaged field for field, and the statements that quantify over networks go through the transfer
lemmas of `RogersVeraart.FireSaleBridge`.
-/

@[expose] public section

namespace PalomarFireSale

open Finset

/-! ### Constants -/

/-- The balanced two-bank constant. -/
noncomputable def cConst (a b : ℝ) : ℝ := (1 - b ^ 2) / (2 * (1 - b ^ 2 + a * b))

/-- The sharp three-phase constant for interbank contagion at fixed prices. -/
noncomputable def twoBankConst (a b : ℝ) : ℝ :=
  if b * (1 + b) * (b - a) ≤ 1 - b then cConst a b
  else if (1 - b - b * (b - a)) * (1 - a * b) ^ 2 ≤ b ^ 2 * (b - a) * (1 - a) ^ 2 then
    (1 - a) * (1 - a * b) / (2 - a - a * b)
  else (1 - b) ^ 2 * (1 + b) / (√(1 - b - b * (b - a)) + b * √(b - a)) ^ 2

/-- The largest discount, equal to zero when there are no assets. -/
noncomputable def gammaMax {m : ℕ} (γ : Fin m → ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ ∀ k, γ k ≤ t}

/-- The rate at which an injection into one defaulting bank replaces an injection into the other,
when two defaulting banks owe each other everything. -/
noncomputable def kappa (a b : ℝ) : ℝ := a / (1 - b * (b - a))

/-! ### Networks with illiquid holdings -/

/-- `n` banks and `m` illiquid assets. Every bank is solvent when all debts are paid and all
prices are at par. -/
structure FireSaleNetwork (n m : ℕ) where
  /-- `L i j` is the nominal debt from `i` to `j`. -/
  L : Fin n → Fin n → ℝ
  /-- Cash. -/
  e : Fin n → ℝ
  /-- Debts to outside creditors. -/
  d : Fin n → ℝ
  /-- `q i k` is the holding of asset `k` at bank `i`, valued at par. -/
  q : Fin n → Fin m → ℝ
  /-- The largest possible discount of each asset. -/
  gamma : Fin m → ℝ
  /-- `price k x` is the price of asset `k` when the volume `x` is sold. -/
  price : Fin m → ℝ → ℝ
  nonneg : ∀ i j, 0 ≤ L i j
  e_nonneg : ∀ i, 0 ≤ e i
  d_nonneg : ∀ i, 0 ≤ d i
  diag : ∀ i, L i i = 0
  q_nonneg : ∀ i k, 0 ≤ q i k
  gamma_nonneg : ∀ k, 0 ≤ gamma k
  gamma_le_one : ∀ k, gamma k ≤ 1
  price_lower : ∀ k x, 1 - gamma k ≤ price k x
  price_upper : ∀ k x, price k x ≤ 1
  price_zero : ∀ k, price k 0 = 1
  price_anti : ∀ k (x y : ℝ), 0 ≤ x → x ≤ y → price k y ≤ price k x
  solvent : ∀ i, ∑ j, L i j + d i ≤ e i + ∑ k, q i k + ∑ j, L j i

namespace FireSaleNetwork

variable {n m : ℕ} (F : FireSaleNetwork n m)

/-- Total debt of a bank. -/
def c (i : Fin n) : ℝ := ∑ j, F.L i j + F.d i

/-- Total holdings of an asset. -/
def Q (k : Fin m) : ℝ := ∑ i, F.q i k

/-- Cash shortfall, before counting any illiquid asset. -/
noncomputable def S_FS : ℝ := ∑ i, max (F.c i - F.e i) 0

/-- Shortfall that remains after counting all illiquid assets at par. -/
noncomputable def W_eff : ℝ := ∑ i, max (F.c i - (F.e i + ∑ k, F.q i k)) 0

/-- Interbank funds received under payments `p`. -/
noncomputable def inflow (p : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, F.L j i / F.c j * p j

/-- Value of the holdings at prices `pr`. -/
noncomputable def mark (pr : Fin m → ℝ) (i : Fin n) : ℝ := ∑ k, pr k * F.q i k

/-- All funds of a bank with injections `s`, payments `p` and prices `pr`. -/
noncomputable def resources (s p : Fin n → ℝ) (pr : Fin m → ℝ) (i : Fin n) : ℝ :=
  F.e i + F.mark pr i + s i + F.inflow p i

/-- Volume of asset `k` sold: defaulting banks sell everything, solvent banks nothing. -/
noncomputable def volume (s p : Fin n → ℝ) (pr : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ i, if F.c i ≤ F.resources s p pr i then 0 else F.q i k

/-- The payment update. -/
noncomputable def PhiFS_p (a b : ℝ) (s p : Fin n → ℝ) (pr : Fin m → ℝ) (i : Fin n) : ℝ :=
  if F.c i ≤ F.resources s p pr i then F.c i
  else a * (F.e i + F.mark pr i + s i) + b * F.inflow p i

/-- The price update. -/
noncomputable def PhiFS_pr (s p : Fin n → ℝ) (pr : Fin m → ℝ) (k : Fin m) : ℝ :=
  F.price k (F.volume s p pr k)

/-- `s` clears: full payment at par prices is the only fixed point in the payment-price box. -/
def IsClearingFS (a b : ℝ) (s : Fin n → ℝ) : Prop :=
  ∀ (p : Fin n → ℝ) (pr : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∀ i, p i ≤ F.c i) →
    (∀ k, 1 - F.gamma k ≤ pr k) → (∀ k, pr k ≤ 1) →
    F.PhiFS_p a b s p pr = p → F.PhiFS_pr s p pr = pr → p = F.c ∧ pr = 1

/-- The infimum of the total costs of the nonnegative clearing bailouts. -/
noncomputable def bailoutCostFS (a b : ℝ) : ℝ :=
  sInf {t | ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ F.IsClearingFS a b s ∧ ∑ i, s i = t}

/-! ### Sequential rescues of two banks -/

/-- With the injection `t` to bank `i` and nothing to the other bank, bank `i` pays in full at
every fixed point. -/
def FirstSafe (G : FireSaleNetwork 2 m) (a b : ℝ) (i : Fin 2) (t : ℝ) : Prop :=
  ∀ (p : Fin 2 → ℝ) (pr : Fin m → ℝ), (∀ j, 0 ≤ p j) → (∀ j, p j ≤ G.c j) →
    (∀ k, 1 - G.gamma k ≤ pr k) → (∀ k, pr k ≤ 1) →
    G.PhiFS_p a b (Pi.single i t) p pr = p → G.PhiFS_pr (Pi.single i t) p pr = pr →
    p i = G.c i

/-- The least cost of a rescue that first makes bank `i` safe on its own and then funds the other
bank, so that the network clears. The first injection stays on the books. -/
noncomputable def B_seq (G : FireSaleNetwork 2 m) (a b : ℝ) (i : Fin 2) : ℝ :=
  sInf {t | ∃ s : Fin 2 → ℝ, (∀ j, 0 ≤ s j) ∧ G.FirstSafe a b i (s i) ∧
    G.IsClearingFS a b s ∧ ∑ j, s j = t}

/-- The least cost of a sequential rescue over both orders. -/
noncomputable def B_seq_opt (G : FireSaleNetwork 2 m) (a b : ℝ) : ℝ :=
  min (G.B_seq a b 0) (G.B_seq a b 1)

end FireSaleNetwork

/-! ### Flagship theorems -/

/-- The cost of clearing is at most the worst fire-sale loss of all holdings plus the sharp
interbank cost with every asset at par. -/
theorem firesale_decoupling_le {n m : ℕ} (F : FireSaleNetwork n m) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    F.bailoutCostFS a b ≤ ∑ k, F.gamma k * F.Q k + twoBankConst a b * F.W_eff :=
  RogersVeraart.FireSaleNetwork.firesale_decoupling_le
    ⟨F.L, F.e, F.d, F.q, F.gamma, F.price, F.nonneg, F.e_nonneg, F.d_nonneg, F.diag, F.q_nonneg,
    F.gamma_nonneg, F.gamma_le_one, F.price_lower, F.price_upper, F.price_zero, F.price_anti,
    F.solvent⟩
    ha0 ha1 hb0 hb1

/-- The cost of clearing is at most the cash shortfall times the larger of the two constants. -/
theorem firesale_decoupling_max {n m : ℕ} (F : FireSaleNetwork n m) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    F.bailoutCostFS a b ≤ max (gammaMax F.gamma) (twoBankConst a b) * F.S_FS :=
  RogersVeraart.FireSaleNetwork.firesale_decoupling_max
    ⟨F.L, F.e, F.d, F.q, F.gamma, F.price, F.nonneg, F.e_nonneg, F.d_nonneg, F.diag, F.q_nonneg,
    F.gamma_nonneg, F.gamma_le_one, F.price_lower, F.price_upper, F.price_zero, F.price_anti,
    F.solvent⟩
    ha0 ha1 hb0 hb1

/-- For every size `n ≥ 2` and every fixed vector of discounts of at least one asset, the constant
of `firesale_decoupling_max` is the exact supremum of `B / S`. -/
theorem firesale_decoupling_sharp {n m : ℕ} (γ : Fin m → ℝ) (h0 : ∀ k, 0 ≤ γ k)
    (h1 : ∀ k, γ k ≤ 1) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hn : 2 ≤ n) (hm : 1 ≤ m) :
    IsLUB {x : ℝ | ∃ F : FireSaleNetwork n m, F.gamma = γ ∧ 0 < F.S_FS ∧
      x = F.bailoutCostFS a b / F.S_FS} (max (gammaMax γ) (twoBankConst a b)) :=
  RogersVeraart.FireSaleBridge.firesale_decoupling_sharp
    (fun F : FireSaleNetwork n m =>
      ⟨F.L, F.e, F.d, F.q, F.gamma, F.price, F.nonneg, F.e_nonneg, F.d_nonneg, F.diag, F.q_nonneg,
      F.gamma_nonneg, F.gamma_le_one, F.price_lower, F.price_upper, F.price_zero, F.price_anti,
      F.solvent⟩)
    (fun F => ⟨
      ⟨F.L, F.e, F.d, F.q, F.gamma, F.price, F.nonneg, F.e_nonneg, F.d_nonneg, F.diag, F.q_nonneg,
      F.gamma_nonneg, F.gamma_le_one, F.price_lower, F.price_upper, F.price_zero, F.price_anti,
      F.solvent⟩,
      rfl⟩)
    γ h0 h1 ha0 ha1 hb0 hb1 hn hm

/-- Order-independent triage penalty, with `κ = kappa a b`. Bank 0 owes `1` to bank 1, bank 1 owes
`κ` to bank 0, and bank 0 holds `1 - κ` units of an asset whose price falls linearly to `b`. A joint
rescue costs `(1 - b) * (1 - κ + κ ^ 2)`. A sequential rescue costs `1 - b` in either order. The
penalty is strict except at `a = 0` and at `(a, b) = (1, 0)`. -/
theorem firesale_order_independent_triage_penalty {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∃ G : FireSaleNetwork 2 1,
      (G.L = ![![0, 1], ![kappa a b, 0]] ∧ G.e = 0 ∧ G.d = 0 ∧ G.q = ![![1 - kappa a b], ![0]] ∧
        G.gamma = (fun _ => 1 - b) ∧
        ∀ x, 0 ≤ x → G.price 0 x = max b (1 - (1 - b) / (1 - kappa a b) * x)) ∧
      G.bailoutCostFS a b = (1 - b) * (1 - kappa a b + kappa a b ^ 2) ∧
      G.B_seq a b 0 = 1 - b ∧ G.B_seq a b 1 = 1 - b ∧
      G.B_seq_opt a b = (1 + kappa a b * (1 - kappa a b) / (1 - kappa a b + kappa a b ^ 2)) *
        G.bailoutCostFS a b ∧
      (G.bailoutCostFS a b < G.B_seq_opt a b ↔ 0 < a ∧ (a < 1 ∨ 0 < b)) :=
  RogersVeraart.FireSaleBridge.firesale_order_independent_triage_penalty
    (fun F : FireSaleNetwork 2 1 =>
      ⟨F.L, F.e, F.d, F.q, F.gamma, F.price, F.nonneg, F.e_nonneg, F.d_nonneg, F.diag, F.q_nonneg,
      F.gamma_nonneg, F.gamma_le_one, F.price_lower, F.price_upper, F.price_zero, F.price_anti,
      F.solvent⟩)
    (fun F => ⟨
      ⟨F.L, F.e, F.d, F.q, F.gamma, F.price, F.nonneg, F.e_nonneg, F.d_nonneg, F.diag, F.q_nonneg,
      F.gamma_nonneg, F.gamma_le_one, F.price_lower, F.price_upper, F.price_zero, F.price_anti,
      F.solvent⟩,
      rfl⟩)
    ha0 ha1 hb0 hb1

end PalomarFireSale
