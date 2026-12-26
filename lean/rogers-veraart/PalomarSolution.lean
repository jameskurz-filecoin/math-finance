module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import RogersVeraart
import RogersVeraart.PalomarBridge

/-!
# Sharp Liquidity Commitments in Rogers-Veraart Clearing Networks: Palomar Solution

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves the seven statements of `PalomarChallenge.lean` from `RogersVeraart` with explicit terms. The
definitions and statements repeat the challenge verbatim. The structures are repackaged field for
field, and the statements that quantify over all networks go through the transfer lemmas of
`RogersVeraart.PalomarBridge`.
-/

@[expose] public section

namespace PalomarRogersVeraart

open Finset Matrix

/-! ### Order programs

`Q i j` is the share of the payments of bank `j` that goes to bank `i`. -/

section Order

variable {n : ℕ}

/-- The banks ranked no earlier than `i` in the order `σ`. -/
def suffix (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => σ i ≤ σ j

/-- `Q` restricted to a set `D` of banks, padded with zeros. -/
noncomputable def restrict (Q : Matrix (Fin n) (Fin n) ℝ) (D : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ∈ D ∧ j ∈ D then Q i j else 0

/-- The suffix resolvent `(I - b Q_D)⁻¹`. -/
noncomputable def resolvent (Q : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (D : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - b • restrict Q D)⁻¹

/-- The order matrix `H`: row `i` is row `i` of `Q_D (I - b Q_D)⁻¹` with `D = suffix σ i`. -/
noncomputable def orderMatrix (Q : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if σ i ≤ σ j then
    (restrict Q (suffix σ i) * resolvent Q b (suffix σ i)) i j else 0

/-- The equality solution `(I + a H)⁻¹ h` of the order program `(I + a H) s ≥ h`. -/
noncomputable def orderSolution (Q : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (σ : Equiv.Perm (Fin n)) (h : Fin n → ℝ) : Fin n → ℝ :=
  (1 + a • orderMatrix Q b σ)⁻¹ *ᵥ h

/-- The reversed order. -/
def revOrder (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := σ.trans Fin.revPerm

/-- The Plackett-Luce probability of the order `σ` under the rates `T`: each bank in turn is drawn
with probability proportional to its rate among the banks of equal or later rank. -/
noncomputable def plackettLuceWeight (T : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i, T i / ∑ j ∈ univ.filter (fun j => σ i ≤ σ j), T j

end Order

/-! ### Constants -/

/-- The sharp constant for balanced networks and `b < 1`. -/
noncomputable def cConst (a b : ℝ) : ℝ := (1 - b ^ 2) / (2 * (1 - b ^ 2 + a * b))

/-- The sharp constant for balanced networks on the whole square `[0, 1]²`. -/
noncomputable def worstRatio (a b : ℝ) : ℝ :=
  if b < 1 then cConst a b else if 0 < a then 0 else 1 / 2

/-- The three-phase constant `c*(a, b)` for solvent networks. -/
noncomputable def twoBankConst (a b : ℝ) : ℝ :=
  if b * (1 + b) * (b - a) ≤ 1 - b then cConst a b
  else if (1 - b - b * (b - a)) * (1 - a * b) ^ 2 ≤ b ^ 2 * (b - a) * (1 - a) ^ 2 then
    (1 - a) * (1 - a * b) / (2 - a - a * b)
  else (1 - b) ^ 2 * (1 + b) / (√(1 - b - b * (b - a)) + b * √(b - a)) ^ 2

/-- The clipped rational clock rate, with clip `min (b (b - a)) (1 - b)`. -/
noncomputable def clippedRate (a b z : ℝ) : ℝ :=
  ((1 - a) + (a * (1 - b) - min (b * (b - a)) (1 - b)) * z)
    / (1 - a * b - min (b * (b - a)) (1 - b) * z)

/-! ### Solvent networks with outside assets and outside creditors -/

/-- A zero-diagonal interbank network with outside assets `e` and outside creditors `d` in which
every bank is solvent if all debts are paid. -/
structure OpenNetwork (n : ℕ) where
  /-- `L i j` is the nominal debt from `i` to `j`. -/
  L : Fin n → Fin n → ℝ
  /-- Outside assets. -/
  e : Fin n → ℝ
  /-- Debts to outside creditors. -/
  d : Fin n → ℝ
  nonneg : ∀ i j, 0 ≤ L i j
  e_nonneg : ∀ i, 0 ≤ e i
  d_nonneg : ∀ i, 0 ≤ d i
  diag : ∀ i, L i i = 0
  solvent : ∀ i, ∑ j, L i j + d i ≤ e i + ∑ j, L j i

namespace OpenNetwork

variable {n : ℕ} (U : OpenNetwork n)

/-- Total debt of a bank. -/
def c (i : Fin n) : ℝ := ∑ j, U.L i j + U.d i

/-- Interbank claims of a bank. -/
def r (i : Fin n) : ℝ := ∑ j, U.L j i

/-- Total shortfall `∑ (c i - e i)⁺`. -/
noncomputable def S : ℝ := ∑ i, max (U.c i - U.e i) 0

/-- The coverage ratio `r i / c i`. -/
noncomputable def z (i : Fin n) : ℝ := U.r i / U.c i

/-- `Q i j = L j i / c j`, the share of the payments of bank `j` that goes to bank `i`. -/
noncomputable def Q : Matrix (Fin n) (Fin n) ℝ := fun i j => U.L j i / U.c j

/-- Interbank funds received under payments `p`. -/
noncomputable def inflow (p : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, U.Q i j * p j

/-- The Rogers-Veraart clearing operator with bailout `s`. -/
noncomputable def Phi (a b : ℝ) (s p : Fin n → ℝ) (i : Fin n) : ℝ :=
  if U.c i ≤ U.e i + s i + U.inflow p i then U.c i else a * (U.e i + s i) + b * U.inflow p i

/-- `s` clears: full payment is the only fixed point in the payment box. -/
def IsClearing (a b : ℝ) (s : Fin n → ℝ) : Prop :=
  ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ U.c i) → U.Phi a b s p = p → p = U.c

/-- The infimum of the total costs of the nonnegative clearing bailouts. -/
noncomputable def bailoutCost (a b : ℝ) : ℝ :=
  sInf {t | ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ U.IsClearing a b s ∧ ∑ i, s i = t}

/-- No bank has a surplus when all debts are paid. -/
def IsReduced : Prop := ∀ i, U.e i + U.r i = U.c i

/-- The commitments `s*` of the order `σ`. -/
noncomputable def sStar (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  orderSolution U.Q a b σ (orderMatrix U.Q b σ *ᵥ fun i => (1 - a) * U.c i - (b - a) * U.r i)

end OpenNetwork

/-- The ratios `B / S` of the solvent networks of every size with a positive shortfall. -/
def ratios (a b : ℝ) : Set ℝ :=
  {ρ | ∃ (n : ℕ) (U : OpenNetwork n), 0 < U.S ∧ ρ = U.bailoutCost a b / U.S}

/-! ### Balanced networks -/

/-- A balanced zero-diagonal interbank liability network with positive total debt. -/
structure Network (n : ℕ) where
  /-- `L i j` is the nominal debt from `i` to `j`. -/
  L : Fin n → Fin n → ℝ
  nonneg : ∀ i j, 0 ≤ L i j
  diag : ∀ i, L i i = 0
  balanced : ∀ i, ∑ j, L i j = ∑ j, L j i
  total_pos : 0 < ∑ i, ∑ j, L i j

namespace Network

variable {n : ℕ} (N : Network n)

/-- Total debt of a bank, equal to its claims. -/
def O (i : Fin n) : ℝ := ∑ j, N.L i j

/-- Total debt in the network. -/
def W : ℝ := ∑ i, N.O i

/-- `Q i j = L j i / O j`, the share of the payments of bank `j` that goes to bank `i`. -/
noncomputable def Q : Matrix (Fin n) (Fin n) ℝ := fun i j => N.L j i / N.O j

/-- Interbank funds received under payments `p`. -/
noncomputable def inflow (p : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, N.Q i j * p j

/-- The Rogers-Veraart clearing operator with bailout `s`. -/
noncomputable def Phi (a b : ℝ) (s p : Fin n → ℝ) (i : Fin n) : ℝ :=
  if N.O i ≤ s i + N.inflow p i then N.O i else a * s i + b * N.inflow p i

/-- `s` clears: full payment is the only fixed point in the payment box. -/
def IsClearing (a b : ℝ) (s : Fin n → ℝ) : Prop :=
  ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ N.O i) → N.Phi a b s p = p → p = N.O

/-- The infimum of the total costs of the nonnegative clearing bailouts. -/
noncomputable def bailoutCost (a b : ℝ) : ℝ :=
  sInf {t | ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ N.IsClearing a b s ∧ ∑ i, s i = t}

/-- The total commitment `B_σ` of the order `σ`. -/
noncomputable def orderCost (a b : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, orderSolution N.Q a b σ ((1 - b) • (orderMatrix N.Q b σ *ᵥ N.O)) i

/-- Bilaterally netted: no reciprocal debts. -/
def IsNetted : Prop := ∀ i j, N.L i j * N.L j i = 0

end Network

/-! ### Flagship theorems: solvent networks -/

/-- Every solvent network of every size, on the whole square: `B ≤ c*(a, b) S`. -/
theorem bailoutCost_le_twoBankConst {n : ℕ} (U : OpenNetwork n) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    U.bailoutCost a b ≤ twoBankConst a b * U.S :=
  RogersVeraart.OpenNetwork.bailoutCost_le_twoBankConst
    ⟨U.L, U.e, U.d, U.nonneg, U.e_nonneg, U.d_nonneg, U.diag, U.solvent⟩
    ha0 ha1 hb0 hb1

/-- For every fixed size `n ≥ 2` the supremum of `B / S` is exactly `c*(a, b)`. -/
theorem isLUB_solvent_all {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) :
    IsLUB {ρ : ℝ | ∃ U : OpenNetwork n, 0 < U.S ∧ ρ = U.bailoutCost a b / U.S}
      (twoBankConst a b) :=
  RogersVeraart.PalomarBridge.isLUB_solvent_all
    (fun U : OpenNetwork n =>
      ⟨U.L, U.e, U.d, U.nonneg, U.e_nonneg, U.d_nonneg, U.diag, U.solvent⟩)
    (fun U =>
      ⟨⟨U.L, U.e, U.d, U.nonneg, U.e_nonneg, U.d_nonneg, U.diag, U.solvent⟩, rfl⟩)
    ha0 ha1 hb0 hb1 hn

/-- Under the clipped rational Plackett-Luce law the expected commitment of every single bank `i` is
at most `c*(a, b) r i`. -/
theorem perBank_expectation_le {n : ℕ} (U : OpenNetwork n) {a b : ℝ} (hU : U.IsReduced)
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) (i : Fin n) :
    ∑ σ : Equiv.Perm (Fin n), plackettLuceWeight (fun v => clippedRate a b (U.z v)) σ
      * U.sStar a b σ i ≤ twoBankConst a b * U.r i :=
  RogersVeraart.OpenNetwork.perBank_expectation_le
    ⟨U.L, U.e, U.d, U.nonneg, U.e_nonneg, U.d_nonneg, U.diag, U.solvent⟩
    hU ha0 hab hb1 i

/-- The exact Phase I boundary: where the balanced constant still bounds every solvent network. -/
theorem balanced_survives_iff {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    cConst a b ∈ upperBounds (ratios a b) ↔ a = 0 ∨ b * (1 + b) * (b - a) ≤ 1 - b :=
  RogersVeraart.PalomarBridge.balanced_survives_iff
    (fun n (U : OpenNetwork n) =>
      ⟨U.L, U.e, U.d, U.nonneg, U.e_nonneg, U.d_nonneg, U.diag, U.solvent⟩)
    (fun _ U =>
      ⟨⟨U.L, U.e, U.d, U.nonneg, U.e_nonneg, U.d_nonneg, U.diag, U.solvent⟩, rfl⟩)
    ha0 ha1 hb0 hb1

/-! ### Flagship theorems: balanced networks -/

/-- The deterministic two-order guarantee: an order and its reverse. -/
theorem reverse_pair_inequality {n : ℕ} (N : Network n) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    N.orderCost a b σ + N.orderCost a b (revOrder σ)
      ≤ N.W * ((1 - b ^ 2) / (1 - b ^ 2 + a * b)) :=
  RogersVeraart.reverse_pair_inequality
    ⟨N.L, N.nonneg, N.diag, N.balanced, N.total_pos⟩
    ha0 ha1 hb0 hb1 σ

/-- The exact worst ratio `B / W` over balanced networks of every size, on the whole square. -/
theorem sharp_constant {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsGreatest {ρ : ℝ | ∃ (n : ℕ) (N : Network n), ρ = N.bailoutCost a b / N.W}
      (worstRatio a b) :=
  RogersVeraart.PalomarBridge.sharp_constant
    (fun n (N : Network n) => ⟨N.L, N.nonneg, N.diag, N.balanced, N.total_pos⟩)
    (fun _ N => ⟨⟨N.L, N.nonneg, N.diag, N.balanced, N.total_pos⟩, rfl⟩)
    ha0 ha1 hb0 hb1

/-- The netted corner `(a, b) = (0, 1)`: the worst ratio without reciprocal debts is `1 / 3`. -/
theorem netted_corner :
    IsGreatest {ρ : ℝ | ∃ (n : ℕ) (N : Network n), N.IsNetted ∧ ρ = N.bailoutCost 0 1 / N.W}
      (1 / 3) :=
  RogersVeraart.PalomarBridge.netted_corner
    (fun n (N : Network n) => ⟨N.L, N.nonneg, N.diag, N.balanced, N.total_pos⟩)
    (fun _ N => ⟨⟨N.L, N.nonneg, N.diag, N.balanced, N.total_pos⟩, rfl⟩)

end PalomarRogersVeraart
