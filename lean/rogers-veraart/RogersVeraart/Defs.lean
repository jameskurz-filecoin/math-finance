module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Rev
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Logic.Relation
public import Mathlib.Tactic

/-!
# Balanced Rogers–Veraart clearing networks: definitions

Conventions.

* `L i j` is the debt of bank `i` to bank `j`; the network is balanced and has zero diagonal.
* Outside assets are zero apart from the injected bailout `s`.
* A bank is solvent (ties included) when `s i + inflow ≥ O i`; it then pays `O i`. A defaulting
  bank pays `a * s i + b * inflow`.
* `s` *clears* when the only fixed point in the payment box `[0, O]` is the full payment vector;
  by `isClearing_iff_isLeast` this says that the *least* clearing vector is the full one.
* An order of the banks is a permutation `σ`, with `σ i` the position at which bank `i` is tested.
  The reversed order is `revOrder σ`.
* Banks with zero total debt are allowed (they are always solvent and cost nothing).
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace RogersVeraart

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

/-- Total obligations of a bank (equal to its nominal claims by balance). -/
def O (i : Fin n) : ℝ := ∑ j, N.L i j

/-- Total debt in the network. -/
def W : ℝ := ∑ i, N.O i

/-- Relative liabilities, a (sub)stochastic matrix; rows of inactive banks vanish. -/
noncomputable def P : Matrix (Fin n) (Fin n) ℝ := fun i j => N.L i j / N.O i

/-- The transpose of the relative liabilities matrix. -/
noncomputable def Q : Matrix (Fin n) (Fin n) ℝ := N.Pᵀ

/-- The stationary distribution `O / W`. -/
noncomputable def mu (i : Fin n) : ℝ := N.O i / N.W

/-- Interbank funds received by `i` under payments `p`. -/
noncomputable def inflow (p : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, N.Q i j * p j

/-- The Rogers–Veraart clearing operator with bailout `s`. -/
noncomputable def Phi (a b : ℝ) (s p : Fin n → ℝ) (i : Fin n) : ℝ :=
  if N.O i ≤ s i + N.inflow p i then N.O i else a * s i + b * N.inflow p i

/-- The bailout `s` clears: full payment is the only fixed point in the payment box. -/
def IsClearing (a b : ℝ) (s : Fin n → ℝ) : Prop :=
  ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ N.O i) → N.Phi a b s p = p → p = N.O

/-- The set of total costs of nonnegative clearing bailouts. -/
def clearingCosts (a b : ℝ) : Set ℝ :=
  {t | ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ N.IsClearing a b s ∧ ∑ i, s i = t}

/-- The minimum (infimum) bailout cost. -/
noncomputable def bailoutCost (a b : ℝ) : ℝ := sInf (N.clearingCosts a b)

/-! ### The order linear program -/

/-- `Q` restricted to a set `D` of banks, padded by zero. -/
noncomputable def Qres (D : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ∈ D ∧ j ∈ D then N.Q i j else 0

/-- The suffix resolvent `(I - b Q_D)⁻¹` (identity outside `D`). -/
noncomputable def res (b : ℝ) (D : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - b • N.Qres D)⁻¹

/-- The banks tested no earlier than `i` in the order `σ`. -/
def suffix (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => σ i ≤ σ j

/-- The matrix `H`, upper triangular in the order `σ`. -/
noncomputable def H (b : ℝ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if σ i ≤ σ j then (N.Qres (suffix σ i) * N.res b (suffix σ i)) i j else 0

/-- The constraint matrix `A = I + a H` of the order LP. -/
noncomputable def A (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  1 + a • N.H b σ

/-- The right-hand side `h = (1 - b) H w` of the order LP. -/
noncomputable def h (b : ℝ) (σ : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  (1 - b) • (N.H b σ *ᵥ N.O)

/-- The equality solution `s* = A⁻¹ h`. -/
noncomputable def sStar (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  (N.A a b σ)⁻¹ *ᵥ N.h b σ

/-- The order cost `B_σ`, i.e. the total of the equality solution
(shown to be the LP optimum in `isLeast_orderCost`). -/
noncomputable def orderCost (a b : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, N.sStar a b σ i

end Network

/-- The reversed order. -/
def revOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := σ.trans Fin.revPerm

/-- The sharp worst-case constant for `b < 1`. -/
noncomputable def cConst (a b : ℝ) : ℝ := (1 - b ^ 2) / (2 * (1 - b ^ 2 + a * b))

theorem revOrder_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    revOrder σ i ≤ revOrder σ j ↔ σ j ≤ σ i := by
  simp [revOrder]

namespace Network

variable {n : ℕ} (N : Network n)

/-! ### Elementary facts -/

theorem O_nonneg (i : Fin n) : 0 ≤ N.O i := sum_nonneg fun j _ => N.nonneg i j

theorem W_pos : 0 < N.W := N.total_pos

theorem O_eq_in (i : Fin n) : N.O i = ∑ j, N.L j i := N.balanced i

theorem L_le_O (i j : Fin n) : N.L i j ≤ N.O i :=
  single_le_sum (f := fun j => N.L i j) (fun j _ => N.nonneg i j) (mem_univ j)

theorem L_eq_zero {i : Fin n} (hi : N.O i = 0) (j : Fin n) : N.L i j = 0 :=
  le_antisymm (hi ▸ N.L_le_O i j) (N.nonneg i j)

theorem P_nonneg (i j : Fin n) : 0 ≤ N.P i j := div_nonneg (N.nonneg i j) (N.O_nonneg i)

theorem Q_apply (i j : Fin n) : N.Q i j = N.P j i := rfl

theorem Q_nonneg (i j : Fin n) : 0 ≤ N.Q i j := N.P_nonneg j i

theorem P_diag (i : Fin n) : N.P i i = 0 := by simp [P, N.diag]

theorem O_mul_P (i j : Fin n) : N.O i * N.P i j = N.L i j := by
  by_cases hi : N.O i = 0
  · simp [hi, N.L_eq_zero hi]
  · simp only [P]; field_simp

theorem P_row_of_pos {i : Fin n} (hi : N.O i ≠ 0) : ∑ j, N.P i j = 1 := by
  simp only [P, ← sum_div]; exact div_self hi

theorem P_row_le (i : Fin n) : ∑ j, N.P i j ≤ 1 := by
  by_cases hi : N.O i = 0
  · simp [P, hi]
  · exact (N.P_row_of_pos hi).le

theorem Q_col_le (j : Fin n) : ∑ i, N.Q i j ≤ 1 := N.P_row_le j

theorem inflow_O (i : Fin n) : N.inflow N.O i = N.O i := by
  rw [N.O_eq_in i]
  exact sum_congr rfl fun j _ => by rw [Q_apply, mul_comm, O_mul_P]

theorem inflow_nonneg {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (i : Fin n) : 0 ≤ N.inflow p i :=
  sum_nonneg fun j _ => mul_nonneg (N.Q_nonneg i j) (hp j)

theorem inflow_mono {p q : Fin n → ℝ} (hpq : ∀ i, p i ≤ q i) (i : Fin n) :
    N.inflow p i ≤ N.inflow q i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpq j) (N.Q_nonneg i j)

theorem inflow_sub (p q : Fin n → ℝ) (i : Fin n) :
    N.inflow (fun j => p j - q j) i = N.inflow p i - N.inflow q i := by
  simp [inflow, mul_sub, sum_sub_distrib]

theorem inflow_add (p q : Fin n → ℝ) (i : Fin n) :
    N.inflow (fun j => p j + q j) i = N.inflow p i + N.inflow q i := by
  simp [inflow, mul_add, sum_add_distrib]

theorem inflow_smul (c : ℝ) (p : Fin n → ℝ) (i : Fin n) :
    N.inflow (fun j => c * p j) i = c * N.inflow p i := by
  simp only [inflow, mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem mu_nonneg (i : Fin n) : 0 ≤ N.mu i := div_nonneg (N.O_nonneg i) N.W_pos.le

theorem mu_sum : ∑ i, N.mu i = 1 := by
  simp only [mu, ← sum_div]; exact div_self N.W_pos.ne'

/-- Stationarity of `mu`. -/
theorem mu_stationary (j : Fin n) : ∑ i, N.mu i * N.P i j = N.mu j := by
  simp only [mu, div_mul_eq_mul_div, N.O_mul_P, ← sum_div, ← N.O_eq_in]

theorem mu_row (i : Fin n) : N.mu i * ∑ j, N.P i j = N.mu i := by
  by_cases hi : N.O i = 0
  · simp [mu, hi]
  · rw [N.P_row_of_pos hi, mul_one]

/-- Full payment is always a fixed point when `s ≥ 0`. -/
theorem Phi_O {a b : ℝ} {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) : N.Phi a b s N.O = N.O := by
  funext i
  simp [Phi, inflow_O, hs i]

end Network

theorem den_pos {a b : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) : 0 < 1 - b ^ 2 + a * b := by
  nlinarith [mul_nonneg ha hb0]

end RogersVeraart
