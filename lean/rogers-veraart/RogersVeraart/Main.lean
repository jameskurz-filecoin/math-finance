module

public import RogersVeraart.SharpnessAndBoundary

/-!
# Headline theorems

Throughout, `0 ≤ a ≤ 1` and `0 ≤ b ≤ 1` are the recovery rates on the injected bailout and on
interbank receipts, and `N` ranges over balanced zero-diagonal networks of any size.
-/

@[expose] public section

open Finset Filter Topology
open scoped BigOperators

namespace RogersVeraart

variable {n : ℕ} {a b : ℝ}

/-- The sharp worst-case ratio on the whole parameter square. -/
noncomputable def worstRatio (a b : ℝ) : ℝ :=
  if b < 1 then cConst a b else if 0 < a then 0 else 1 / 2

/-- **Theorem A (clearing and the order LPs).** For `b < 1` the equality solution of each order LP
is nonnegative, clears, and is LP optimal; conversely each nonnegative clearing bailout is feasible
for some order LP. -/
theorem clearing_order_equivalence (N : Network n) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    (∀ σ : Equiv.Perm (Fin n), (∀ i, 0 ≤ N.sStar a b σ i) ∧ N.IsClearing a b (N.sStar a b σ) ∧
      IsLeast {t : ℝ | ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧
        (∀ i, N.h b σ i ≤ (N.A a b σ).mulVec s i) ∧ ∑ i, s i = t} (∑ i, N.sStar a b σ i)) ∧
    ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) → N.IsClearing a b s →
      ∃ σ : Equiv.Perm (Fin n), ∀ i, N.h b σ i ≤ (N.A a b σ).mulVec s i :=
  ⟨fun σ => ⟨N.sStar_nonneg ha0 ha1 hb0 hb1 σ, N.sStar_clearing ha0 ha1 hb0 hb1 σ,
    N.isLeast_orderCost ha0 ha1 hb0 hb1 σ⟩,
    fun _ hs hc => N.exists_order_of_clearing ha0 ha1 hb0 hb1 hs hc⟩

/-- **Theorem B (record formula).** The normalized order cost is `(1 - b)` times the limiting
expected record score of finite stationary paths. -/
theorem record_formula (N : Network n) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) :
    Tendsto (fun T => (1 - b) * N.pathE T (score a b σ)) atTop (𝓝 (N.orderCost a b σ / N.W)) :=
  N.tendsto_pathE_score ha0 ha1 hb0 hb1 σ

/-- **Theorem C (reverse pairs).** `B_σ + B_σrev ≤ W (1 - b²) / (1 - b² + a b)`. -/
theorem reverse_pair_inequality (N : Network n) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    N.orderCost a b σ + N.orderCost a b (revOrder σ)
      ≤ N.W * ((1 - b ^ 2) / (1 - b ^ 2 + a * b)) :=
  N.reverse_pair_le ha0 ha1 hb0 hb1 σ

/-- **Theorem D (bailout guarantee).** Every balanced network has a nonnegative clearing bailout
of total cost at most `cConst a b * W`. -/
theorem bailout_guarantee (N : Network n) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ N.IsClearing a b s ∧ ∑ i, s i ≤ cConst a b * N.W :=
  N.exists_clearing_bailout_le ha0 ha1 hb0 hb1

/-- **Theorem E (sharp constant).** On the whole square `[0,1]²`, `worstRatio a b` is the maximum
of `B / W` over all balanced networks of all sizes. -/
theorem sharp_constant (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsGreatest {ρ : ℝ | ∃ (n : ℕ) (N : Network n), ρ = N.bailoutCost a b / N.W}
      (worstRatio a b) := by
  unfold worstRatio
  split_ifs with hb ha
  · refine ⟨⟨2, K2, ?_⟩, ?_⟩
    · rw [(bailoutCost_K2 ha0 ha1 hb0 hb).2, mul_div_cancel_right₀ _ K2.W_pos.ne']
    · rintro _ ⟨n, N, rfl⟩
      exact (div_le_iff₀ N.W_pos).2 (N.bailoutCost_le ha0 ha1 hb0 hb)
  · obtain rfl : b = 1 := le_antisymm hb1 (not_lt.1 hb)
    refine ⟨⟨2, K2, ?_⟩, ?_⟩
    · rw [(K2.bailoutCost_boundary_pos ha).1, zero_div]
    · rintro _ ⟨n, N, rfl⟩
      rw [(N.bailoutCost_boundary_pos ha).1, zero_div]
  · obtain rfl : b = 1 := le_antisymm hb1 (not_lt.1 hb)
    obtain rfl : a = 0 := le_antisymm (not_lt.1 ha) ha0
    refine ⟨⟨2, K2, K2_boundary_zero.2.symm⟩, ?_⟩
    rintro _ ⟨n, N, rfl⟩
    exact (div_le_iff₀ N.W_pos).2 N.bailoutCost_boundary_zero_le

/-- **Theorem F (`b = 1`, `a > 0`).** Arbitrarily cheap clearing bailouts exist, `s = 0` does not
clear, and the infimum `0` is not attained. -/
theorem boundary_positive_recovery (N : Network n) (ha0 : 0 < a) :
    (∀ ε > 0, ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ N.IsClearing a 1 s ∧ ∑ i, s i < ε) ∧
    ¬ N.IsClearing a 1 (fun _ => 0) ∧ N.bailoutCost a 1 = 0 ∧ (0 : ℝ) ∉ N.clearingCosts a 1 :=
  ⟨fun _ hε => N.boundary_exists_small ha0 hε, N.zero_not_clearing a 1,
    (N.bailoutCost_boundary_pos ha0).1, (N.bailoutCost_boundary_pos ha0).2⟩

/-- **Theorem G (`b = 1`, `a = 0`).** The least cost is the sum over strongly connected components
of the minimum debt of a member; it is attained. -/
theorem boundary_zero_recovery (N : Network n) :
    IsLeast (N.clearingCosts 0 1) (∑ U : N.SCC, N.compMin U) :=
  N.isLeast_boundary_zero

/-- **Theorem H (netted networks).** Without reciprocal debts, the directed triangle has exact ratio
`(1 - b³) / (3 (1 - b³ + a b²))` for `b < 1`. -/
theorem netted_lower_bound (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    C3.IsNetted ∧ C3.bailoutCost a b / C3.W = (1 - b ^ 3) / (3 * (1 - b ^ 3 + a * b ^ 2)) :=
  ⟨C3_netted, bailoutCost_C3 ha0 ha1 hb0 hb1⟩

/-- **Theorem I (netted corner).** At `b = 1`, `a = 0` the worst netted ratio is exactly `1/3`. -/
theorem netted_corner :
    IsGreatest {ρ : ℝ | ∃ (n : ℕ) (N : Network n), N.IsNetted ∧ ρ = N.bailoutCost 0 1 / N.W}
      (1 / 3) := by
  refine ⟨⟨3, C3, C3_netted, C3_boundary_zero.2.symm⟩, ?_⟩
  rintro _ ⟨n, N, hN, rfl⟩
  exact (div_le_iff₀ N.W_pos).2 (N.bailoutCost_boundary_zero_netted_le hN)

end RogersVeraart
