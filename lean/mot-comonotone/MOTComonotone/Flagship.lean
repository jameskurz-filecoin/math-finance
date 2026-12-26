module

public import MOTComonotone.BasketCallExact

/-!
# Flagship statements in one vocabulary

The headline results of the library, restated through `freeValues`, `comonotoneValues` and `gap`,
for martingale laws on `ℝ`.  `PalomarSolution.lean` forwards to these statements.
-/

@[expose] public section

namespace MOTComonotone

noncomputable section

variable {d : ℕ}

/-- The comonotonicity gap of the payoff `c`: the unrestricted optimal value minus the optimal value
over comonotone date-one laws. -/
def gap (c : (Fin d → ℝ) → ℝ) (μ ν : Fin d → ℝ →₀ ℝ) : ℝ :=
  sSup (freeValues c μ ν) - sSup (comonotoneValues c μ ν)

theorem payoffD_eq_payoff : (payoffD : (Fin 3 → ℝ) → ℝ) = payoff := funext payoffD_three

/-- With marginals on `[0, 1]`, laws on `ℝ` and laws on `[0, 1]` have the same values. -/
theorem freeValues_unit {μ ν : Fin 3 → ℝ →₀ ℝ} (hμ : ∀ i, IsUnitLaw (μ i))
    (hν : ∀ i, IsUnitLaw (ν i)) :
    freeValues payoffD μ ν = {v | ∃ π, IsMartingaleLaw μ ν π ∧ v = value π} := by
  rw [payoffD_eq_payoff]
  exact Set.ext fun _ => ⟨fun ⟨π, h, e⟩ => ⟨π, h.unit_of_marginals hμ hν, e⟩,
    fun ⟨π, h, e⟩ => ⟨π, h.real, e⟩⟩

theorem comonotoneValues_unit {μ ν : Fin 3 → ℝ →₀ ℝ} (hμ : ∀ i, IsUnitLaw (μ i))
    (hν : ∀ i, IsUnitLaw (ν i)) :
    comonotoneValues payoffD μ ν =
      {v | ∃ π, IsMartingaleLaw μ ν π ∧ IsComonotone π ∧ v = value π} := by
  rw [payoffD_eq_payoff]
  exact Set.ext fun _ => ⟨fun ⟨π, h, e⟩ => ⟨π, h.unit_of_marginals hμ hν, e⟩,
    fun ⟨π, h, e⟩ => ⟨π, h.real, e⟩⟩

/-- **Three assets.** Over all feasible markets with marginals on `[0, 1]`, the largest gap of
`y₁y₂ + y₁y₃ + y₂y₃` is `1/8`. -/
theorem three_asset_sharp_gap :
    IsGreatest {g | ∃ μ ν : Fin 3 → ℝ →₀ ℝ, (∀ i, IsUnitLaw (μ i)) ∧ (∀ i, IsUnitLaw (ν i)) ∧
      (∃ π, IsRealMartingaleLaw μ ν π) ∧ g = gap payoffD μ ν} (1 / 8) := by
  have e : ∀ {μ ν : Fin 3 → ℝ →₀ ℝ}, (∀ i, IsUnitLaw (μ i)) → (∀ i, IsUnitLaw (ν i)) →
      gap payoffD μ ν = V μ ν - Vup μ ν := fun hμ hν => by
    rw [gap, freeValues_unit hμ hν, comonotoneValues_unit hμ hν, V, Vup]
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, ν, ⟨π, h⟩, hg⟩ := sharp_gap.1
    exact ⟨μ, ν, h.isUnitLaw_initial, h.isUnitLaw_terminal, ⟨π, h.real⟩,
      hg.trans (e h.isUnitLaw_initial h.isUnitLaw_terminal).symm⟩
  · rintro g ⟨μ, ν, hμ, hν, ⟨π, h⟩, rfl⟩
    exact sharp_gap.2 ⟨μ, ν, ⟨π, h.unit_of_marginals hμ hν⟩, e hμ hν⟩

/-- The quadratic payoff on the sharp market has optima `1` and `7/8`. -/
theorem quadratic_gap :
    IsGreatest (freeValues payoffD sharpInit sharpTerm) 1 ∧
      IsGreatest (comonotoneValues payoffD sharpInit sharpTerm) (7 / 8) := by
  rw [payoffD_eq_payoff]
  exact sharp_dichotomy.2.2

/-- **Any number of assets.** The gap of `∑_{i<j} yᵢ yⱼ` is between `0` and `(d-2)/(d-1) S_τ`. -/
theorem volatility_gap_bound (hd : 2 ≤ d) {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d}
    (h : IsRealMartingaleLaw μ ν π) :
    0 ≤ gap payoffD μ ν ∧ gap payoffD μ ν ≤ ((d : ℝ) - 2) / (d - 1) * Stau μ ν :=
  ⟨(general_gap_bounds hd h).1,
    (general_gap_bounds hd h).2.1.trans (general_gap_volatility hd h).1⟩

/-- The constant `(d-2)/(d-1)` is the supremum of the ratio of the gap to `S_τ`. -/
theorem volatility_gap_sharp (hd : 2 ≤ d) :
    IsLUB {r | ∃ μ ν : Fin d → ℝ →₀ ℝ, (∃ π, IsRealMartingaleLaw μ ν π) ∧ 0 < Stau μ ν ∧
      r = gap payoffD μ ν / Stau μ ν} (((d : ℝ) - 2) / (d - 1)) :=
  (isLUB_gap_ratio hd).1

/-- Two-branch payoffs with ordered slopes have gap `0` in every market. -/
theorem two_branch_gap_eq_zero {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (c₀ c₁ : ℝ)
    (μ ν : Fin d → ℝ →₀ ℝ) : gap (twoBranch a b c₀ c₁) μ ν = 0 :=
  sub_eq_zero.mpr (two_branch_sSup_eq hab c₀ c₁ μ ν)

/-- Basket calls with nonnegative weights have gap `0` in every market. -/
theorem basket_call_gap_eq_zero {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (K : ℝ)
    (μ ν : Fin d → ℝ →₀ ℝ) : gap (basketCall w K) μ ν = 0 :=
  sub_eq_zero.mpr (basket_call_sSup_eq hw K μ ν)

end

end MOTComonotone
