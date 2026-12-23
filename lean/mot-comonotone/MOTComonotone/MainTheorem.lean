module

public import MOTComonotone.MixtureBound
public import MOTComonotone.SharpMarket

/-!
# The sharp three-asset comonotonicity gap is `1/8`
-/

@[expose] public section

namespace MOTComonotone

noncomputable section

/-- **Main upper bound.** For all two-asset martingale laws `π₁₂, π₂₃, π₃₁` with matching scalar
marginals on `[0, 1]` there is a comonotone date-one three-asset martingale law with exactly the
given six marginals whose payoff is within `1/8` of the sum of the three pair values. -/
theorem main_upper_bound {μ ν : Fin 3 → ℝ →₀ ℝ} {π₁₂ π₂₃ π₃₁ : PathLaw 2}
    (h₁₂ : IsMartingaleLaw ![μ 0, μ 1] ![ν 0, ν 1] π₁₂)
    (h₂₃ : IsMartingaleLaw ![μ 1, μ 2] ![ν 1, ν 2] π₂₃)
    (h₃₁ : IsMartingaleLaw ![μ 2, μ 0] ![ν 2, ν 0] π₃₁) :
    ∃ ρ : PathLaw 3, IsMartingaleLaw μ ν ρ ∧ IsComonotone ρ ∧
      pairValue π₁₂ + pairValue π₂₃ + pairValue π₃₁ - value ρ ≤ 1 / 8 := by
  obtain ⟨σ₁, s₁, c₁, l₁⟩ := two_asset_reduction h₁₂
  obtain ⟨σ₂, s₂, c₂, l₂⟩ := two_asset_reduction h₂₃
  obtain ⟨σ₃, s₃, c₃, l₃⟩ := two_asset_reduction h₃₁
  obtain ⟨ρ, h, hc, hv⟩ := mixture_bound (μ := μ) (ν := ν) ![σ₁, σ₂, σ₃]
    (by intro i; fin_cases i; exacts [s₁, s₂, s₃]) (by intro i; fin_cases i; exacts [c₁, c₂, c₃])
  refine ⟨ρ, h, hc, ?_⟩
  have e : ∑ i, pairValue (![σ₁, σ₂, σ₃] i) = pairValue σ₁ + pairValue σ₂ + pairValue σ₃ :=
    Fin.sum_univ_three _
  rw [e] at hv
  linarith

/-- The projection of a three-asset martingale law onto assets `i, j` is a martingale law. -/
theorem IsMartingaleLaw.project {μ ν : Fin 3 → ℝ →₀ ℝ} {π : PathLaw 3} (h : IsMartingaleLaw μ ν π)
    (i j : Fin 3) :
    IsMartingaleLaw ![μ i, μ j] ![ν i, ν j]
      (π.mapDomain fun z => (![z.1 i, z.1 j], ![z.2 i, z.2 j])) := by
  refine .of_test (fun k => ?_) (fun k => ?_) (mapDomain_nonneg h.nonneg) (fun k f => ?_)
    (fun k f => ?_) (fun g k => ?_)
  · fin_cases k; exacts [h.isUnitLaw_initial i, h.isUnitLaw_initial j]
  · fin_cases k; exacts [h.isUnitLaw_terminal i, h.isUnitLaw_terminal j]
  · rw [E_mapDomain]; fin_cases k; exacts [h.E_initial i f, h.E_initial j f]
  · rw [E_mapDomain]; fin_cases k; exacts [h.E_terminal i f, h.E_terminal j f]
  · rw [E_mapDomain]; fin_cases k
    exacts [h.test (fun x => g ![x i, x j]) i, h.test (fun x => g ![x i, x j]) j]

/-- **Corollary.** Every three-asset martingale law is within `1/8` of a comonotone date-one
martingale law with the same six marginals. -/
theorem main_upper_bound_three {μ ν : Fin 3 → ℝ →₀ ℝ} {π : PathLaw 3}
    (h : IsMartingaleLaw μ ν π) :
    ∃ ρ : PathLaw 3, IsMartingaleLaw μ ν ρ ∧ IsComonotone ρ ∧ value π - value ρ ≤ 1 / 8 := by
  obtain ⟨ρ, hρ, hc, hv⟩ := main_upper_bound (h.project 0 1) (h.project 1 2) (h.project 2 0)
  refine ⟨ρ, hρ, hc, ?_⟩
  have e : value π = pairValue (π.mapDomain fun z => (![z.1 0, z.1 1], ![z.2 0, z.2 1]))
      + pairValue (π.mapDomain fun z => (![z.1 1, z.1 2], ![z.2 1, z.2 2]))
      + pairValue (π.mapDomain fun z => (![z.1 2, z.1 0], ![z.2 2, z.2 0])) := by
    simp only [pairValue, E_mapDomain, value]
    rw [← E_fadd, ← E_fadd]
    refine E_congr fun z _ => ?_
    simp only [payoff, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [e]; exact hv

/-- **Sharpness.** For suitable marginals on `[0, 1]` an unrestricted martingale law attains `1`,
while the comonotone date-one optimum is attained and equals `7/8`. -/
theorem main_sharpness :
    ∃ μ ν : Fin 3 → ℝ →₀ ℝ, (∀ i, IsUnitLaw (μ i)) ∧ (∀ i, IsUnitLaw (ν i)) ∧
      (∃ π, IsMartingaleLaw μ ν π ∧ value π = 1) ∧
      (∃ π, IsMartingaleLaw μ ν π ∧ IsComonotone π ∧ value π = 7 / 8) ∧
      ∀ π, IsMartingaleLaw μ ν π → IsComonotone π → value π ≤ 7 / 8 :=
  ⟨sharpInit, sharpTerm, sharpInit_unit, sharpTerm_unit,
    ⟨sharpFree, sharpFree_isMartingaleLaw, sharpFree_value⟩,
    ⟨sharpUp, sharpUp_isMartingaleLaw, sharpUp_isComonotone, sharpUp_value⟩,
    fun _ h hc => sharp_comonotone_le h hc⟩

/-! ### The gap as a number -/

/-- The unrestricted value `V` of a market. -/
def V (μ ν : Fin 3 → ℝ →₀ ℝ) : ℝ := sSup {v | ∃ π, IsMartingaleLaw μ ν π ∧ v = value π}

/-- The comonotone date-one value `V↑` of a market. -/
def Vup (μ ν : Fin 3 → ℝ →₀ ℝ) : ℝ :=
  sSup {v | ∃ π, IsMartingaleLaw μ ν π ∧ IsComonotone π ∧ v = value π}

theorem IsMartingaleLaw.value_le {μ ν : Fin 3 → ℝ →₀ ℝ} {π : PathLaw 3}
    (h : IsMartingaleLaw μ ν π) : value π ≤ 3 := by
  rw [← E_const_of_total h.total 3]
  refine E_mono h.nonneg fun z hz => (payoff_le fun i => (h.unit z hz i).2).trans ?_
  linarith [(h.unit z hz 0).2.2, (h.unit z hz 2).2.2]

/-- **The sharp constant.** Over all markets of three assets with finitely supported marginals on
`[0, 1]` admitting a martingale law, the largest value of `V - V↑` is exactly `1/8`. -/
theorem sharp_gap :
    IsGreatest {g | ∃ μ ν : Fin 3 → ℝ →₀ ℝ, (∃ π, IsMartingaleLaw μ ν π) ∧ g = V μ ν - Vup μ ν}
      (1 / 8) := by
  constructor
  · refine ⟨sharpInit, sharpTerm, ⟨sharpFree, sharpFree_isMartingaleLaw⟩, ?_⟩
    rw [V, Vup, sharp_unrestricted_optimum.csSup_eq, sharp_comonotone_optimum.csSup_eq]
    norm_num
  · rintro g ⟨μ, ν, ⟨π₀, h₀⟩, rfl⟩
    have hle : V μ ν ≤ Vup μ ν + 1 / 8 := by
      refine csSup_le ⟨_, π₀, h₀, rfl⟩ ?_
      rintro v ⟨π, h, rfl⟩
      obtain ⟨ρ, hρ, hc, hv⟩ := main_upper_bound_three h
      have : value ρ ≤ Vup μ ν :=
        le_csSup ⟨3, by rintro v ⟨π, h, -, rfl⟩; exact h.value_le⟩ ⟨ρ, hρ, hc, rfl⟩
      linarith
    linarith

end

end MOTComonotone
