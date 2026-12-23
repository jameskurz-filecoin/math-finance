module
public import DuffieZhu.CoreReduction

@[expose] public noncomputable section

/-! ## Laws with a characteristic-function floor -/

namespace DuffieZhu
open Real MeasureTheory Set

/-- Clearing helps a finite symmetric law whose characteristic function is at
least `-c`, given a kernel `p` whose primitive lies below that of `pK` and
absorbs the largest possible loss on the negative branch. The certificate
`cert` and the two primitive bounds are hypotheses. -/
theorem clearing_of_floor {K M : ℕ} (hk : 3 ≤ K) (hm : 4*K-1 ≤ M)
    {X : SymLaw} (hx : 0 < a X 1) {c : ℝ} (hc : 0 ≤ c)
    (floor : ∀ t, -c ≤ phi X t) {p : ℝ → ℝ} (hp : Test p)
    (below : ∀ u ∈ Icc 0 (cap K),
      (∫ s in Ioo 0 u, p s * s) ≤ ∫ s in Ioo 0 u, pK K s * s)
    (endpoint : (∫ s in Ioo 0 (cap K), p s * s) ≤
      -1 - ((↑(4*K-1 : ℕ) : ℝ) * c^(K-1) * (1+c) + c^(4*K-1)))
    (cert : ∀ ρ, Density ρ → (∀ s ≥ cap K, ρ s = 0) → 0 < ∫ s in ray, p s * ρ s) :
    0 < G K M X := by
  have hr := radius_valid hk hx
  obtain ⟨i,e⟩ := layer_fubini hr hp
  have cost := gain_cost X (by omega : 1 ≤ K) (4*K-1)
  have H : 0 < G K (4*K-1) X * scale := by
    refine (cert _ (density_valid hr) (density_cap X)).trans_le ?_
    rw [e, ← cost.eq]
    apply setIntegral_mono_on i cost.integrable measurableSet_Ioi
    intro t _
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rcases le_total 0 (phi X t) with hφ|hφ
    · have hA : radius K X t ≤ cap K :=
        mul_le_mul_of_nonneg_right (theta_range X t).2 (sqrt_nonneg _)
      refine (below _ ⟨hr.nonneg t,hA⟩).trans ?_
      rw [kernel_integral hk (hr.nonneg t) hA, radius,
        mul_div_cancel_right₀ _ (by positivity), cos_theta, max_eq_left hφ]
    · have ha := arccos_le_arccos hφ
      rw [arccos_zero] at ha
      have hc' : radius K X t = cap K := by
        rw [radius, theta, min_eq_right ha, cap]
      rw [hc']
      refine endpoint.trans ?_
      have hpow (j : ℕ) : |phi X t ^ j| ≤ c^j := by
        rw [abs_pow, abs_of_nonpos hφ]
        exact pow_le_pow_left₀ (by linarith) (by linarith [floor t]) j
      have hprod : |(↑(4*K-1 : ℕ) : ℝ) * phi X t^(K-1) * (1-phi X t)| ≤
          (↑(4*K-1 : ℕ) : ℝ) * c^(K-1) * (1+c) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (show 0 ≤ 1-phi X t by linarith)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hpow _) (by positivity))
          (by linarith [floor t]) (by linarith) (by positivity)
      unfold h
      linarith only [(abs_le.mp hprod).1,(abs_le.mp (hpow (4*K-1))).1]
  have H' := pos_of_mul_pos_left H scale_pos.le
  have h1 : 1 ≤ 4*K-1 := by omega
  have L := (div_pos H' (by positivity : (0:ℝ) < ↑(4*K-1))).trans_le
    (gain_monotone X K h1 hm)
  rw [div_eq_mul_inv] at L
  exact pos_of_mul_pos_left L (by positivity)

end DuffieZhu
