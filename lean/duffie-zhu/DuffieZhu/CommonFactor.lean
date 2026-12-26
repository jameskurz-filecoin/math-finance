module
public import DuffieZhu.Sharpness

@[expose] public noncomputable section

/-! ## A common factor across dealers removes every finite guarantee

For `i ≠ j` the position is `X_ij = γ (F_i - F_j) + η Z_ij` in each class, with independent
primitive shocks and independent classes. Dealer `i`'s own factor does not net across
counterparties, so clearing can fail for every dealer count at once. -/

namespace DuffieZhu
open Real MeasureTheory Set

/-- The law of one bilateral position `γ (F - F') + η Z`. -/
def pairLaw (γ η : ℝ) (μF μZ : Measure ℝ) : Measure ℝ :=
  (μF.prod (μF.prod μZ)).map fun p => γ*(p.1 - p.2.1) + η*p.2.2

/-- `E|∑_j (γ (F_i - F_j) + η Z_ij)|`: the cleared position of dealer `i` against `M` others. -/
def clearedFactor (γ η : ℝ) (μF μZ : Measure ℝ) (M : ℕ) : ℝ :=
  ∫ p : ℝ × (Fin M → ℝ × ℝ), |∑ j, (γ*(p.1 - (p.2 j).1) + η*(p.2 j).2)|
    ∂(μF.prod (Measure.pi fun _ => μF.prod μZ))

/-- Twice the expected exposure saved by clearing one of `K` classes in the factor model. The
bilateral terms net `K` or `K-1` independent copies of the pair position. -/
def factorGain (γ η : ℝ) (μF μZ : Measure ℝ) (K M : ℕ) : ℝ :=
  (M:ℝ)*(mom (pairLaw γ η μF μZ) K - mom (pairLaw γ η μF μZ) (K-1)) - clearedFactor γ η μF μZ M

/-- Variance of a Khintchine mixture. -/
theorem unimodal_variance {ν : Measure ℝ} (hν : IsMixing ν) {C : ℝ} (hC : ∀ᵐ y ∂ν, |y| ≤ C) :
    ∫ x, x^2 ∂(unimodalLaw ν) = (∫ y, y^2 ∂ν)/3 := by
  have := hν.prob
  have i : Integrable (fun p : ℝ × ℝ => (p.1*p.2)^2) (uniformLaw.prod ν) := by
    have a : Integrable (fun u : ℝ => u^2) uniformLaw :=
      Integrable.of_bound (by fun_prop) 1 (uniform_mem.mono fun u hu => by
        rw [norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) hu)
    have b : Integrable (fun y : ℝ => y^2) ν :=
      Integrable.of_bound (by fun_prop) (C^2) (hC.mono fun y hy => by
        rw [norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2)
    simpa only [mul_pow] using a.mul_prod b
  rw [unimodal_integral (by fun_prop) i, ← integral_div]
  congr 1
  funext y
  simp only [mul_pow, integral_mul_const, uniform_sq]
  ring

/-! ### The two witnesses -/

/-- Mixing law of the uniform factor with unit variance. -/
def factorMix : Measure ℝ := Measure.dirac √3

theorem factorMix_isMixing : IsMixing factorMix :=
  ⟨inferInstanceAs (IsProbabilityMeasure (Measure.dirac _)), by
    simp [factorMix, ae_dirac_eq], integrable_dirac (by simp), by simp [factorMix]⟩

/-- Mixing law of a rare shock with unit variance: `√(3/p)` with probability `p`. -/
def rareMix (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac √(3/p)

theorem rareMix_integral {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (f : ℝ → ℝ) :
    ∫ y, f y ∂(rareMix p) = (1-p)*f 0 + p*f √(3/p) := by
  rw [rareMix, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0.le]
  simp

theorem rareMix_isMixing {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : IsMixing (rareMix p) := by
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · simp only [rareMix, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) h0.le]
    norm_num
  · rw [rareMix, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simp [ae_dirac_eq]) _, Measure.ae_smul_measure (by
      simp only [ae_dirac_eq, Filter.eventually_pure]; exact sqrt_nonneg _) _⟩
  · exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  · rw [rareMix_integral h0 h1]
    have : 0 < √(3/p) := by positivity
    simp only [mul_zero, zero_add]
    positivity

theorem rareMix_bound {p : ℝ} : ∀ᵐ y ∂(rareMix p), |y| ≤ √(3/p) := by
  rw [rareMix, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩ <;>
    simp only [ae_dirac_eq, Filter.eventually_pure]
  · rw [abs_zero]; exact sqrt_nonneg _
  · exact (abs_of_nonneg (sqrt_nonneg _)).le

/-- Every law of bounded support used here is bounded. -/
theorem unimodal_bounded {ν : Measure ℝ} [SFinite ν] {C : ℝ} (hC : ∀ᵐ y ∂ν, |y| ≤ C) :
    ∀ᵐ x ∂(unimodalLaw ν), |x| ≤ C := by
  rw [unimodalLaw, ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  have a : ∀ᵐ p ∂(uniformLaw.prod ν), |p.1| ≤ 1 := Measure.quasiMeasurePreserving_fst.ae uniform_mem
  have b : ∀ᵐ p ∂(uniformLaw.prod ν), |p.2| ≤ C := Measure.quasiMeasurePreserving_snd.ae hC
  filter_upwards [a, b] with p h1 h2
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h2

/-! ### Fourier bound for the bilateral increment -/

section Pair
variable {μF μZ : Measure ℝ}

theorem IsSymLaw.integrable_id {μ : Measure ℝ} (h : IsSymLaw μ) : Integrable (fun x : ℝ => x) μ :=
  (integrable_norm_iff (f := fun x : ℝ => x) (by fun_prop)).mp h.integrable

theorem pairLaw_cf (hF : IsSymLaw μF) (hZ : IsSymLaw μZ) (γ η t : ℝ) :
    cf (pairLaw γ η μF μZ) t = cf μF (t*γ)^2*cf μZ (t*η) := by
  have := hF.prob
  have := hZ.prob
  have b {α : Type} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P] {f : α → ℝ}
      (hf : Measurable f) : Integrable (fun a => Complex.exp (((f a : ℝ) : ℂ)*Complex.I)) P := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun a => ?_)
    · exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul
        continuous_const)).measurable.comp hf |>.aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
  -- the complex exponential factorizes over the three independent coordinates
  have key : ∫ p : ℝ × (ℝ × ℝ), Complex.exp (((t*(γ*(p.1 - p.2.1) + η*p.2.2) : ℝ) : ℂ)*Complex.I)
      ∂(μF.prod (μF.prod μZ)) = ((cf μF (t*γ)^2*cf μZ (t*η) : ℝ) : ℂ) := by
    have e (p : ℝ × (ℝ × ℝ)) :
        Complex.exp (((t*(γ*(p.1 - p.2.1) + η*p.2.2) : ℝ) : ℂ)*Complex.I) =
        Complex.exp ((((t*γ)*p.1 : ℝ) : ℂ)*Complex.I) *
          (Complex.exp ((((-(t*γ))*p.2.1 : ℝ) : ℂ)*Complex.I) *
            Complex.exp ((((t*η)*p.2.2 : ℝ) : ℂ)*Complex.I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [e]
    rw [integral_prod_mul (fun x : ℝ => Complex.exp ((((t*γ)*x : ℝ) : ℂ)*Complex.I))
      (fun q : ℝ × ℝ => Complex.exp ((((-(t*γ))*q.1 : ℝ) : ℂ)*Complex.I) *
        Complex.exp ((((t*η)*q.2 : ℝ) : ℂ)*Complex.I)),
      integral_prod_mul (fun x : ℝ => Complex.exp ((((-(t*γ))*x : ℝ) : ℂ)*Complex.I))
      (fun x : ℝ => Complex.exp ((((t*η)*x : ℝ) : ℂ)*Complex.I)),
      cexp_integral hF.symm, cexp_integral hF.symm, cexp_integral hZ.symm]
    have : cf μF (-(t*γ)) = cf μF (t*γ) := by simp [cf]
    rw [this]
    push_cast
    ring
  have h := congrArg Complex.re key
  rw [Complex.ofReal_re, ← RCLike.re_eq_complex_re, ← integral_re (b (by fun_prop))] at h
  rw [cf, pairLaw, integral_map (by fun_prop) (by fun_prop), ← h]
  congr 1
  funext p
  rw [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re]

theorem pairLaw_facts (hF : IsSymLaw μF) (hZ : IsSymLaw μZ) (γ η : ℝ) :
    IsProbabilityMeasure (pairLaw γ η μF μZ) ∧
      (pairLaw γ η μF μZ).map (fun x => -x) = pairLaw γ η μF μZ ∧
      Integrable (fun x : ℝ => |x|) (pairLaw γ η μF μZ) := by
  have := hF.prob
  have := hZ.prob
  refine ⟨⟨by rw [pairLaw, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩, ?_, ?_⟩
  · have r2 : (μF.prod μZ).map (fun q : ℝ × ℝ => (-q.1, -q.2)) = μF.prod μZ := by
      have := Measure.map_prod_map μF μZ (f := fun x => -x) (g := fun x => -x)
        (by fun_prop) (by fun_prop)
      rw [hF.symm, hZ.symm] at this
      exact this.symm
    have r3 : (μF.prod (μF.prod μZ)).map (fun p : ℝ × (ℝ × ℝ) => (-p.1, (-p.2.1, -p.2.2))) =
        μF.prod (μF.prod μZ) := by
      have := Measure.map_prod_map μF (μF.prod μZ) (f := fun x => -x)
        (g := fun q : ℝ × ℝ => (-q.1, -q.2)) (by fun_prop) (by fun_prop)
      rw [hF.symm, r2] at this
      exact this.symm
    conv_rhs => rw [pairLaw, ← r3, Measure.map_map (by fun_prop) (by fun_prop)]
    rw [pairLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    simp only [Function.comp]
    ring
  · refine (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ?_
    have a := hF.integrable_id.comp_fst (μF.prod μZ)
    have b := (hF.integrable_id.comp_fst μZ).comp_snd μF
    have c := (hZ.integrable_id.comp_snd μF).comp_snd μF
    exact (((a.sub b).const_mul γ).add (c.const_mul η)).abs

theorem scaled_mean (hZ : IsSymLaw μZ) (η : ℝ) :
    Represents (fun t => (1 - cf μZ (t*η))/t^2) (|η| * ∫ x, |x| ∂μZ) := by
  have := hZ.prob
  have h := abs_cost (P := μZ) (S := fun x => η*x) (by fun_prop)
    (by simpa only [abs_mul] using hZ.integrable.const_mul |η|)
  simp only [abs_mul, integral_const_mul] at h
  simpa only [cf, mul_assoc] using h

end Pair

/-- Scaled bilateral increment of the uniform law from two classes to three. -/
theorem scaled_increment {c : ℝ} (hc : c ≠ 0) :
    Represents (fun t => sinc (t*c)^2*(1 - sinc (t*c))/t^2) (|c| * (7/48)) := by
  have R := uniform_increment (K := 3) (by norm_num)
  rw [show 3-1 = 2 by rfl, uniform_mom_three, uniform_mom_two] at R
  have hp := abs_pos.mpr hc
  have e : (fun t => sinc (t*c)^2*(1 - sinc (t*c))/t^2) =
      fun t => |c|^2*(sinc (|c| * t)^2*(1 - sinc (|c| * t))/(|c| * t)^2) := by
    funext t
    have : sinc (|c| * t) = sinc (t*c) := by
      rcases abs_choice c with h|h <;> rw [h]
      · rw [mul_comm]
      · rw [neg_mul, sinc_neg, mul_comm]
    rw [this, mul_pow (|c|), ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
  rw [e]
  refine ⟨(scale_integrable R.integrable hp).const_mul _, ?_⟩
  rw [integral_const_mul, integral_comp_mul_left_Ioi
    (fun t => sinc t^2*(1 - sinc t)/t^2) 0 hp, mul_zero, smul_eq_mul, R.eq]
  field_simp
  ring

theorem factor_cf (t : ℝ) : cf (unimodalLaw factorMix) t = sinc (t*√3) := by
  rw [unimodal_cf factorMix_isMixing, factorMix, integral_dirac]

/-- With a uniform factor the bilateral increment is at most `7/24` in factor units, plus the
mean size of the idiosyncratic part. -/
theorem pair_increment {μZ : Measure ℝ} (hZ : IsSymLaw μZ) {γ : ℝ} (hγ : γ ≠ 0) (η : ℝ) {K : ℕ}
    (hk : 2 ≤ K) :
    mom (pairLaw γ η (unimodalLaw factorMix) μZ) K -
      mom (pairLaw γ η (unimodalLaw factorMix) μZ) (K-1) ≤
        |γ*√3| * (7/24) + |η| * ∫ x, |x| ∂μZ := by
  have hF := unimodal_isSymLaw factorMix_isMixing
  obtain ⟨p1, p2, p3⟩ := pairLaw_facts hF hZ γ η
  have hc : γ*√3 ≠ 0 := mul_ne_zero hγ (by positivity)
  set P := pairLaw γ η (unimodalLaw factorMix) μZ with hP
  have H := mom_cost p2 p3 K
  have J := mom_cost p2 p3 (K-1)
  have A := scaled_increment hc
  have B := scaled_mean hZ η
  have := hZ.prob
  refine le_of_mul_le_mul_right ?_ scale_pos
  have e1 : (mom P K - mom P (K-1))*scale =
      ∫ t in ray, ((1 - cf P t^K)/t^2 - (1 - cf P t^(K-1))/t^2) := by
    rw [integral_sub H.integrable J.integrable, H.eq, J.eq]; ring
  have e2 : (|γ*√3| * (7/24) + |η| * ∫ x, |x| ∂μZ)*scale =
      ∫ t in ray, (2*(sinc (t*(γ*√3))^2*(1 - sinc (t*(γ*√3)))/t^2) + (1 - cf μZ (t*η))/t^2) := by
    rw [integral_add (A.integrable.const_mul 2) B.integrable, integral_const_mul, A.eq, B.eq]
    ring
  rw [e1, e2]
  refine setIntegral_mono_on (H.integrable.sub J.integrable)
    ((A.integrable.const_mul 2).add B.integrable) measurableSet_Ioi fun t _ => ?_
  have c := pairLaw_cf hF hZ γ η t
  rw [factor_cf, mul_assoc] at c
  rw [← sub_div, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨z0, z1⟩ := cf_range (μ := μZ) (t*η)
  have f1 := sinc_le_one (t*(γ*√3))
  have f0 := neg_one_le_sinc (t*(γ*√3))
  generalize sinc (t*(γ*√3)) = f at *
  generalize cf μZ (t*η) = z at *
  rw [← hP] at c
  rw [c]
  have g0 : 0 ≤ f^2 := sq_nonneg f
  have g1 : f^2 ≤ 1 := by nlinarith
  have x1 : f^2*z ≤ 1 := by nlinarith
  have ax : |f^2*z| ≤ f^2 := by
    rw [abs_mul, abs_of_nonneg g0]
    exact mul_le_of_le_one_right g0 (abs_le.mpr ⟨z0, z1⟩)
  -- raising to a power `K-1 ≥ 1` does not increase the size
  have pw : (f^2*z)^(K-1) ≤ f^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    refine (pow_le_pow_of_le_one (abs_nonneg _) (ax.trans g1) (by omega : 1 ≤ K-1)).trans ?_
    rwa [pow_one]
  have step : (f^2*z)^K = (f^2*z)^(K-1)*(f^2*z) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [step]
  have m1 := mul_le_mul_of_nonneg_right pw (sub_nonneg.mpr x1)
  have m2 : f^2*(1 - f^2) ≤ 2*(f^2*(1-f)) := by
    have : 0 ≤ f^2*(1-f)^2 := by positivity
    nlinarith
  have m3 : f^2*f^2*(1-z) ≤ 1*(1-z) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  linarith

/-- Conditional Jensen: dealer `i`'s own factor survives multilateral netting. -/
theorem cleared_lower {μF μZ : Measure ℝ} (hF : IsSymLaw μF) (hZ : IsSymLaw μZ) (γ η : ℝ)
    (M : ℕ) : (M:ℝ)*(|γ| * ∫ x, |x| ∂μF) ≤ clearedFactor γ η μF μZ M := by
  have := hF.prob
  have := hZ.prob
  have mean {μ : Measure ℝ} (h : IsSymLaw μ) : ∫ x, x ∂μ = 0 := by
    have e : ∫ x, x ∂(μ.map fun x => -x) = ∫ x, -x ∂μ := integral_map (by fun_prop) (by fun_prop)
    rw [h.symm, integral_neg] at e
    linarith
  have i1 : Integrable (fun q : ℝ × ℝ => q.1) (μF.prod μZ) := hF.integrable_id.comp_fst μZ
  have i2 : Integrable (fun q : ℝ × ℝ => q.2) (μF.prod μZ) := hZ.integrable_id.comp_snd μF
  let S : (Fin M → ℝ × ℝ) → ℝ := fun y => ∑ j, (-γ*(y j).1 + η*(y j).2)
  have it (j : Fin M) : Integrable (fun y : Fin M → ℝ × ℝ => -γ*(y j).1 + η*(y j).2)
      (Measure.pi fun _ => μF.prod μZ) :=
    integrable_comp_eval (μ := fun _ => μF.prod μZ) (i := j)
      (f := fun q : ℝ × ℝ => -γ*q.1 + η*q.2) ((i1.const_mul (-γ)).add (i2.const_mul η))
  have iS : Integrable S (Measure.pi fun _ => μF.prod μZ) := integrable_finsetSum _ fun j _ => it j
  have m0 : ∫ q : ℝ × ℝ, (-γ*q.1 + η*q.2) ∂(μF.prod μZ) = 0 := by
    have a : ∫ q : ℝ × ℝ, q.1 ∂(μF.prod μZ) = 0 := by
      rw [integral_prod _ i1]; simpa using mean hF
    have b : ∫ q : ℝ × ℝ, q.2 ∂(μF.prod μZ) = 0 := by
      rw [integral_prod _ i2]; simpa using mean hZ
    rw [integral_add (i1.const_mul (-γ)) (i2.const_mul η), integral_const_mul,
      integral_const_mul, a, b]
    ring
  have mS : ∫ y, S y ∂(Measure.pi fun _ => μF.prod μZ) = 0 := by
    rw [integral_finsetSum _ fun j _ => it j]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := integral_comp_eval (μ := fun _ : Fin M => μF.prod μZ) (i := j)
      (f := fun q : ℝ × ℝ => -γ*q.1 + η*q.2) (by fun_prop)
    rw [this, m0]
  have e (p : ℝ × (Fin M → ℝ × ℝ)) :
      ∑ j, (γ*(p.1 - (p.2 j).1) + η*(p.2 j).2) = M*γ*p.1 + S p.2 := by
    simp only [S, mul_sub, sub_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, neg_mul,
      Finset.sum_neg_distrib]
    ring
  have full : Integrable (fun p : ℝ × (Fin M → ℝ × ℝ) => M*γ*p.1 + S p.2)
      (μF.prod (Measure.pi fun _ => μF.prod μZ)) :=
    ((hF.integrable_id.comp_fst _).const_mul (M*γ)).add (iS.comp_snd μF)
  rw [clearedFactor]
  simp only [e]
  rw [integral_prod _ full.abs, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((hF.integrable.const_mul |γ|).const_mul (M:ℝ))
    full.abs.integral_prod_left fun x => ?_
  have J := abs_integral_le_integral_abs (μ := Measure.pi fun _ : Fin M => μF.prod μZ)
    (f := fun y => M*γ*x + S y)
  rw [integral_add (integrable_const _) iS, mS, integral_const, probReal_univ, one_smul, add_zero,
    abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)] at J
  simpa only [mul_assoc] using J

/-- **No distribution-free guarantee with a common factor across dealers.** For every
`γ ≠ 0`, every `η` and every `K ≥ 2` there is one pair of bounded symmetric unimodal laws
with unit variance for which clearing is harmful at every dealer count `M ≥ 1`. -/
theorem common_factor_impossibility {γ : ℝ} (hγ : γ ≠ 0) (η : ℝ) {K : ℕ} (hk : 2 ≤ K) :
    ∃ μF μZ : Measure ℝ, IsUnimodalLaw μF ∧ IsUnimodalLaw μZ ∧
      (∃ C, (∀ᵐ x ∂μF, |x| ≤ C) ∧ ∀ᵐ x ∂μZ, |x| ≤ C) ∧
      ∫ x, x^2 ∂μF = 1 ∧ ∫ x, x^2 ∂μZ = 1 ∧
      ∀ M : ℕ, 1 ≤ M → factorGain γ η μF μZ K M < 0 := by
  have s3 : (0:ℝ) < √3 := by positivity
  have g := abs_pos.mpr hγ
  -- choose the activity probability small relative to the loading ratio
  set r : ℝ := |γ| / (|η| + 1) with hr
  have r0 : 0 < r := by positivity
  obtain ⟨q, q0, q1, q2⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1/2 ∧ q ≤ r/6 :=
    ⟨min (1/2) (r/6), by positivity, min_le_left _ _, min_le_right _ _⟩
  have p0 : 0 < q^2 := by positivity
  have p1 : q^2 < 1 := by nlinarith
  have hZm := rareMix_isMixing p0 p1
  have hFm := factorMix_isMixing
  have hF := unimodal_isSymLaw hFm
  have hZ := unimodal_isSymLaw hZm
  have := hFm.prob
  have := hZm.prob
  have bF : ∀ᵐ y ∂factorMix, |y| ≤ √3 := by
    simp [factorMix, ae_dirac_eq, abs_of_pos s3]
  have root : √(3/q^2) = √3/q := by rw [sqrt_div (by norm_num), sqrt_sq q0.le]
  have mZ : ∫ x, |x| ∂(unimodalLaw (rareMix (q^2))) = √3*q/2 := by
    rw [unimodal_abs hZm, rareMix_integral p0 p1, root]
    field_simp
    ring
  have mF : ∫ x, |x| ∂(unimodalLaw factorMix) = √3/2 := by
    rw [unimodal_abs hFm, factorMix, integral_dirac]
  refine ⟨_, _, ⟨_, hFm, rfl⟩, ⟨_, hZm, rfl⟩, ⟨max √3 √(3/q^2), ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (unimodal_bounded bF).mono fun x hx => hx.trans (le_max_left _ _)
  · exact (unimodal_bounded rareMix_bound).mono fun x hx => hx.trans (le_max_right _ _)
  · rw [unimodal_variance hFm bF, factorMix, integral_dirac, sq_sqrt (by norm_num)]
    norm_num
  · rw [unimodal_variance hZm rareMix_bound, rareMix_integral p0 p1, sq_sqrt (by positivity)]
    field_simp
    ring
  · intro M hM
    have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
    have U := pair_increment hZ hγ η hk
    have L := cleared_lower hF hZ γ η M
    rw [mZ, abs_mul, abs_of_pos s3] at U
    rw [mF] at L
    have small : |η| * (√3*q/2) ≤ |γ| * √3/12 := by
      have a : |η| * q ≤ |γ| / 6 := by
        calc |η| * q ≤ (|η| + 1)*(r/6) :=
              mul_le_mul (by linarith) q2 q0.le (by positivity)
          _ = |γ| / 6 := by rw [hr]; field_simp
      nlinarith
    have hneg : mom (pairLaw γ η (unimodalLaw factorMix) (unimodalLaw (rareMix (q^2)))) K -
        mom (pairLaw γ η (unimodalLaw factorMix) (unimodalLaw (rareMix (q^2)))) (K-1) <
          |γ| * (√3/2) := by
      have : 0 < |γ| * √3 := by positivity
      linarith
    rw [factorGain]
    linarith [mul_lt_mul_of_pos_left hneg (by linarith : (0:ℝ) < M)]

end DuffieZhu
