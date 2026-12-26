module
public import DuffieZhu.TailLoss
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public noncomputable section

/-! ## The value of the Fourier normalization and moments of uniform sums

`scale = ∫₀^∞ (1 - cos t)/t² dt = π/2`, obtained from an exponential variable, for which the
characteristic function gives the integral of `1/(1+t²)`. -/

namespace DuffieZhu
open Real MeasureTheory Set

/-- The unit exponential law. -/
def expLaw : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (exp (-x))

theorem expLaw_integral (f : ℝ → ℝ) : ∫ x, f x ∂expLaw = ∫ x in Ioi (0:ℝ), exp (-x)*f x := by
  rw [expLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

instance expLaw_prob : IsProbabilityMeasure expLaw := by
  constructor
  rw [expLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Filter.Eventually.of_forall fun x => (exp_pos _).le), integral_exp_neg_Ioi_zero]
  simp

theorem expLaw_cos (t : ℝ) : ∫ x, cos (t*x) ∂expLaw = 1/(1+t^2) := by
  rw [expLaw_integral]
  have h := integral_exp_mul_complex_Ioi (a := (-1 + t*Complex.I)) (by simp) 0
  have i := integrableOn_exp_mul_complex_Ioi (a := (-1 + t*Complex.I)) (by simp) 0
  have h' := congrArg Complex.re h
  rw [← RCLike.re_eq_complex_re, ← integral_re i] at h'
  have e (x : ℝ) : RCLike.re (Complex.exp ((-1 + t*Complex.I)*x)) = exp (-x)*cos (t*x) := by
    rw [RCLike.re_eq_complex_re, Complex.exp_re]
    simp
  simp only [e] at h'
  rw [h', RCLike.re_eq_complex_re]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.div_re, Complex.neg_re,
    Complex.one_re, Complex.neg_im, Complex.one_im, Complex.normSq_apply]
  simp
  ring

theorem expLaw_mean : Integrable (fun x : ℝ => |x|) expLaw ∧ ∫ x, |x| ∂expLaw = 1 := by
  have g := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  have e : EqOn (fun x : ℝ => exp (-x)*x^((2:ℝ)-1)) (fun x => exp (-x)*|x|) (Ioi 0) := fun x hx => by
    simp only
    rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, abs_of_pos hx]
  have v : ∫ x, |x| ∂expLaw = 1 := by
    rw [expLaw_integral, ← setIntegral_congr_fun measurableSet_Ioi e,
      ← Real.Gamma_eq_integral (by norm_num)]
    norm_num
  refine ⟨?_, v⟩
  by_contra hh
  rw [integral_undef hh] at v
  exact zero_ne_one v

/-- The Fourier normalization is `π/2`. -/
theorem scale_eq : scale = π/2 := by
  have h := (abs_cost (P := expLaw) (S := fun x => x) measurable_id expLaw_mean.1).eq
  rw [expLaw_mean.2, one_mul] at h
  rw [← h, ← sub_zero (π/2), ← arctan_zero, ← integral_Ioi_inv_one_add_sq]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have : (t:ℝ) ≠ 0 := (show 0 < t from ht).ne'
  simp only [expLaw_cos]
  field_simp
  ring

/-! ### The first two uniform moments -/

theorem uniform_mom_one : mom uniformLaw 1 = 1/2 := by
  rw [mom_one uniform_neg uniform_isSymLaw.integrable, uniform_abs]

theorem uniform_shift {x : ℝ} (hx : |x| ≤ 1) : ∫ u, |x + u| ∂uniformLaw = (1 + x^2)/2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have c : Continuous fun u : ℝ => |x + u| := by fun_prop
  rw [uniform_integral, ← intervalIntegral.integral_add_adjacent_intervals (b := -x)
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  have e₁ : ∫ u in (-1:ℝ)..(-x), |x+u| = ∫ u in (-1:ℝ)..(-x), -(x+u) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le (by linarith)] at hu; exact abs_of_nonpos (by linarith [hu.2])
  have e₂ : ∫ u in (-x)..(1:ℝ), |x+u| = ∫ u in (-x)..(1:ℝ), (x+u) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le (by linarith)] at hu; exact abs_of_nonneg (by linarith [hu.1])
  have p (a b : ℝ) : ∫ u in a..b, (x+u) = x*(b-a) + (b^2-a^2)/2 := by
    rw [intervalIntegral.integral_add (by simp) (by simp), intervalIntegral.integral_const,
      integral_id, smul_eq_mul]
    ring
  rw [e₁, e₂, intervalIntegral.integral_neg, p, p]
  ring

theorem uniform_sq : ∫ u, u^2 ∂uniformLaw = 1/3 := by
  rw [uniform_integral, integral_pow]; norm_num

theorem uniform_mom_two : mom uniformLaw 2 = 2/3 := by
  have S := uniform_isSymLaw
  have P2 : Integrable (fun p : ℝ × ℝ => |p.1 + p.2|) (uniformLaw.prod uniformLaw) := by
    have h : Integrable (fun x : ℝ => x) uniformLaw :=
      (integrable_norm_iff (f := fun x : ℝ => x) (by fun_prop)).mp S.integrable
    exact ((h.comp_fst uniformLaw).add (h.comp_snd uniformLaw)).abs
  have R := abs_cost (P := uniformLaw.prod uniformLaw) (S := fun p => p.1 + p.2) (by fun_prop) P2
  have ec (t : ℝ) : ∫ p : ℝ × ℝ, cos (t*(p.1+p.2)) ∂(uniformLaw.prod uniformLaw) =
      cf uniformLaw t^2 := by
    rw [integral_prod _ (Integrable.of_bound (by fun_prop) 1
      (Filter.Eventually.of_forall fun p => abs_cos_le_one _))]
    have inner (x : ℝ) : ∫ y, cos (t*(x+y)) ∂uniformLaw = cos (t*x)*cf uniformLaw t := by
      have i₁ : Integrable (fun y : ℝ => cos (t*x)*cos (t*y)) uniformLaw :=
        (cos_integrable t).const_mul _
      have i₂ : Integrable (fun y : ℝ => sin (t*x)*sin (t*y)) uniformLaw :=
        (Integrable.of_bound (by fun_prop) 1
          (Filter.Eventually.of_forall fun y => abs_sin_le_one _)).const_mul _
      simp only [mul_add, cos_add]
      rw [integral_sub i₁ i₂, integral_const_mul, integral_const_mul,
        sin_integral_zero uniform_neg, mul_zero, sub_zero, cf]
    simp only [inner]
    rw [integral_mul_const, sq]
    rfl
  simp only [ec] at R
  rw [(mom_cost S.symm S.integrable 2).unique R, integral_prod _ P2]
  have e : (fun x => ∫ y, |x + y| ∂uniformLaw) =ᵐ[uniformLaw] fun x => (1 + x^2)/2 :=
    uniform_mem.mono fun x hx => uniform_shift hx
  rw [integral_congr_ae e, integral_div, integral_add (integrable_const _)
    (Integrable.of_bound (by fun_prop) 1 (uniform_mem.mono fun x hx => by
      rw [norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx)), uniform_sq]
  norm_num

/-- `∫₀^∞ sinc(1 - sinc)/t² dt = π/12`. -/
theorem sinc_gap_integral :
    IntegrableOn (fun t => (sinc t - sinc t^2)/t^2) ray ∧
      ∫ t in ray, (sinc t - sinc t^2)/t^2 = π/12 := by
  have S := uniform_isSymLaw
  have H1 := mom_cost S.symm S.integrable 1
  have H2 := mom_cost S.symm S.integrable 2
  have e : (fun t => (sinc t - sinc t^2)/t^2) = fun t =>
      (1 - cf uniformLaw t^2)/t^2 - (1 - cf uniformLaw t^1)/t^2 := by
    funext t; rw [uniform_cf]; ring
  rw [e]
  refine ⟨H2.integrable.sub H1.integrable, ?_⟩
  rw [integral_sub H2.integrable H1.integrable, H1.eq, H2.eq, uniform_mom_one, uniform_mom_two,
    scale_eq]
  ring

end DuffieZhu
