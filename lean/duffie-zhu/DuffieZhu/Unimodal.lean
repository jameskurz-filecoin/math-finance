module
public import DuffieZhu.General
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public noncomputable section

/-! ## Symmetric unimodal laws

By Khintchine's theorem a symmetric law is unimodal exactly when it is the law of `U * Y`
with `U` uniform on `[-1,1]` and `Y ≥ 0` independent of `U`. We take this mixture as the
definition, compute its characteristic function `E sinc(tY)`, and prove the sharp-to-four-digits
floor `sinc ≥ -0.2174` from Taylor bounds with rational arithmetic. -/

namespace DuffieZhu
open Real MeasureTheory Set

/-- The uniform probability law on `[-1,1]`. -/
def uniformLaw : Measure ℝ := (2 : ENNReal)⁻¹ • volume.restrict (Icc (-1) 1)

/-- The law of `U * Y` for `U` uniform on `[-1,1]` and an independent `Y` with law `ν`. -/
def unimodalLaw (ν : Measure ℝ) : Measure ℝ := (uniformLaw.prod ν).map fun p => p.1 * p.2

/-- A mixing law: a probability law on `[0,∞)` with mean in `(0,∞)`. -/
structure IsMixing (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  nonneg : ∀ᵐ y ∂ν, 0 ≤ y
  integrable : Integrable (fun y : ℝ => y) ν
  pos : 0 < ∫ y, y ∂ν

/-- Nondegenerate symmetric unimodal laws with finite mean, in Khintchine form. -/
def IsUnimodalLaw (μ : Measure ℝ) : Prop := ∃ ν, IsMixing ν ∧ μ = unimodalLaw ν

instance uniformLaw_prob : IsProbabilityMeasure uniformLaw := by
  constructor
  rw [uniformLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num
  rw [ENNReal.inv_mul_cancel] <;> simp

theorem uniform_integral (f : ℝ → ℝ) :
    ∫ u, f u ∂uniformLaw = (∫ u in (-1:ℝ)..1, f u)/2 := by
  rw [uniformLaw, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  simp
  ring

theorem uniform_abs : ∫ u, |u| ∂uniformLaw = 1/2 := by
  have h : ∫ u in (-1:ℝ)..1, |u| = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (continuous_abs.intervalIntegrable _ _) (continuous_abs.intervalIntegrable _ _)]
    have h₁ : ∫ u in (-1:ℝ)..0, |u| = ∫ u in (-1:ℝ)..0, -u :=
      intervalIntegral.integral_congr fun u hu => by
        rw [uIcc_of_le (by norm_num)] at hu; exact abs_of_nonpos hu.2
    have h₂ : ∫ u in (0:ℝ)..1, |u| = ∫ u in (0:ℝ)..1, u :=
      intervalIntegral.integral_congr fun u hu => by
        rw [uIcc_of_le (by norm_num)] at hu; exact abs_of_nonneg hu.1
    rw [h₁, h₂, intervalIntegral.integral_neg, integral_id, integral_id]
    norm_num
  rw [uniform_integral, h]

theorem uniform_cos (z : ℝ) : ∫ u, cos (z*u) ∂uniformLaw = sinc z := by
  rw [uniform_integral]
  by_cases hz : z = 0
  · subst z; norm_num
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hz, integral_cos,
    sinc_of_ne_zero hz, smul_eq_mul]
  simp only [mul_one, mul_neg, sin_neg]
  field_simp
  ring

theorem uniform_neg : uniformLaw.map (fun x => -x) = uniformLaw := by
  have h : (volume.restrict (Icc (-1:ℝ) 1)).map (fun x => -x) = volume.restrict (Icc (-1) 1) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (measurableSet_Icc (a := (-1:ℝ)) (b := 1))
    simpa using this.map_eq
  rw [uniformLaw, Measure.map_smul, h]
  fun_prop

theorem uniform_mem : ∀ᵐ u ∂uniformLaw, |u| ≤ 1 := by
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact abs_le.mpr hu

section Mixture
variable {ν : Measure ℝ}

theorem unimodal_integral [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun p : ℝ × ℝ => f (p.1*p.2)) (uniformLaw.prod ν)) :
    ∫ x, f x ∂(unimodalLaw ν) = ∫ y, ∫ u, f (u*y) ∂uniformLaw ∂ν := by
  rw [unimodalLaw, integral_map (by fun_prop) hf.aestronglyMeasurable]
  exact integral_prod_symm _ hi

theorem unimodal_abs_integrable (hν : IsMixing ν) :
    Integrable (fun p : ℝ × ℝ => |p.1*p.2|) (uniformLaw.prod ν) := by
  have := hν.prob
  have hu : Integrable (fun u : ℝ => |u|) uniformLaw :=
    Integrable.of_bound (by fun_prop) 1 (uniform_mem.mono fun u hu => by simpa using hu)
  simpa only [abs_mul] using hu.mul_prod hν.integrable.abs

theorem unimodal_prob (hν : IsMixing ν) : IsProbabilityMeasure (unimodalLaw ν) := by
  have := hν.prob
  exact ⟨by rw [unimodalLaw, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

/-- `E|UY| = E Y / 2`. -/
theorem unimodal_abs (hν : IsMixing ν) :
    ∫ x, |x| ∂(unimodalLaw ν) = (∫ y, y ∂ν)/2 := by
  have := hν.prob
  rw [unimodal_integral (by fun_prop) (unimodal_abs_integrable hν), ← integral_div]
  apply integral_congr_ae
  filter_upwards [hν.nonneg] with y hy
  simp only [abs_mul, integral_mul_const, uniform_abs, abs_of_nonneg hy]
  ring

theorem unimodal_neg [SFinite ν] :
    (unimodalLaw ν).map (fun x => -x) = unimodalLaw ν := by
  have e : (uniformLaw.prod ν).map (fun p : ℝ × ℝ => (-p.1, p.2)) = uniformLaw.prod ν := by
    have := Measure.map_prod_map uniformLaw ν (f := fun x => -x) (g := fun y => y)
      (by fun_prop) (by fun_prop)
    rw [uniform_neg, Measure.map_id'] at this
    exact this.symm
  conv_rhs => rw [unimodalLaw, ← e, Measure.map_map (by fun_prop) (by fun_prop)]
  rw [unimodalLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp

/-- Every Khintchine mixture is a nondegenerate symmetric integrable law. -/
theorem unimodal_isSymLaw (hν : IsMixing ν) : IsSymLaw (unimodalLaw ν) := by
  have := hν.prob
  refine ⟨unimodal_prob hν, unimodal_neg, ?_, ?_⟩
  · exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr (unimodal_abs_integrable hν)
  · rw [unimodal_abs hν]; exact half_pos hν.pos

/-- The characteristic function of a symmetric unimodal law is `E sinc(tY)`. -/
theorem unimodal_cf (hν : IsMixing ν) (t : ℝ) :
    cf (unimodalLaw ν) t = ∫ y, sinc (t*y) ∂ν := by
  have := hν.prob
  rw [cf, unimodal_integral (f := fun x => cos (t*x)) (by fun_prop)
    (Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p => abs_cos_le_one _))]
  congr 1
  funext y
  rw [← uniform_cos]
  congr 1
  funext u
  ring_nf

theorem sinc_mix_integrable [IsProbabilityMeasure ν] (t : ℝ) :
    Integrable (fun y => sinc (t*y)) ν :=
  Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y => abs_sinc_le_one _)

end Mixture

/-! ### The floor of sinc -/

theorem sin_floor {z : ℝ} (hz : 0 ≤ z) : -(1087/5000*z) ≤ sin z := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  rcases le_total z π with h|h
  · linarith [sin_nonneg_of_nonneg_of_le_pi hz h]
  rcases le_total 5 z with h5|h5
  · linarith [neg_one_le_sin z]
  obtain ⟨δ, rfl⟩ : ∃ δ, z = δ + 3*π/2 := ⟨z - 3*π/2, by ring⟩
  have e : sin (δ + 3*π/2) = -cos δ := by
    rw [show δ + 3*π/2 = δ + π + π/2 by ring, sin_add_pi_div_two, cos_add_pi]
  rw [e]
  rcases le_total |δ| 1 with hd|hd
  · have B := (abs_le.mp (cos_bound hd)).2
    have h4 : |δ|^4 = δ^4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [h4] at B
    obtain ⟨l, r⟩ := abs_le.mp hd
    rcases le_total (δ^2) (1/4) with q|q
    · nlinarith [sq_nonneg (δ + 0.2232), mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr q)]
    · have hq : δ^2 ≤ 1 := by nlinarith
      rcases le_total 0 δ with s|s
      · nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hq)]
      · have : δ ≤ -1/2 := by nlinarith
        nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hq)]
  · have hs : δ ≤ -1 := by
      rcases le_abs.mp hd with q|q <;> linarith
    have : cos δ ≤ cos 1 := by
      rw [← cos_neg δ]
      exact cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
    linarith [cos_one_le]

/-- `sinc z ≥ -0.2174` for every real `z`. The true minimum is `-0.21723…`. -/
theorem sinc_floor (z : ℝ) : -(1087/5000) ≤ sinc z := by
  wlog hz : 0 < z generalizing z
  · rcases eq_or_lt_of_le (not_lt.mp hz) with rfl|h
    · norm_num
    · simpa using this (-z) (by linarith)
  rw [sinc_of_ne_zero hz.ne', le_div_iff₀ hz]
  linarith [sin_floor hz.le]

/-- Every symmetric unimodal law has characteristic function at least `-0.2174`. -/
theorem unimodal_cf_floor {ν : Measure ℝ} (hν : IsMixing ν) (t : ℝ) :
    -0.2174 ≤ cf (unimodalLaw ν) t := by
  have := hν.prob
  rw [unimodal_cf hν]
  have H := integral_mono (integrable_const _) (sinc_mix_integrable (ν := ν) t)
    fun y => sinc_floor (t*y)
  norm_num at H ⊢
  exact H

/-! ### Examples of the two classes -/

/-- The point mass at one is the mixing law of the uniform law. -/
theorem dirac_isMixing : IsMixing (Measure.dirac 1) :=
  ⟨inferInstance, by simp [ae_dirac_eq], integrable_dirac (by simp), by simp⟩

theorem uniform_isUnimodal : IsUnimodalLaw uniformLaw := by
  refine ⟨Measure.dirac 1, dirac_isMixing, ?_⟩
  rw [unimodalLaw, Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
  have : ((fun p : ℝ × ℝ => p.1 * p.2) ∘ fun x => (x, 1)) = fun x => x := by funext x; simp
  rw [this, Measure.map_id']

theorem uniform_cf (t : ℝ) : cf uniformLaw t = sinc t := uniform_cos t

theorem uniform_isSymLaw : IsSymLaw uniformLaw := by
  obtain ⟨ν, hν, e⟩ := uniform_isUnimodal
  exact e ▸ unimodal_isSymLaw hν

theorem IsUnimodalLaw.isSymLaw {μ : Measure ℝ} (h : IsUnimodalLaw μ) : IsSymLaw μ := by
  obtain ⟨ν, hν, rfl⟩ := h
  exact unimodal_isSymLaw hν

/-- Centered nondegenerate Gaussian laws are symmetric integrable laws. -/
theorem gaussian_isSymLaw {v : NNReal} (hv : v ≠ 0) :
    IsSymLaw (ProbabilityTheory.gaussianReal 0 v) := by
  have hi : Integrable (fun x : ℝ => |x|) (ProbabilityTheory.gaussianReal 0 v) :=
    ((ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl).abs
  refine ⟨inferInstance, ?_, hi, ?_⟩
  · simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)
  · have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) hv
    refine (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) hi).mpr ?_
    have e : Function.support (fun x : ℝ => |x|) = {0}ᶜ := by ext x; simp
    rw [e, measure_compl (measurableSet_singleton _) (measure_ne_top _ _)]
    simp

end DuffieZhu
