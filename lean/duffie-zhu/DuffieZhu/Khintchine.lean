module
public import DuffieZhu.Sharpness

@[expose] public noncomputable section

/-! ## Decreasing densities are Khintchine mixtures

A probability law with an even density that is nonincreasing on `(0,∞)` and has finite mean
is the law of `U * Y`. The mixing variable `Y` is the half-width of a random superlevel set
of the density. This covers the Gaussian, Laplace, triangular and Student laws with finite
mean, and shows that `IsUnimodalLaw` contains every law that is unimodal in the usual sense
and absolutely continuous. -/

namespace DuffieZhu
open Real MeasureTheory Set

/-- Half-width of the superlevel set of `f` at height `u`. -/
def halfWidth (f : ℝ → ℝ) (u : ℝ) : ℝ := (volume {x : ℝ | 0 < x ∧ u < f x}).toReal

/-- The law of the half-width of a random superlevel set. -/
def widthLaw (f : ℝ → ℝ) : Measure ℝ :=
  ((volume.restrict (Ioi 0)).withDensity fun u => ENNReal.ofReal (2*halfWidth f u)).map
    (halfWidth f)

theorem halfWidth_nonneg (f : ℝ → ℝ) (u : ℝ) : 0 ≤ halfWidth f u := ENNReal.toReal_nonneg

/-- Rescaling the uniform law on `[-1,1]` to `[-r,r]`. -/
theorem uniform_rescale {r : ℝ} (hr : 0 ≤ r) (S : Set ℝ) :
    ENNReal.ofReal (2*r) * uniformLaw {v | v*r ∈ S} = volume (S ∩ Icc (-r) r) := by
  rcases hr.eq_or_lt with rfl|h
  · have : volume (S ∩ Icc (-0:ℝ) 0) = 0 :=
      measure_mono_null inter_subset_right (by simp)
    rw [this]; simp
  have e : {v | v*r ∈ S} ∩ Icc (-1) 1 = (fun v => v*r) ⁻¹' (S ∩ Icc (-r) r) := by
    ext v
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_preimage]
    refine and_congr_right fun _ => ⟨fun ⟨a, b⟩ => ⟨?_, ?_⟩, fun ⟨a, b⟩ => ⟨?_, ?_⟩⟩ <;> nlinarith
  rw [uniformLaw, smul_apply, Measure.restrict_apply' measurableSet_Icc, e,
    Real.volume_preimage_mul_right h.ne', smul_eq_mul, abs_of_pos (inv_pos.mpr h), ← mul_assoc,
    ← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos h]
  have a : ENNReal.ofReal 2 = 2 := by simp
  have b : ENNReal.ofReal r ≠ 0 := by simpa using h
  have c : (2:ENNReal)*ENNReal.ofReal r*2⁻¹*(ENNReal.ofReal r)⁻¹ = 1 := by
    calc _ = (2*2⁻¹)*(ENNReal.ofReal r*(ENNReal.ofReal r)⁻¹) := by ring
      _ = 1 := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
          ENNReal.mul_inv_cancel b ENNReal.ofReal_ne_top, one_mul]
  rw [a, c, one_mul]

section Density
variable {f : ℝ → ℝ} (hfm : Measurable f) (hfe : ∀ x, f (-x) = f x)
  (hfa : AntitoneOn f (Ioi 0))
include hfm

theorem halfWidth_measurable : Measurable (halfWidth f) := by
  have : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.1 < f p.2} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_fst (hfm.comp measurable_snd))
  exact (measurable_measure_prodMk_left this).ennreal_toReal

/-- Superlevel sets at positive heights have finite measure. -/
theorem superlevel_finite [IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x))]
    {u : ℝ} (hu : 0 < u) : volume {x : ℝ | 0 < x ∧ u < f x} < ⊤ := by
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    have := measure_univ (μ := volume.withDensity fun x => ENNReal.ofReal (f x))
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have m := mul_meas_ge_le_lintegral (μ := volume) (f := fun x => ENNReal.ofReal (f x))
    (by fun_prop) (ENNReal.ofReal u)
  rw [h1] at m
  have s : {x : ℝ | 0 < x ∧ u < f x} ⊆ {x | ENNReal.ofReal u ≤ ENNReal.ofReal (f x)} :=
    fun x hx => ENNReal.ofReal_le_ofReal hx.2.le
  refine (measure_mono s).trans_lt ?_
  by_contra! q
  rw [top_le_iff.mp q, ENNReal.mul_top (by simpa using hu)] at m
  exact absurd m (by simp)

include hfe hfa in
/-- The superlevel set at height `u` is the interval `[-r,r]` up to its endpoints and zero. -/
theorem superlevel_interval
    [IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x))]
    {u : ℝ} (hu : 0 < u) (S : Set ℝ) :
    volume (S ∩ Icc (-halfWidth f u) (halfWidth f u)) = volume (S ∩ {x | u < f x}) := by
  have fin := superlevel_finite hfm hu
  have even_abs (x : ℝ) : f |x| = f x := by
    rcases abs_choice x with h|h <;> rw [h]
    exact hfe x
  -- strictly inside the half-width the density exceeds the height
  have inside (x : ℝ) (h0 : x ≠ 0) (h : |x| < halfWidth f u) : u < f x := by
    by_contra! q
    have hx := abs_pos.mpr h0
    have : {y : ℝ | 0 < y ∧ u < f y} ⊆ Ioc 0 |x| := fun y hy => ⟨hy.1, by
      by_contra! r
      have := hfa (show |x| ∈ Ioi 0 from hx) (show y ∈ Ioi 0 from hy.1) r.le
      rw [even_abs] at this
      linarith [hy.2]⟩
    have := ENNReal.toReal_mono (by simp) (measure_mono (μ := volume) this)
    rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx.le] at this
    exact absurd h (not_lt.mpr this)
  have outside (x : ℝ) (h0 : x ≠ 0) (h : u < f x) : |x| ≤ halfWidth f u := by
    have hx := abs_pos.mpr h0
    have : Ioc 0 |x| ⊆ {y : ℝ | 0 < y ∧ u < f y} := fun y hy => ⟨hy.1, by
      have := hfa (show y ∈ Ioi 0 from hy.1) (show |x| ∈ Ioi 0 from hx) hy.2
      rw [even_abs] at this
      linarith⟩
    have := ENNReal.toReal_mono fin.ne (measure_mono (μ := volume) this)
    rwa [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx.le] at this
  have null : volume ({0, halfWidth f u, -halfWidth f u} : Set ℝ) = 0 :=
    (Set.toFinite _).measure_zero _
  refine measure_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with x hx
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨x0, x1, x2⟩ := hx
  refine and_congr_right fun _ => ⟨fun h => inside x x0 ?_, fun h => ?_⟩
  · refine lt_of_le_of_ne (abs_le.mpr h) fun e => ?_
    rcases abs_choice x with q|q <;> rw [q] at e
    · exact x1 e
    · exact x2 (by linarith)
  · exact abs_le.mp (outside x x0 h)

include hfe hfa in
theorem widthLaw_mixture [IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x))]
    [SFinite (widthLaw f)] :
    unimodalLaw (widthLaw f) = volume.withDensity fun x => ENNReal.ofReal (f x) := by
  have rm := halfWidth_measurable hfm
  ext S hS
  have pre : MeasurableSet ((fun p : ℝ × ℝ => p.1*p.2) ⁻¹' S) := (by fun_prop :
    Measurable fun p : ℝ × ℝ => p.1*p.2) hS
  rw [unimodalLaw, Measure.map_apply (by fun_prop) hS, Measure.prod_apply_symm pre]
  have gm : Measurable fun y : ℝ => uniformLaw ((fun x => (x, y)) ⁻¹'
      ((fun p : ℝ × ℝ => p.1*p.2) ⁻¹' S)) := measurable_measure_prodMk_right pre
  rw [widthLaw, lintegral_map gm rm]
  refine (lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi 0))
    (f := fun u => ENNReal.ofReal (2*halfWidth f u)) (by fun_prop) (gm.comp rm)).trans ?_
  have step : ∫⁻ u in Ioi (0:ℝ), ((fun u => ENNReal.ofReal (2*halfWidth f u)) *
      ((fun y : ℝ => uniformLaw ((fun x => (x, y)) ⁻¹' ((fun p : ℝ × ℝ => p.1*p.2) ⁻¹' S))) ∘
        halfWidth f)) u =
      ∫⁻ u in Ioi (0:ℝ), ∫⁻ x, S.indicator (fun x => {x | u < f x}.indicator 1 x) x := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have a := uniform_rescale (halfWidth_nonneg f u) S
    rw [superlevel_interval hfm hfe hfa hu S] at a
    have lev : MeasurableSet {x | u < f x} := measurableSet_lt measurable_const hfm
    rw [lintegral_indicator hS, lintegral_indicator_one lev, Measure.restrict_apply lev,
      inter_comm]
    exact a
  rw [step, lintegral_lintegral_swap]
  · rw [withDensity_apply _ hS, ← lintegral_indicator hS]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
      have : (fun u => {x | u < f x}.indicator (1 : ℝ → ENNReal) x) =
          (Iio (f x)).indicator 1 := by
        funext u
        by_cases h : u < f x
        · rw [indicator_of_mem (show x ∈ {x | u < f x} from h),
            indicator_of_mem (show u ∈ Iio (f x) from h)]; rfl
        · rw [indicator_of_notMem (show x ∉ {x | u < f x} from h),
            indicator_of_notMem (show u ∉ Iio (f x) from h)]
      rw [this, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
        inter_comm, Ioi_inter_Iio, Real.volume_Ioo, sub_zero]
    · simp [indicator_of_notMem hx]
  · have m : MeasurableSet {p : ℝ × ℝ | p.2 ∈ S ∧ p.1 < f p.2} :=
      (measurable_snd hS).inter (measurableSet_lt measurable_fst (hfm.comp measurable_snd))
    have e : (Function.uncurry fun u x => S.indicator (fun x => {x | u < f x}.indicator
        (1 : ℝ → ENNReal) x) x) = {p : ℝ × ℝ | p.2 ∈ S ∧ p.1 < f p.2}.indicator 1 := by
      funext p
      by_cases h1 : p.2 ∈ S <;> by_cases h2 : p.1 < f p.2 <;>
        simp [Function.uncurry, indicator, h1, h2]
    rw [e]
    exact (measurable_one.indicator m).aemeasurable

end Density

/-- **Khintchine's theorem for densities.** Every probability law with an even density that is
nonincreasing on `(0,∞)` and has finite mean is a symmetric unimodal law in mixture form. -/
theorem density_isUnimodal {f : ℝ → ℝ} (hfm : Measurable f)
    (hfe : ∀ x, f (-x) = f x) (hfa : AntitoneOn f (Ioi 0))
    (hp : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)))
    (hm : Integrable (fun x : ℝ => |x|) (volume.withDensity fun x => ENNReal.ofReal (f x))) :
    IsUnimodalLaw (volume.withDensity fun x => ENNReal.ofReal (f x)) := by
  have rm := halfWidth_measurable hfm
  have sf : SFinite (widthLaw f) := by unfold widthLaw; infer_instance
  have E := widthLaw_mixture hfm hfe hfa
  set μ := volume.withDensity fun x => ENNReal.ofReal (f x) with hμ
  have nn : ∀ᵐ y ∂(widthLaw f), 0 ≤ y := by
    rw [widthLaw, ae_map_iff rm.aemeasurable measurableSet_Ici]
    exact Filter.Eventually.of_forall fun u => halfWidth_nonneg f u
  -- total mass: test the mixture identity on the whole line
  have prob : IsProbabilityMeasure (widthLaw f) := by
    refine ⟨?_⟩
    have : unimodalLaw (widthLaw f) univ = 1 := by rw [E]; exact measure_univ
    rw [unimodalLaw, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      preimage_univ, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at this
    exact this
  -- first moment, from the product structure
  have int2 : Integrable (fun p : ℝ × ℝ => |p.1*p.2|) (uniformLaw.prod (widthLaw f)) := by
    rw [← E, unimodalLaw] at hm
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hm
  have mean : Integrable (fun y : ℝ => y) (widthLaw f) := by
    have h := (integrable_prod_iff' (by fun_prop)).mp int2
    have e : (fun y => ∫ x, ‖|x*y|‖ ∂uniformLaw) = fun y : ℝ => 1/2*|y| := by
      funext y
      simp only [abs_mul, norm_eq_abs, abs_abs]
      rw [integral_mul_const, uniform_abs]
    have h2 := h.2
    rw [e] at h2
    have := h2.const_mul 2
    refine (integrable_norm_iff (f := fun x : ℝ => x) (by fun_prop)).mp (this.congr ?_)
    exact Filter.Eventually.of_forall fun y => by simp
  refine ⟨widthLaw f, ⟨prob, nn, mean, ?_⟩, E.symm⟩
  refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun h => ?_
  -- a vanishing mean would put all mass at zero, which a density excludes
  have z := (integral_eq_zero_iff_of_nonneg_ae nn mean).mp h.symm
  have z2 : ∀ᵐ x ∂μ, x = 0 := by
    rw [← E, unimodalLaw, ae_map_iff (by fun_prop) (measurableSet_singleton 0)]
    have b : ∀ᵐ p ∂(uniformLaw.prod (widthLaw f)), p.2 = 0 :=
      Measure.quasiMeasurePreserving_snd.ae z
    filter_upwards [b] with p hp
    rw [hp, mul_zero]
  have z3 : μ {0} = 0 := withDensity_absolutelyContinuous _ _ (by simp)
  have : μ univ = 0 := by
    have a : μ {0}ᶜ = 0 := z2
    rw [← union_compl_self ({0} : Set ℝ)]
    exact measure_union_null z3 a
  rw [measure_univ] at this
  exact one_ne_zero this

/-- Centered nondegenerate Gaussian laws are symmetric unimodal. -/
theorem gaussian_isUnimodal {v : NNReal} (hv : v ≠ 0) :
    IsUnimodalLaw (ProbabilityTheory.gaussianReal 0 v) := by
  have S := gaussian_isSymLaw hv
  have e : ProbabilityTheory.gaussianReal 0 v =
      volume.withDensity fun x => ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 v x) :=
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv
  have p := S.prob
  have i := S.integrable
  rw [e] at p i ⊢
  refine density_isUnimodal (ProbabilityTheory.measurable_gaussianPDFReal 0 v)
    (fun x => ?_)
    (fun x hx y _ hxy => ?_) p i
  · simp [ProbabilityTheory.gaussianPDFReal]
  · simp only [ProbabilityTheory.gaussianPDFReal, sub_zero]
    have hx' : 0 < x := hx
    have : x^2 ≤ y^2 := pow_le_pow_left₀ hx'.le hxy 2
    gcongr

/-- The Fourier comparison with its exact normalization `π/2`, for every symmetric integrable
probability law. -/
theorem gain_fourier {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : μ.map (fun x => -x) = μ)
    (hi : Integrable (fun x : ℝ => |x|) μ) {K : ℕ} (hk : 1 ≤ K) (M : ℕ) :
    IntegrableOn (fun t => ((M:ℝ)*cf μ t^(K-1)*(1 - cf μ t) - (1 - cf μ t^M))/t^2) (Ioi 0) ∧
      ∫ t in Ioi (0:ℝ), ((M:ℝ)*cf μ t^(K-1)*(1 - cf μ t) - (1 - cf μ t^M))/t^2 =
        π/2*gain μ K M := by
  have h := gain_represents hs hi hk M
  refine ⟨h.integrable, ?_⟩
  rw [mul_comm (π/2), ← scale_eq]
  exact h.eq

end DuffieZhu
