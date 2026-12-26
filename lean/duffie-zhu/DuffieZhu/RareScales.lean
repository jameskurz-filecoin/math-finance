module
public import DuffieZhu.UnequalWeights
public import DuffieZhu.CommonFactor

@[expose] public noncomputable section

/-! ## Rare exposures at many scales

The mixing density proportional to `y^(-3/2)` on `[1,B]` has a gap close to `C √t` between the
two cutoffs. The cross term of the gaps at `t` and `l t` is then `√l` times the square term up
to a bounded error, while both grow like `log B`. Activating the shock with small probability
turns this into a counterexample for every `M < 1 + 2 ∑ √l`. -/

namespace DuffieZhu
open Real MeasureTheory Set

/-! ### The self-similar profile -/

def scaleG (u : ℝ) : ℝ := (1 - sinc u)*u^(-(3/2):ℝ)

theorem gap_le_two (u : ℝ) : 1 - sinc u ≤ 5/4 := by linarith [sinc_floor u]

theorem gap_le_sq {u : ℝ} (hu : 0 ≤ u) : 1 - sinc u ≤ u^2/6 := by
  rcases hu.eq_or_lt with rfl|h
  · simp
  have := (taylor_alternate 1 u hu).2
  norm_num [sinT, Finset.sum_range_succ, Nat.factorial] at this
  rw [sinc_of_ne_zero h.ne']
  have : 1 - u^2/6 ≤ sin u/u := by rw [le_div_iff₀ h]; linarith
  linarith

theorem scaleG_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ scaleG u :=
  mul_nonneg (sub_nonneg.mpr (sinc_le_one u)) (rpow_nonneg hu _)

theorem scaleG_meas : Measurable scaleG := by unfold scaleG; fun_prop

theorem tail_rpow {c : ℝ} (hc : 0 < c) : IntegrableOn (fun u : ℝ => u^(-(3/2):ℝ)) (Ioi c) ∧
    ∫ u in Ioi c, u^(-(3/2):ℝ) = 2*c^(-(1/2):ℝ) := by
  refine ⟨integrableOn_Ioi_rpow_of_lt (by norm_num) hc, ?_⟩
  rw [integral_Ioi_rpow_of_lt (by norm_num) hc]
  norm_num
  ring

theorem half_rpow (c : ℝ) : IntegrableOn (fun u : ℝ => u^((1/2):ℝ)) (Ioc 0 c) :=
  ((continuous_rpow_const (by norm_num)).integrableOn_Icc (a := 0) (b := c)).mono_set
    Ioc_subset_Icc_self

theorem half_rpow_integral {c : ℝ} (hc : 0 ≤ c) :
    ∫ u in Ioc 0 c, u^((1/2):ℝ) = 2/3*c^((3/2):ℝ) := by
  rw [← intervalIntegral.integral_of_le hc, integral_rpow (.inl (by norm_num))]
  norm_num
  ring

theorem sq_mul_rpow {u : ℝ} (hu : 0 < u) : u^2*u^(-(3/2):ℝ) = u^((1/2):ℝ) := by
  rw [← rpow_two, ← rpow_add hu]; norm_num

theorem scaleG_small {u : ℝ} (hu : 0 < u) : scaleG u ≤ u^((1/2):ℝ)/6 := by
  rw [← sq_mul_rpow hu, scaleG]
  have := mul_le_mul_of_nonneg_right (gap_le_sq hu.le) (rpow_nonneg hu.le (-(3/2)))
  linarith

theorem scaleG_large {u : ℝ} (hu : 0 < u) : scaleG u ≤ 5/4*u^(-(3/2):ℝ) :=
  mul_le_mul_of_nonneg_right (gap_le_two u) (rpow_nonneg hu.le _)

theorem scaleG_integrable : IntegrableOn scaleG ray := by
  rw [ray, ← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · refine Integrable.mono' ((half_rpow 1).div_const 6) scaleG_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_eq_abs, abs_of_nonneg (scaleG_nonneg hu.1.le)]
    exact scaleG_small hu.1
  · refine Integrable.mono' ((tail_rpow one_pos).1.const_mul (5/4))
      scaleG_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have : 0 < u := one_pos.trans hu
    rw [norm_eq_abs, abs_of_nonneg (scaleG_nonneg this.le)]
    exact scaleG_large this

/-- The constant of the self-similar profile. -/
def scaleC : ℝ := ∫ u in ray, scaleG u

theorem scaleC_pos : 0 < scaleC := by
  refine transfer_positive (ρ := fun u => exp (-u)) (fun u _ => (exp_pos _).le)
    (by rw [ray, integral_exp_neg_Ioi_zero]; exact one_pos) scaleG_integrable fun u hu =>
      ⟨scaleG_nonneg (le_of_lt hu), fun _ => ?_⟩
  exact mul_pos (sub_pos.mpr (sinc_lt_one hu)) (rpow_pos_of_pos hu _)

/-- The truncated profile `∫₁^B (1 - sinc(ty)) y^(-3/2) dy`. -/
def profE (B t : ℝ) : ℝ := ∫ y in Ioc 1 B, (1 - sinc (t*y))*y^(-(3/2):ℝ)

theorem profE_integrand (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun y => (1 - sinc (t*y))*y^(-(3/2):ℝ)) ray ∧
      ∫ y in ray, (1 - sinc (t*y))*y^(-(3/2):ℝ) = scaleC*√t := by
  rcases ht.eq_or_lt with rfl|h
  · simp
  have e : EqOn (fun y => t^((3/2):ℝ)*scaleG (t*y))
      (fun y => (1 - sinc (t*y))*y^(-(3/2):ℝ)) ray := fun y hy => by
    have y0 : 0 < y := hy
    simp only [scaleG]
    rw [mul_rpow h.le y0.le]
    have : t^((3/2):ℝ)*t^(-(3/2):ℝ) = 1 := by rw [← rpow_add h]; norm_num
    linear_combination (1 - sinc (t*y))*y^(-(3/2):ℝ)*this
  have i : IntegrableOn (fun y => t^((3/2):ℝ)*scaleG (t*y)) ray :=
    (scale_integrable scaleG_integrable h).const_mul _
  refine ⟨i.congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_comp_mul_left_Ioi scaleG 0 h, mul_zero, smul_eq_mul]
  change t^((3/2):ℝ)*(t⁻¹*scaleC) = _
  have : t^((3/2):ℝ)*t⁻¹ = √t := by
    rw [← rpow_neg_one, ← rpow_add h, sqrt_eq_rpow]; norm_num
  rw [← this]; ring

theorem profE_nonneg {B t : ℝ} : 0 ≤ profE B t :=
  setIntegral_nonneg measurableSet_Ioc fun y hy =>
    mul_nonneg (sub_nonneg.mpr (sinc_le_one _)) (rpow_nonneg (by linarith [hy.1]) _)

theorem profE_upper {B t : ℝ} (ht : 0 ≤ t) : profE B t ≤ scaleC*√t := by
  obtain ⟨i, e⟩ := profE_integrand t ht
  rw [← e]
  refine setIntegral_mono_set i ?_ (Filter.Eventually.of_forall fun y hy =>
    lt_trans one_pos (show 1 < y from hy.1))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_nonneg (sub_nonneg.mpr (sinc_le_one _)) (rpow_nonneg (le_of_lt hy) _)

theorem profE_bound {B t : ℝ} (ht : 0 ≤ t) : profE B t ≤ 5/2 := by
  obtain ⟨i, _⟩ := profE_integrand t ht
  obtain ⟨j, e⟩ := tail_rpow one_pos
  have s : Ioc (1:ℝ) B ⊆ Ioi 1 := Ioc_subset_Ioi_self
  calc profE B t ≤ ∫ y in Ioc 1 B, 5/4*y^(-(3/2):ℝ) :=
        setIntegral_mono_on (i.mono_set (s.trans (Ioi_subset_Ioi zero_le_one)))
          ((j.mono_set s).const_mul _) measurableSet_Ioc fun y hy =>
            mul_le_mul_of_nonneg_right (gap_le_two _) (rpow_nonneg (by linarith [hy.1]) _)
    _ ≤ ∫ y in Ioi 1, 5/4*y^(-(3/2):ℝ) := by
        refine setIntegral_mono_set (j.const_mul _) ?_ (Filter.Eventually.of_forall s)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have : 0 < y := one_pos.trans hy
        positivity
    _ = 5/2 := by rw [integral_const_mul, e, one_rpow]; norm_num

theorem profE_small {B t : ℝ} (hB : 1 ≤ B) (ht : 0 ≤ t) : profE B t ≤ t^2*B^((3/2):ℝ)/9 := by
  obtain ⟨i, _⟩ := profE_integrand t ht
  have s : Ioc (1:ℝ) B ⊆ Ioc 0 B := Ioc_subset_Ioc_left zero_le_one
  calc profE B t ≤ ∫ y in Ioc 1 B, t^2/6*y^((1/2):ℝ) := by
        refine setIntegral_mono_on (i.mono_set fun y hy => one_pos.trans hy.1)
          (((half_rpow B).mono_set s).const_mul _) measurableSet_Ioc fun y hy => ?_
        have y0 : 0 < y := one_pos.trans hy.1
        have := mul_le_mul_of_nonneg_right (gap_le_sq (mul_nonneg ht y0.le))
          (rpow_nonneg y0.le (-(3/2)))
        rw [← sq_mul_rpow y0]
        linarith
    _ ≤ ∫ y in Ioc 0 B, t^2/6*y^((1/2):ℝ) := by
        refine setIntegral_mono_set ((half_rpow B).const_mul _) ?_ (Filter.Eventually.of_forall s)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have := hy.1
        positivity
    _ = _ := by rw [integral_const_mul, half_rpow_integral (by linarith)]; ring

theorem profE_lower {B t : ℝ} (hB : 1 ≤ B) (ht : 0 ≤ t) :
    scaleC*√t - (t^2/9 + 5/2*B^(-(1/2):ℝ)) ≤ profE B t := by
  obtain ⟨i, e⟩ := profE_integrand t ht
  have B0 : 0 < B := by linarith
  have u1 : Ioc (0:ℝ) 1 ∪ Ioi 1 = ray := Ioc_union_Ioi_eq_Ioi zero_le_one
  have u2 : Ioc 1 B ∪ Ioi B = Ioi 1 := Ioc_union_Ioi_eq_Ioi hB
  have s1 : Ioc (0:ℝ) 1 ⊆ ray := u1 ▸ subset_union_left
  have s2 : Ioi (1:ℝ) ⊆ ray := u1 ▸ subset_union_right
  have split : ∫ y in ray, (1 - sinc (t*y))*y^(-(3/2):ℝ) =
      (∫ y in Ioc 0 1, (1 - sinc (t*y))*y^(-(3/2):ℝ)) + (profE B t +
        ∫ y in Ioi B, (1 - sinc (t*y))*y^(-(3/2):ℝ)) := by
    rw [← u1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (i.mono_set s1)
      (i.mono_set s2), ← u2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (i.mono_set ((u2 ▸ subset_union_left).trans s2))
      (i.mono_set ((u2 ▸ subset_union_right).trans s2))]
    rfl
  have a : ∫ y in Ioc 0 1, (1 - sinc (t*y))*y^(-(3/2):ℝ) ≤ t^2/9 := by
    calc _ ≤ ∫ y in Ioc 0 1, t^2/6*y^((1/2):ℝ) := by
          refine setIntegral_mono_on (i.mono_set s1) ((half_rpow 1).const_mul _)
            measurableSet_Ioc fun y hy => ?_
          have := mul_le_mul_of_nonneg_right (gap_le_sq (mul_nonneg ht hy.1.le))
            (rpow_nonneg hy.1.le (-(3/2)))
          rw [← sq_mul_rpow hy.1]
          linarith
      _ = _ := by rw [integral_const_mul, half_rpow_integral zero_le_one, one_rpow]; ring
  have b : ∫ y in Ioi B, (1 - sinc (t*y))*y^(-(3/2):ℝ) ≤ 5/2*B^(-(1/2):ℝ) := by
    obtain ⟨j, f⟩ := tail_rpow B0
    calc _ ≤ ∫ y in Ioi B, 5/4*y^(-(3/2):ℝ) :=
          setIntegral_mono_on (i.mono_set (Ioi_subset_Ioi B0.le)) (j.const_mul _)
            measurableSet_Ioi fun y hy =>
              mul_le_mul_of_nonneg_right (gap_le_two _) (rpow_nonneg (B0.trans hy).le _)
      _ = _ := by rw [integral_const_mul, f]; ring
  rw [e] at split
  linarith

/-! ### The mixing law -/

/-- The unnormalized density `y^(-3/2)` on `(1,B]`. -/
def scaleMix (B : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 1 B)).withDensity fun y => ENNReal.ofReal (y^(-(3/2):ℝ))

def scaleN (B : ℝ) : ℝ := ∫ y in Ioc 1 B, y^(-(3/2):ℝ)

theorem scaleN_pos {B : ℝ} (hB : 1 < B) : 0 < scaleN B := by
  have : IntegrableOn (fun y : ℝ => y^(-(3/2):ℝ)) (Ioc 1 B) :=
    (tail_rpow one_pos).1.mono_set Ioc_subset_Ioi_self
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ this).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact rpow_nonneg (by linarith [hy.1]) _
  · have e : Function.support (fun y : ℝ => y^(-(3/2):ℝ)) ∩ Ioc 1 B = Ioc 1 B :=
      inter_eq_right.mpr fun y hy => (rpow_pos_of_pos (by linarith [hy.1]) _).ne'
    rw [e, Real.volume_Ioc, ENNReal.ofReal_pos]
    linarith

theorem scaleMix_integral (B : ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(scaleMix B) = ∫ y in Ioc 1 B, f y*y^(-(3/2):ℝ) := by
  rw [scaleMix, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
  rw [ENNReal.toReal_ofReal (rpow_nonneg (by linarith [hy.1]) _), smul_eq_mul, mul_comm]

theorem scaleMix_univ (B : ℝ) : scaleMix B univ = ENNReal.ofReal (scaleN B) := by
  have : IntegrableOn (fun y : ℝ => y^(-(3/2):ℝ)) (Ioc 1 B) :=
    (tail_rpow one_pos).1.mono_set Ioc_subset_Ioi_self
  rw [scaleMix, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, scaleN,
    ofReal_integral_eq_lintegral_ofReal this]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact rpow_nonneg (by linarith [hy.1]) _

theorem scaleMix_mem (B : ℝ) : ∀ᵐ y ∂(scaleMix B), 1 < y ∧ y ≤ B :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

/-- The rare multi-scale mixing law: zero except with probability `p`. -/
def rareScale (B p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-p) • Measure.dirac 0 + ENNReal.ofReal (p/scaleN B) • scaleMix B

theorem scaleMix_finite (B : ℝ) : IsFiniteMeasure (scaleMix B) :=
  ⟨by rw [scaleMix_univ]; exact ENNReal.ofReal_lt_top⟩

theorem scaleMix_integrable {B : ℝ} {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, 1 < y → y ≤ B → |f y| ≤ C) : Integrable f (scaleMix B) := by
  have := scaleMix_finite B
  exact Integrable.of_bound hf.aestronglyMeasurable C
    ((scaleMix_mem B).mono fun y hy => hC y hy.1 hy.2)

theorem rareScale_integral {B p : ℝ} (hB : 1 < B) (h0 : 0 < p) (h1 : p < 1) {f : ℝ → ℝ}
    (hf : Integrable f (scaleMix B)) :
    ∫ y, f y ∂(rareScale B p) = (1-p)*f 0 + p/scaleN B*∫ y, f y ∂(scaleMix B) := by
  have N := scaleN_pos hB
  rw [rareScale, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    (hf.smul_measure (by simp)), integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity)]
  simp

theorem rareScale_mem (B p : ℝ) (hB : 1 < B) : ∀ᵐ y ∂(rareScale B p), 0 ≤ y ∧ |y| ≤ B := by
  rw [rareScale, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ((scaleMix_mem B).mono ?_) _⟩
  · simp only [ae_dirac_eq, Filter.eventually_pure]
    exact ⟨le_rfl, by rw [abs_zero]; linarith⟩
  · intro y hy
    exact ⟨by linarith [hy.1], by rw [abs_of_pos (by linarith [hy.1])]; exact hy.2⟩

theorem rareScale_isMixing {B p : ℝ} (hB : 1 < B) (h0 : 0 < p) (h1 : p < 1) :
    IsMixing (rareScale B p) := by
  have N := scaleN_pos hB
  have := scaleMix_finite B
  have iy : Integrable (fun y : ℝ => y) (scaleMix B) :=
    scaleMix_integrable measurable_id fun y a b => by rw [abs_of_pos (by linarith)]; exact b
  refine ⟨⟨?_⟩, (rareScale_mem B p hB).mono fun y hy => hy.1, ?_, ?_⟩
  · simp only [rareScale, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [scaleMix_univ, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ N.ne',
      ← ENNReal.ofReal_add (by linarith) h0.le]
    norm_num
  · exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      (iy.smul_measure (by simp))
  · rw [rareScale_integral hB h0 h1 iy, mul_zero, zero_add]
    refine mul_pos (by positivity) ?_
    have o : ∫ y, (1:ℝ) ∂(scaleMix B) = scaleN B := by
      rw [scaleMix_integral]; simp [scaleN]
    calc 0 < scaleN B := N
      _ = ∫ y, (1:ℝ) ∂(scaleMix B) := o.symm
      _ ≤ _ := integral_mono_ae (integrable_const _) iy
          ((scaleMix_mem B).mono fun y hy => hy.1.le)

/-- The gap of the rare law is the activity probability times the truncated profile. -/
theorem rareScale_gap {B p : ℝ} (hB : 1 < B) (h0 : 0 < p) (h1 : p < 1) (t : ℝ) :
    1 - cf (unimodalLaw (rareScale B p)) t = p/scaleN B*profE B t := by
  have N := scaleN_pos hB
  have M := rareScale_isMixing hB h0 h1
  have := M.prob
  have := scaleMix_finite B
  have i : Integrable (fun y => 1 - sinc (t*y)) (scaleMix B) :=
    scaleMix_integrable (by fun_prop) (C := 2) fun y _ _ => by
      rw [abs_le]; constructor <;> linarith [sinc_le_one (t*y), neg_one_le_sinc (t*y)]
  have e : 1 - cf (unimodalLaw (rareScale B p)) t = ∫ y, (1 - sinc (t*y)) ∂(rareScale B p) := by
    rw [integral_sub (integrable_const _) (sinc_mix_integrable t), unimodal_cf M]; simp
  rw [e, rareScale_integral hB h0 h1 i, scaleMix_integral]
  simp [profE]

theorem profE_even (B t : ℝ) : profE B (-t) = profE B t := by simp [profE]

theorem profE_continuous {B : ℝ} (hB : 1 < B) : Continuous (profE B) := by
  have N := scaleN_pos hB
  have M := rareScale_isMixing hB (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have := unimodal_prob M
  have e : profE B = fun t => scaleN B*2*(1 - cf (unimodalLaw (rareScale B (1/2))) t) := by
    funext t
    rw [rareScale_gap hB (by norm_num) (by norm_num)]
    field_simp
  rw [e]
  exact continuous_const.mul (continuous_const.sub cf_continuous)

/-! ### Logarithmic growth of the square and cross terms -/

/-- The cross term of the profile at relative scale `l`. -/
def crossE (B l : ℝ) : ℝ := ∫ t in ray, profE B t*profE B (l*t)/t^2

theorem crossE_integrable {B l : ℝ} (hB : 1 < B) (hl : 0 ≤ l) :
    IntegrableOn (fun t => profE B t*profE B (l*t)/t^2) ray := by
  have c := profE_continuous hB
  have m : Measurable fun t => profE B t*profE B (l*t)/t^2 :=
    (c.mul (c.comp (continuous_const.mul continuous_id))).measurable.div
      (measurable_id.pow_const 2)
  have B0 : 0 < B := by linarith
  rw [ray, ← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · refine Integrable.mono' (integrableOn_const (C := B^((3/2):ℝ)/9*(5/2)))
      m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have t0 := ht.1
    have a := profE_nonneg (B := B) (t := t)
    have b := profE_nonneg (B := B) (t := l*t)
    rw [norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc _ ≤ (t^2*B^((3/2):ℝ)/9)*(5/2) :=
          mul_le_mul (profE_small hB.le t0.le) (profE_bound (by positivity)) b (by positivity)
      _ = _ := by ring
  · refine Integrable.mono' ((pow_tail (n := 2) le_rfl one_pos).1.const_mul (25/4))
      m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have t0 : 0 < t := one_pos.trans ht
    have a := profE_nonneg (B := B) (t := t)
    have b := profE_nonneg (B := B) (t := l*t)
    rw [norm_eq_abs, abs_of_nonneg (by positivity), mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    calc _ ≤ (5/2)*(5/2:ℝ) :=
          mul_le_mul (profE_bound t0.le) (profE_bound (by positivity)) b (by norm_num)
      _ = _ := by norm_num

theorem log_piece {B : ℝ} (hB : 1 < B) :
    IntegrableOn (fun t : ℝ => 1/t) (Ioc (1/B) 1) ∧ ∫ t in Ioc (1/B) 1, 1/t = log B := by
  have B0 : 0 < B := by linarith
  have h1 : 1/B ≤ 1 := (div_le_one B0).mpr hB.le
  have h0 : 0 < 1/B := by positivity
  constructor
  · have : ContinuousOn (fun t : ℝ => 1/t) (Icc (1/B) 1) :=
      continuousOn_const.div continuousOn_id fun t ht => (h0.trans_le ht.1).ne'
    exact this.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · rw [← intervalIntegral.integral_of_le h1, integral_one_div_of_pos h0 one_pos]
    rw [one_div_one_div]

theorem square_upper {B : ℝ} (hB : 1 < B) : crossE B 1 ≤ scaleC^2*log B + 7 := by
  have B0 : 0 < B := by linarith
  have h1 : 1/B ≤ 1 := (div_le_one B0).mpr hB.le
  have h0 : 0 < 1/B := by positivity
  have i := crossE_integrable hB zero_le_one
  have u1 : Ioc (0:ℝ) 1 ∪ Ioi 1 = ray := Ioc_union_Ioi_eq_Ioi zero_le_one
  have u2 : Ioc 0 (1/B) ∪ Ioc (1/B) 1 = Ioc 0 1 := Ioc_union_Ioc_eq_Ioc h0.le h1
  have dis : Disjoint (Ioc 0 (1/B)) (Ioc (1/B) 1) :=
    Set.disjoint_left.mpr fun x (a : x ∈ Ioc 0 (1/B)) (b : x ∈ Ioc (1/B) 1) =>
      absurd a.2 (not_le.mpr b.1)
  have s1 : Ioc (0:ℝ) 1 ⊆ ray := u1 ▸ subset_union_left
  have s2 : Ioi (1:ℝ) ⊆ ray := u1 ▸ subset_union_right
  have s3 : Ioc 0 (1/B) ⊆ ray := (u2 ▸ subset_union_left).trans s1
  have s4 : Ioc (1/B) 1 ⊆ ray := (u2 ▸ subset_union_right).trans s1
  obtain ⟨l1, l2⟩ := log_piece hB
  have p1 : ∫ t in Ioc 0 (1/B), profE B t*profE B (1*t)/t^2 ≤ 1/81 := by
    calc _ ≤ ∫ t in Ioc 0 (1/B), B/81 := by
          refine setIntegral_mono_on (i.mono_set s3) (integrableOn_const (by simp)) measurableSet_Ioc
            fun t ht => ?_
          have t0 := ht.1
          have a := profE_nonneg (B := B) (t := t)
          have b := profE_small hB.le t0.le
          rw [one_mul, div_le_iff₀ (by positivity)]
          have tb : t*B ≤ 1 := by
            have := mul_le_mul_of_nonneg_right ht.2 B0.le
            rwa [div_mul_cancel₀ _ B0.ne'] at this
          have cube : (B^((3/2):ℝ))^2 = B^3 := by
            rw [← rpow_natCast, ← rpow_mul B0.le]; norm_num
          calc _ ≤ (t^2*B^((3/2):ℝ)/9)*(t^2*B^((3/2):ℝ)/9) := mul_le_mul b b a (by positivity)
            _ = t^2*B*(t*B)^2/81 := by
                rw [show (t^2*B^((3/2):ℝ)/9)*(t^2*B^((3/2):ℝ)/9) = t^4*(B^((3/2):ℝ))^2/81 by ring,
                  cube]; ring
            _ ≤ t^2*B*1/81 := by
                have : (t*B)^2 ≤ 1 := pow_le_one₀ (by positivity) tb
                gcongr
            _ = _ := by ring
      _ = 1/81 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h0.le]
          field_simp
          ring
  have p2 : ∫ t in Ioc (1/B) 1, profE B t*profE B (1*t)/t^2 ≤ scaleC^2*log B := by
    rw [← l2, ← integral_const_mul]
    refine setIntegral_mono_on (i.mono_set s4) (l1.const_mul _) measurableSet_Ioc fun t ht => ?_
    have t0 := h0.trans ht.1
    have a := profE_nonneg (B := B) (t := t)
    have b := profE_upper (B := B) t0.le
    rw [one_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ (scaleC*√t)*(scaleC*√t) :=
          mul_le_mul b b a (mul_nonneg scaleC_pos.le (sqrt_nonneg _))
      _ = scaleC^2*(√t*√t) := by ring
      _ = _ := by rw [mul_self_sqrt t0.le]; field_simp
  have p3 : ∫ t in Ioi 1, profE B t*profE B (1*t)/t^2 ≤ 25/4 := by
    obtain ⟨j, e⟩ := pow_tail (n := 2) le_rfl one_pos
    calc _ ≤ ∫ t in Ioi (1:ℝ), 25/4*(1/t^2) := by
          refine setIntegral_mono_on (i.mono_set s2) (j.const_mul _) measurableSet_Ioi
            fun t ht => ?_
          have t0 : 0 < t := one_pos.trans ht
          have a := profE_nonneg (B := B) (t := t)
          have b := profE_bound (B := B) t0.le
          rw [one_mul, mul_one_div]
          exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = _ := by rw [integral_const_mul, e]; norm_num
  rw [crossE, ← u1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (i.mono_set s1)
    (i.mono_set s2), ← u2, setIntegral_union dis measurableSet_Ioc (i.mono_set s3)
    (i.mono_set s4)]
  linarith

theorem cross_lower {B l : ℝ} (hB : 1 < B) (hl : 0 ≤ l) :
    scaleC^2*√l*log B - scaleC*((l^2 + √l)*(2/27) + 5*(1 + √l)) ≤ crossE B l := by
  have B0 : 0 < B := by linarith
  have h1 : 1/B ≤ 1 := (div_le_one B0).mpr hB.le
  have h0 : 0 < 1/B := by positivity
  have C0 := scaleC_pos
  have sl := sqrt_nonneg l
  have i := crossE_integrable hB hl
  have s : Ioc (1/B) 1 ⊆ ray := fun t ht => h0.trans ht.1
  obtain ⟨l1, l2⟩ := log_piece hB
  have j1 : IntegrableOn (fun t : ℝ => t^((1/2):ℝ)) (Ioc (1/B) 1) :=
    (half_rpow 1).mono_set (Ioc_subset_Ioc_left h0.le)
  obtain ⟨j2', e2⟩ := tail_rpow h0
  have j2 : IntegrableOn (fun t : ℝ => t^(-(3/2):ℝ)) (Ioc (1/B) 1) :=
    j2'.mono_set Ioc_subset_Ioi_self
  have b1 : ∫ t in Ioc (1/B) 1, t^((1/2):ℝ) ≤ 2/3 := by
    calc _ ≤ ∫ t in Ioc (0:ℝ) 1, t^((1/2):ℝ) := by
          refine setIntegral_mono_set (half_rpow 1) ?_
            (Filter.Eventually.of_forall (Ioc_subset_Ioc_left h0.le))
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact rpow_nonneg ht.1.le _
      _ = 2/3 := by rw [half_rpow_integral zero_le_one, one_rpow]; ring
  have b2 : B^(-(1/2):ℝ)*∫ t in Ioc (1/B) 1, t^(-(3/2):ℝ) ≤ 2 := by
    have : ∫ t in Ioc (1/B) 1, t^(-(3/2):ℝ) ≤ 2*(1/B)^(-(1/2):ℝ) := by
      rw [← e2]
      refine setIntegral_mono_set j2' ?_ (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact rpow_nonneg (h0.trans ht).le _
    calc _ ≤ B^(-(1/2):ℝ)*(2*(1/B)^(-(1/2):ℝ)) :=
          mul_le_mul_of_nonneg_left this (rpow_nonneg B0.le _)
      _ = 2*(B*(1/B))^(-(1/2):ℝ) := by rw [mul_rpow B0.le h0.le]; ring
      _ = 2 := by rw [mul_one_div_cancel B0.ne', one_rpow, mul_one]
  set k1 := scaleC*(l^2 + √l)/9 with hk1
  set k2 := scaleC*(1 + √l)*(5/2)*B^(-(1/2):ℝ) with hk2
  have low : ∫ t in Ioc (1/B) 1, (scaleC^2*√l*(1/t) - (k1*t^((1/2):ℝ) + k2*t^(-(3/2):ℝ))) ≤
      ∫ t in Ioc (1/B) 1, profE B t*profE B (l*t)/t^2 := by
    refine setIntegral_mono_on ((l1.const_mul _).sub ((j1.const_mul _).add (j2.const_mul _)))
      (i.mono_set s) measurableSet_Ioc fun t ht => ?_
    have t0 := h0.trans ht.1
    have lt0 : 0 ≤ l*t := by positivity
    have a1 := profE_lower hB.le t0.le
    have a2 := profE_lower hB.le lt0
    have u1 := profE_upper (B := B) t0.le
    have u2 := profE_upper (B := B) lt0
    have n2 := profE_nonneg (B := B) (t := l*t)
    rw [sqrt_mul hl] at a2 u2
    have st := sqrt_nonneg t
    have ss := mul_self_sqrt t0.le
    have R : 0 ≤ B^(-(1/2):ℝ) := rpow_nonneg B0.le _
    have h2 : t^((1/2):ℝ) = √t := (sqrt_eq_rpow t).symm
    have h3 : t^(-(3/2):ℝ)*t^2 = √t := by rw [mul_comm, sq_mul_rpow t0, h2]
    rw [le_div_iff₀ (by positivity)]
    have e : (scaleC^2*√l*(1/t) - (k1*t^((1/2):ℝ) + k2*t^(-(3/2):ℝ)))*t^2 =
        scaleC^2*√l*t - (k1*√t*t^2 + k2*√t) := by
      calc _ = scaleC^2*√l*(t^2/t) - (k1*t^((1/2):ℝ)*t^2 + k2*(t^(-(3/2):ℝ)*t^2)) := by ring
        _ = _ := by rw [h3, h2]; congr 2; field_simp
    rw [e]
    -- `x x' ≥ a a' - a e' - a' e` from the two-sided profile bounds
    have m1 : scaleC*√t*(scaleC*(√l*√t) - profE B (l*t)) ≤
        scaleC*√t*((l*t)^2/9 + 5/2*B^(-(1/2):ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have m2 : profE B (l*t)*(scaleC*√t - profE B t) ≤
        scaleC*(√l*√t)*(t^2/9 + 5/2*B^(-(1/2):ℝ)) :=
      mul_le_mul u2 (by linarith) (by linarith) (by positivity)
    have e2 : scaleC^2*√l*t = scaleC*√t*(scaleC*(√l*√t)) := by
      rw [show scaleC*√t*(scaleC*(√l*√t)) = scaleC^2*√l*(√t*√t) by ring, ss]
    rw [e2, hk1, hk2]
    linarith
  have rest : ∫ t in Ioc (1/B) 1, profE B t*profE B (l*t)/t^2 ≤ crossE B l := by
    refine setIntegral_mono_set i ?_ (Filter.Eventually.of_forall s)
    filter_upwards with t
    exact div_nonneg (mul_nonneg profE_nonneg profE_nonneg) (sq_nonneg _)
  refine le_trans ?_ (low.trans rest)
  have j12 : IntegrableOn (fun t : ℝ => k1*t^((1/2):ℝ) + k2*t^(-(3/2):ℝ)) (Ioc (1/B) 1) :=
    (j1.const_mul _).add (j2.const_mul _)
  rw [integral_sub (l1.const_mul _) j12, integral_add (j1.const_mul _) (j2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, l2]
  have c1 : k1*∫ t in Ioc (1/B) 1, t^((1/2):ℝ) ≤ k1*(2/3) :=
    mul_le_mul_of_nonneg_left b1 (by positivity)
  have c2 : k2*∫ t in Ioc (1/B) 1, t^(-(3/2):ℝ) ≤ scaleC*(1 + √l)*(5/2)*2 := by
    rw [hk2, mul_assoc (scaleC*(1 + √l)*(5/2))]
    exact mul_le_mul_of_nonneg_left b2 (by positivity)
  rw [hk1] at c1 ⊢
  linarith

/-! ### The counterexample -/

theorem prod_quadratic {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h1 : ∀ i, x i ≤ 1)
    (h0 : ∀ i, 0 ≤ x i) : ∏ i ∈ s, (1 - x i) ≤ 1 - ∑ i ∈ s, x i + (∑ i ∈ s, x i)^2/2 := by
  calc ∏ i ∈ s, (1 - x i) ≤ ∏ i ∈ s, exp (-x i) :=
        Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (h1 i)) fun i _ => one_sub_le_exp_neg _
    _ = exp (-∑ i ∈ s, x i) := by rw [← exp_sum, Finset.sum_neg_distrib]
    _ ≤ _ := exp_quadratic (Finset.sum_nonneg fun i _ => h0 i)

theorem pow_quadratic (M : ℕ) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    (1 - d)^M ≤ 1 - M*d + M*(M-1)/2*d^2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have a := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1)
    have b : 0 ≤ (m:ℝ)*(m-1)/2*d^3 := by
      rcases m with _|m
      · simp
      · push_cast
        have : (0:ℝ) ≤ (m:ℝ)+1-1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        positivity
    push_cast
    linarith

/-- **Rare exposures at many scales.** Every count `M` with `M < 1 + 2 ∑ √|w j / w₀|` fails
for some bounded symmetric unimodal law. -/
theorem rare_scales_failure {n : ℕ} {w₀ : ℝ} (h0 : w₀ ≠ 0) (w : Fin n → ℝ) {M : ℕ} (hM : 1 ≤ M)
    (hL : (M:ℝ) < 1 + 2*∑ j, √|w j/w₀|) :
    ∃ μ, IsUnimodalLaw μ ∧ (∃ C, ∀ᵐ x ∂μ, |x| ≤ C) ∧ weightedGain μ w₀ w M < 0 := by
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have C0 := scaleC_pos
  have g := abs_pos.mpr h0
  let l : Fin n → ℝ := fun j => |w j/w₀|
  have l0 (j) : 0 ≤ l j := abs_nonneg _
  set L := ∑ j, √(l j) with hLdef
  have gap : 0 < L - (M-1)/2 := by
    have : (M:ℝ) < 1 + 2*L := hL
    linarith
  -- choose the scale range so that the logarithm dominates the fixed errors
  set E₀ := ∑ j, scaleC*((l j^2 + √(l j))*(2/27) + 5*(1 + √(l j))) with hE₀
  have E0 : 0 ≤ E₀ := Finset.sum_nonneg fun j _ => by
    have := sqrt_nonneg (l j)
    positivity
  set x := (E₀ + (M-1)/2*7 + 1)/(scaleC^2*(L - (M-1)/2)) with hx
  have m0 : (0:ℝ) ≤ (M-1)/2 := by linarith
  have x0 : 0 < x := by positivity
  set B := exp x with hB'
  have hB : 1 < B := one_lt_exp_iff.mpr x0
  have lB : log B = x := log_exp x
  have N := scaleN_pos hB
  set Q := crossE B 1 with hQ
  set X := ∑ j, crossE B (l j) with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun j _ => integral_nonneg fun t =>
    div_nonneg (mul_nonneg profE_nonneg profE_nonneg) (sq_nonneg _)
  have Δ : 0 < X - (M-1)/2*Q := by
    have a := square_upper hB
    have b : L*(scaleC^2*log B) - E₀ ≤ X := by
      rw [hLdef, hE₀, hX, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => by linarith [cross_lower hB (l0 j)]
    have c := mul_le_mul_of_nonneg_left a m0
    have d : scaleC^2*(L - (M-1)/2)*x = E₀ + (M-1)/2*7 + 1 := by
      rw [hx, mul_comm, div_mul_cancel₀ _ (mul_pos (pow_pos C0 2) gap).ne']
    rw [lB] at b c
    linarith
  -- choose the activity level
  obtain ⟨a, a0, a1, a2, a3⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 2/5 ∧ a*scaleN B < 1 ∧
      a*(5*n/4)*X < X - (M-1)/2*Q := by
    set r := (X - (M-1)/2*Q)/((5*n/4)*X + 1) with hr
    have den : 0 < (5*(n:ℝ)/4)*X + 1 := by positivity
    have r0 : 0 < r := by positivity
    refine ⟨min (2/5) (min (1/(2*scaleN B)) r), by positivity, min_le_left _ _, ?_, ?_⟩
    · have : min (2/5) (min (1/(2*scaleN B)) r) ≤ 1/(2*scaleN B) :=
        (min_le_right _ _).trans (min_le_left _ _)
      calc _ ≤ 1/(2*scaleN B)*scaleN B := mul_le_mul_of_nonneg_right this N.le
        _ = 1/2 := by field_simp
        _ < 1 := by norm_num
    · have : min (2/5) (min (1/(2*scaleN B)) r) ≤ r := (min_le_right _ _).trans (min_le_right _ _)
      calc _ = min (2/5) (min (1/(2*scaleN B)) r)*((5*n/4)*X) := by ring
        _ ≤ r*((5*n/4)*X) := mul_le_mul_of_nonneg_right this (by positivity)
        _ < r*((5*n/4)*X + 1) := by linarith
        _ = _ := by rw [hr]; field_simp
  have hp0 : 0 < a*scaleN B := by positivity
  have mix := rareScale_isMixing hB hp0 a2
  have := mix.prob
  have S := unimodal_isSymLaw mix
  have := S.prob
  refine ⟨_, ⟨_, mix, rfl⟩, ⟨B, unimodal_bounded ((rareScale_mem B _ hB).mono fun y hy => hy.2)⟩, ?_⟩
  set μ := unimodalLaw (rareScale B (a*scaleN B)) with hμ
  have gapE (t : ℝ) : cf μ t = 1 - a*profE B |t| := by
    have h := rareScale_gap hB hp0 a2 t
    rw [mul_div_assoc, div_self N.ne', mul_one] at h
    have : profE B |t| = profE B t := by
      rcases abs_choice t with q|q <;> rw [q]
      exact profE_even B t
    rw [this]; linarith
  have R := weighted_represents S.symm S.integrable w₀ w M
  -- pointwise second-order upper bound
  let F : ℝ → ℝ := fun s => (M-1)/2*(profE B s*profE B (1*s)/s^2) -
    (1 - a*(5*n/4))*∑ j, profE B s*profE B (l j*s)/s^2
  have iF : IntegrableOn F ray := ((crossE_integrable hB zero_le_one).const_mul _).sub
    ((integrable_finsetSum _ fun j _ => crossE_integrable hB (l0 j)).const_mul _)
  have vF : ∫ s in ray, F s = (M-1)/2*Q - (1 - a*(5*n/4))*X := by
    simp only [F]
    rw [integral_sub ((crossE_integrable hB zero_le_one).const_mul _)
      ((integrable_finsetSum _ fun j _ => crossE_integrable hB (l0 j)).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ => crossE_integrable hB (l0 j)]
    rfl
  have up : weightedGain μ w₀ w M*scale ≤
      ∫ t in ray, M*a^2*|w₀|^2*F (|w₀| * t) := by
    rw [← R.eq]
    refine setIntegral_mono_on R.integrable ((scale_integrable iF g).const_mul _)
      measurableSet_Ioi fun t ht => ?_
    have t0 : 0 < t := ht
    set s := |w₀| * t with hs
    have s0 : 0 < s := by positivity
    have c0 : cf μ (t*w₀) = 1 - a*profE B s := by
      rw [gapE, abs_mul, abs_of_pos t0, hs, mul_comm t]
    have cj (j) : cf μ (t*w j) = 1 - a*profE B (l j*s) := by
      rw [gapE]
      congr 3
      simp only [l, hs]
      rw [abs_mul, abs_of_pos t0, abs_div]
      field_simp
    have pb {u : ℝ} (hu : 0 ≤ u) : 0 ≤ a*profE B u ∧ a*profE B u ≤ 1 := by
      have b1 := profE_nonneg (B := B) (t := u)
      have b2 := profE_bound (B := B) hu
      exact ⟨by positivity, by nlinarith⟩
    obtain ⟨d0, d1⟩ := pb s0.le
    have P := prod_quadratic Finset.univ (fun j => a*profE B (l j*s))
      (fun j => (pb (mul_nonneg (l0 j) s0.le)).2) fun j => (pb (mul_nonneg (l0 j) s0.le)).1
    have W := pow_quadratic M d0 d1
    simp only [c0, cj]
    set Y := ∑ j, profE B (l j*s) with hY
    have Y0 : 0 ≤ Y := Finset.sum_nonneg fun j _ => profE_nonneg
    have Y1 : Y ≤ n*(5/2) := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j => profE B (l j*s)) (5/2)
        fun j _ => profE_bound (mul_nonneg (l0 j) s0.le)
      simpa using this
    rw [← Finset.mul_sum, ← hY] at P
    have eF : M*a^2*|w₀|^2*F s =
        (M*((M-1)/2*(a*profE B s)^2 - (1 - a*(5*n/4))*((a*profE B s)*(a*Y))))/t^2 := by
      simp only [F, one_mul]
      rw [← Finset.sum_div, ← Finset.mul_sum, ← hY, hs]
      field_simp
    rw [eF]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    set d := a*profE B s with hd
    have b1 : d*∏ j, (1 - a*profE B (l j*s)) ≤ d*(1 - a*Y + (a*Y)^2/2) :=
      mul_le_mul_of_nonneg_left P d0
    have b2 : d*((a*Y)^2/2) ≤ a*(5*n/4)*(d*(a*Y)) := by
      have : a*Y/2 ≤ a*(5*n/4) := by nlinarith
      calc _ = (a*Y/2)*(d*(a*Y)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
    have b3 : M*(d*∏ j, (1 - a*profE B (l j*s))) ≤
        M*(d - (1 - a*(5*n/4))*(d*(a*Y))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e4 : 1 - (1 - d) = d := by ring
    rw [e4]
    linarith
  rw [integral_const_mul, integral_comp_mul_left_Ioi F 0 g, mul_zero, smul_eq_mul, vF] at up
  have neg : (M-1)/2*Q - (1 - a*(5*n/4))*X < 0 := by linarith
  have fin : M*a^2*|w₀|^2*(|w₀|⁻¹*((M-1)/2*Q - (1 - a*(5*n/4))*X)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) neg)
  exact neg_of_mul_neg_left (up.trans_lt fin) scale_pos.le

/-- **Sharp criterion for two counterparties.** Clearing the class of weight `w₀` with two
other dealers helps every nondegenerate symmetric unimodal law with finite mean if and only
if the square roots of the relative weights sum to at most one half. -/
theorem two_counterparty_threshold {n : ℕ} {w₀ : ℝ} (h0 : w₀ ≠ 0) (w : Fin n → ℝ) :
    (∀ μ, IsUnimodalLaw μ → 0 < weightedGain μ w₀ w 2) ↔ ∑ j, √|w j/w₀| ≤ 1/2 := by
  refine ⟨fun h => ?_, fun h μ hμ => ?_⟩
  · by_contra! q
    obtain ⟨μ, hμ, _, hneg⟩ := rare_scales_failure h0 w (M := 2) (by norm_num) (by
      push_cast; linarith)
    exact absurd (h μ hμ) hneg.not_gt
  · have S := hμ.isSymLaw
    have := S.prob
    exact two_counterparty_clearing S.symm S.integrable S.nondeg h0 w h

end DuffieZhu
