module
public import DuffieZhu.SincCurve

@[expose] public noncomputable section

/-! ## The stopped radius and the weighted single-crossing comparison

A characteristic function on the rational curve has a layer density whose ratio to the
weight `1 - 3/20 s²` is nonincreasing. A kernel that changes sign once, from positive to
negative, is then controlled by a single weighted integral. The radius is stopped at the
first zero, so that oscillation beyond it is charged against the mass of the stopped set. -/

namespace DuffieZhu
open Real MeasureTheory Set

/-- The properties of a characteristic function used below. -/
structure Curve (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  zero : φ 0 = 1
  le_one : ∀ t, φ t ≤ 1
  dil : ∀ l ≥ (1:ℝ), ∀ t, (1 - φ (l*t)) * (1 + 3/10*(l^2-1)*(1 - φ t)) ≤ l^2*(1 - φ t)
  cost : IntegrableOn (fun t => (1 - φ t)/t^2) ray
  pos : 0 < ∫ t in ray, (1 - φ t)/t^2

theorem unimodal_curve {ν : Measure ℝ} (hν : IsMixing ν) : Curve (cf (unimodalLaw ν)) := by
  have h := unimodal_isSymLaw hν
  have := h.prob
  have c := mom_cost h.symm h.integrable 1
  simp only [pow_one] at c
  refine ⟨cf_continuous, cf_zero, fun t => (cf_range t).2,
    fun l hl t => unimodal_dilation hν hl t, c.integrable, ?_⟩
  rw [c.eq, mom_one h.symm h.integrable]
  exact mul_pos h.nondeg scale_pos

/-- Frequencies at or beyond the first zero. -/
def stopSet (φ : ℝ → ℝ) : Set ℝ := {t | ∃ s, 0 < s ∧ s ≤ t ∧ φ s ≤ 0}

open scoped Classical in
/-- The radius `√(1-φ)`, held at one from the first zero onward. -/
def stopR (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ∈ stopSet φ then 1 else if 0 < t then √(1 - φ t) else 0

/-- The `dt/t²` mass of the stopped set. It is `1/T` for a finite first zero `T`. -/
def stopMass (φ : ℝ → ℝ) : ℝ := ∫ t in stopSet φ, 1/t^2

theorem stopSet_measurable (φ : ℝ → ℝ) : MeasurableSet (stopSet φ) := by
  have : (stopSet φ).OrdConnected := ⟨fun a ha b _ c hc => by
    obtain ⟨s, h0, h1, h2⟩ := ha
    exact ⟨s, h0, h1.trans hc.1, h2⟩⟩
  exact this.measurableSet

theorem stopSet_pos {φ : ℝ → ℝ} {t : ℝ} (h : t ∈ stopSet φ) : 0 < t := by
  obtain ⟨s, h0, h1, _⟩ := h
  linarith

namespace Curve
variable {φ : ℝ → ℝ} (H : Curve φ)
include H

theorem gap_nonneg (t : ℝ) : 0 ≤ 1 - φ t := sub_nonneg.mpr (H.le_one t)

theorem gap_dil {l : ℝ} (hl : 1 ≤ l) (t : ℝ) : 1 - φ (l*t) ≤ l^2*(1 - φ t) := by
  refine le_trans ?_ (H.dil l hl t)
  have : 0 ≤ l^2 - 1 := by nlinarith
  exact le_mul_of_one_le_right (H.gap_nonneg _) (by
    have := mul_nonneg this (H.gap_nonneg t); linarith)

theorem stopSet_away : ∃ δ > 0, stopSet φ ⊆ Ici δ := by
  have h : ∀ᶠ t in nhds (0:ℝ), 0 < φ t :=
    H.cont.continuousAt.eventually (lt_mem_nhds (by rw [H.zero]; exact one_pos))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨s, h0, h1, h2⟩ := ht
  by_contra hh
  have : s < δ := h1.trans_lt (not_le.mp hh)
  exact absurd (h (show dist s 0 < δ by rwa [Real.dist_eq, sub_zero, abs_of_pos h0])) h2.not_gt

theorem stopMass_integrable : IntegrableOn (fun t : ℝ => 1/t^2) (stopSet φ) := by
  obtain ⟨δ, hδ, h⟩ := H.stopSet_away
  have i := integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) (half_pos hδ)
  refine (i.congr_fun (fun t ht => ?_) measurableSet_Ioi).mono_set (h.trans fun t ht => ?_)
  · have : 0 < t := (half_pos hδ).trans ht
    simp [Real.rpow_neg this.le]
  · exact lt_of_lt_of_le (half_lt_self hδ) ht

omit H in
theorem gap_lt {t : ℝ} (ht : 0 < t) (hs : t ∉ stopSet φ) : 1 - φ t < 1 := by
  by_contra! h
  exact hs ⟨t, ht, le_rfl, by linarith⟩

omit H in
theorem stopR_range (t : ℝ) : 0 ≤ stopR φ t ∧ stopR φ t ≤ 1 := by
  unfold stopR
  split_ifs with h h'
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨sqrt_nonneg _, sqrt_le_one.mpr (gap_lt h' h).le⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem stopR_meas : Measurable (stopR φ) := by
  refine Measurable.ite (stopSet_measurable φ) measurable_const
    (Measurable.ite measurableSet_Ioi ?_ measurable_const)
  exact (continuous_const.sub H.cont).sqrt.measurable

omit H in
/-- Before the stop, any level reached at `l*t` is reached by the gap at some `l' ≤ l`. -/
theorem reach {t l y : ℝ} (ht : 0 < t) (hl : 1 ≤ l) (hs : t ∉ stopSet φ) (hy0 : 0 ≤ y)
    (hy : y < stopR φ (l*t)) (hy1 : y < 1) :
    ∃ l', 1 ≤ l' ∧ l' ≤ l ∧ y^2 < 1 - φ (l'*t) := by
  by_cases h : l*t ∈ stopSet φ
  · obtain ⟨s, h0, h1, h2⟩ := h
    have hts : t < s := by
      by_contra! q
      exact hs ⟨s, h0, q, h2⟩
    refine ⟨s/t, ((one_lt_div ht).mpr hts).le, (div_le_iff₀ ht).mpr h1, ?_⟩
    rw [div_mul_cancel₀ _ ht.ne']
    nlinarith
  · have : 0 < l*t := by positivity
    rw [stopR, ite_eq_right h, ite_eq_left this] at hy
    exact ⟨l, hl, le_rfl, (lt_sqrt hy0).mp hy⟩

theorem level_step {t l x y : ℝ} (ht : 0 < t) (hl : 1 ≤ l) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx1 : x < 1) (hy1 : y < 1) (hr : l^2*x^2*(1 - 3/10*y^2) ≤ y^2*(1 - 3/10*x^2))
    (h : y < stopR φ (l*t)) : x < stopR φ t := by
  by_cases hs : t ∈ stopSet φ
  · rwa [stopR, ite_eq_left hs]
  obtain ⟨l', a, b, c⟩ := reach ht hl hs hy h hy1
  rw [stopR, ite_eq_right hs, ite_eq_left ht, lt_sqrt hx]
  by_contra! q
  have d := H.dil l' a t
  have D0 := H.gap_nonneg t
  have hl' : l'^2 ≤ l^2 := pow_le_pow_left₀ (by linarith) b 2
  have hy2 : y^2 < 1 := by nlinarith
  have hx2 : x^2 < 1 := by nlinarith
  generalize 1 - φ t = D at *
  generalize 1 - φ (l'*t) = D' at *
  have e1 : D'*(1 - 3/10*D) ≤ l'^2*D*(1 - 3/10*D') := by linarith
  have e2 : y^2*(1 - 3/10*D) < D'*(1 - 3/10*D) :=
    mul_lt_mul_of_pos_right c (by linarith)
  have e3 : l'^2*D*(1 - 3/10*D') ≤ l'^2*D*(1 - 3/10*y^2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e4 : l'^2*D*(1 - 3/10*y^2) ≤ l^2*x^2*(1 - 3/10*y^2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hl' q D0 (sq_nonneg _)) (by linarith)
  have e5 : y^2*(1 - 3/10*x^2) ≤ y^2*(1 - 3/10*D) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  linarith

theorem stopR_angle (k : ℝ) (hk : 1 ≤ k) (t : ℝ) : stopR φ (k*t) ≤ k * stopR φ t := by
  rcases le_or_gt t 0 with ht|ht
  · have hk' : k*t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) ht
    have e (s : ℝ) (hs : s ≤ 0) : stopR φ s = 0 := by
      rw [stopR, ite_eq_right (fun h => (stopSet_pos h).not_ge hs), ite_eq_right hs.not_gt]
    rw [e _ hk', e _ ht, mul_zero]
  by_cases hs : t ∈ stopSet φ
  · rw [show stopR φ t = 1 from ite_eq_left hs, mul_one]
    exact (stopR_range _).2.trans hk
  have key {l : ℝ} (hl : 1 ≤ l) (hlk : l ≤ k) : √(1 - φ (l*t)) ≤ k * √(1 - φ t) := by
    have : l^2*(1 - φ t) ≤ k^2*(1 - φ t) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hlk 2) (H.gap_nonneg t)
    refine (sqrt_le_sqrt ((H.gap_dil hl t).trans this)).trans ?_
    rw [sqrt_mul (sq_nonneg _), sqrt_sq (by linarith)]
  rw [show stopR φ t = √(1 - φ t) by rw [stopR, ite_eq_right hs, ite_eq_left ht]]
  have hkt : 0 < k*t := by positivity
  by_cases h : k*t ∈ stopSet φ
  · rw [stopR, ite_eq_left h]
    obtain ⟨s, h0, h1, h2⟩ := h
    have hts : t < s := by
      by_contra! q
      exact hs ⟨s, h0, q, h2⟩
    refine le_trans ?_ (key ((one_lt_div ht).mpr hts).le ((div_le_iff₀ ht).mpr h1))
    rw [div_mul_cancel₀ _ ht.ne', one_le_sqrt]
    linarith
  · rw [stopR, ite_eq_right h, ite_eq_left hkt]
    exact key hk le_rfl

theorem radius : Radius (stopR φ) := by
  have hm := H.stopR_meas
  have hi : IntegrableOn (fun t => stopR φ t ^ 2 / t^2) ray := by
    have j : IntegrableOn ((stopSet φ).indicator fun t : ℝ => 1/t^2) ray :=
      ((integrable_indicator_iff (stopSet_measurable φ)).mpr H.stopMass_integrable).integrableOn
    apply Integrable.mono' (H.cost.add j)
      ((hm.pow_const 2).div (measurable_id.pow_const 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 0 < t := ht
    have g := H.gap_nonneg t
    change ‖stopR φ t ^ 2 / t^2‖ ≤ (1 - φ t)/t^2 + _
    rw [norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hs : t ∈ stopSet φ
    · rw [indicator_of_mem hs, stopR, ite_eq_left hs, one_pow]
      exact le_add_of_nonneg_left (by positivity)
    · rw [indicator_of_notMem hs, stopR, ite_eq_right hs, ite_eq_left ht, sq_sqrt g, add_zero]
  refine ⟨hm, fun t => (stopR_range t).1, hi, ?_, fun k hk t => H.stopR_angle k (by
    rcases hk with rfl|rfl <;> norm_num) t⟩
  apply transfer_positive (ρ := fun t => (1 - φ t)/t^2)
    (fun t _ => div_nonneg (H.gap_nonneg t) (sq_nonneg _)) H.pos hi
  intro t ht
  refine ⟨by positivity, fun h => ?_⟩
  have g : 0 < 1 - φ t := (div_pos_iff_of_pos_right (by positivity)).mp h
  have : 0 < stopR φ t := by
    unfold stopR
    split_ifs
    · exact one_pos
    · exact sqrt_pos.mpr g
  positivity

/-- A dilation step between two levels compares the layer density at those levels. -/
theorem density_of_step {x y l : ℝ} (hx : 0 < x) (hy : 0 < y) (hl0 : 0 < l)
    (step : ∀ t > 0, y < stopR φ (l*t) → x < stopR φ t) :
    l * x * density (stopR φ) y ≤ y * density (stopR φ) x := by
  have hrad := H.radius
  have h : (∫ t in ray, layer (stopR φ) (l*t) y) ≤
      ∫ t in ray, (y/(l^2*x)) * layer (stopR φ) t x := by
    apply setIntegral_mono_on (scale_integrable (section_integrable hrad _ hy) hl0)
      ((section_integrable hrad x hx).const_mul _) measurableSet_Ioi
    intro t ht
    have ht : 0 < t := ht
    by_cases e : y ∈ Ioo 0 (stopR φ (l*t))
    · have e' : x ∈ Ioo 0 (stopR φ t) := ⟨hx, step t ht e.2⟩
      simp only [layer, indicator_of_mem e, indicator_of_mem e']
      apply le_of_eq
      field_simp
    · rw [layer, indicator_of_notMem e]
      exact mul_nonneg (by positivity) (layer_nn _ _ _)
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun t => layer (stopR φ) t y) 0 hl0,
    mul_zero, smul_eq_mul] at h
  change l⁻¹ * density (stopR φ) y ≤ y/(l^2*x) * density (stopR φ) x at h
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ l^2*x by positivity)
  have e1 : l^2*x*(l⁻¹ * density (stopR φ) y) = l*x*density (stopR φ) y := by field_simp
  have e2 : l^2*x*(y/(l^2*x) * density (stopR φ) x) = y*density (stopR φ) x := by field_simp
  rwa [e1, e2] at this

omit H in
theorem density_nonneg (s : ℝ) : 0 ≤ density (stopR φ) s :=
  integral_nonneg fun _ => layer_nn _ _ _

/-- The weight comparison: the layer density divided by `1 - 3/20 s²` is nonincreasing. -/
theorem density_weight {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    density (stopR φ) y * (1 - 3/20*x^2) ≤ density (stopR φ) x * (1 - 3/20*y^2) := by
  have hy : 0 < y := hx.trans_le hxy
  have hx2 : x^2 ≤ y^2 := pow_le_pow_left₀ hx.le hxy 2
  have hy2 : y^2 < 1 := by nlinarith
  have ax : 0 < 1 - 3/10*x^2 := by linarith
  have ay : 0 < 1 - 3/10*y^2 := by linarith
  set r := √((1 - 3/10*x^2)/(1 - 3/10*y^2)) with hr
  have hr1 : 1 ≤ r := one_le_sqrt.mpr ((one_le_div ay).mpr (by linarith))
  have hr0 : 0 < r := by linarith
  have hrsq : r^2 = (1 - 3/10*x^2)/(1 - 3/10*y^2) := sq_sqrt (by positivity)
  have hl1 : 1 ≤ y/x*r := one_le_mul_of_one_le_of_one_le ((one_le_div hx).mpr hxy) hr1
  have hrel : (y/x*r)^2*x^2*(1 - 3/10*y^2) ≤ y^2*(1 - 3/10*x^2) := by
    apply le_of_eq
    rw [mul_pow, div_pow, hrsq]
    have hx' := hx.ne'
    have ay' := ay.ne'
    generalize 1 - 3/10*x^2 = A at *
    generalize 1 - 3/10*y^2 = B at *
    field_simp
  have h2 : r * density (stopR φ) y ≤ density (stopR φ) x := by
    have h := H.density_of_step hx hy (by linarith : 0 < y/x*r) fun _ ht =>
      H.level_step ht hl1 hx.le hy.le (by linarith) hy1 hrel
    have e : y/x*r*x*density (stopR φ) y = y*(r*density (stopR φ) y) := by field_simp
    rw [e] at h
    exact le_of_mul_le_mul_left h hy
  -- the polynomial weight is dominated by the square-root weight
  have hw : 1 - 3/20*x^2 ≤ r*(1 - 3/20*y^2) := by
    have wx : 0 ≤ 1 - 3/20*x^2 := by linarith
    have wy : 0 ≤ 1 - 3/20*y^2 := by linarith
    refine (sq_le_sq₀ wx (mul_nonneg hr0.le wy)).mp ?_
    have q : (1 - 3/20*x^2)^2*(1 - 3/10*y^2) ≤ (1 - 3/10*x^2)*(1 - 3/20*y^2)^2 := by
      have a : 0 ≤ y^2 + x^2*(1 - 3/10*y^2) := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hx2) a]
    calc (1 - 3/20*x^2)^2 ≤ (1 - 3/10*x^2)*(1 - 3/20*y^2)^2/(1 - 3/10*y^2) :=
          (le_div_iff₀ ay).mpr q
      _ = (r*(1 - 3/20*y^2))^2 := by rw [mul_pow, hrsq]; ring
  calc density (stopR φ) y * (1 - 3/20*x^2)
      ≤ density (stopR φ) y * (r*(1 - 3/20*y^2)) := mul_le_mul_of_nonneg_left hw (density_nonneg y)
    _ = r * density (stopR φ) y * (1 - 3/20*y^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by linarith)

/-- The stopped set contributes its full mass at every level below one. -/
theorem density_stop {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    s * stopMass φ ≤ density (stopR φ) s := by
  have j : IntegrableOn ((stopSet φ).indicator fun t : ℝ => 1/t^2) ray :=
    ((integrable_indicator_iff (stopSet_measurable φ)).mpr H.stopMass_integrable).integrableOn
  have e : stopMass φ = ∫ t in ray, (stopSet φ).indicator (fun t : ℝ => 1/t^2) t := by
    rw [integral_indicator (stopSet_measurable φ), Measure.restrict_restrict (stopSet_measurable φ),
      inter_eq_left.mpr (fun t ht => stopSet_pos ht), stopMass]
  rw [e, ← integral_const_mul]
  apply setIntegral_mono_on (j.const_mul s) (section_integrable H.radius s hs) measurableSet_Ioi
  intro t _
  by_cases h : t ∈ stopSet φ
  · have hR : stopR φ t = 1 := ite_eq_left h
    rw [indicator_of_mem h, layer, hR,
      indicator_of_mem (show s ∈ Ioo (0:ℝ) 1 from ⟨hs, hs1⟩)]
    apply le_of_eq; ring
  · rw [indicator_of_notMem h, mul_zero]
    exact layer_nn _ _ _

omit H in
theorem density_cap_one {s : ℝ} (hs : 1 ≤ s) : density (stopR φ) s = 0 := by
  have e (t : ℝ) : layer (stopR φ) t s = 0 :=
    indicator_of_notMem (fun h : s ∈ Ioo 0 (stopR φ t) =>
      h.2.not_ge ((stopR_range t).2.trans hs)) _
  simp [density,e]

/-- Single-crossing comparison for a weight `w` with `density / w` nonincreasing. If the
weighted integral of the kernel exceeds `c * w 1`, the kernel integral exceeds `c` times the
stopped mass. -/
theorem crossing_compare {p w : ℝ → ℝ} (hp : Continuous p) (hwc : Continuous w)
    (hw0 : ∀ s, 0 < s → s ≤ 1 → 0 < w s)
    (hw : ∀ x y, 0 < x → x ≤ y → y < 1 →
      density (stopR φ) y * w x ≤ density (stopR φ) x * w y)
    {z c : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (h₁ : ∀ s ∈ Ioo (0:ℝ) z, 0 < p s) (h₂ : ∀ s ∈ Ioo z 1, p s ≤ 0) (hc : 0 ≤ c)
    (hI : c*w 1 < ∫ s in Ioo (0:ℝ) 1, p s * w s) :
    c * stopMass φ < ∫ s in ray, (Ioo (0:ℝ) 1).indicator p s * density (stopR φ) s := by
  set ρ := density (stopR φ) with hρ
  set I := ∫ s in Ioo (0:ℝ) 1, p s * w s with hIdef
  have D := density_valid H.radius
  have T : Test ((Ioo (0:ℝ) 1).indicator p) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hp.continuousOn
    refine ⟨hp.measurable.indicator measurableSet_Ioo, max C 0, fun s _ => ?_⟩
    by_cases h : s ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem h]; exact le_max_of_le_left (hC _ (Ioo_subset_Icc_self h))
    · rw [indicator_of_notMem h, norm_zero]; exact le_max_right _ _
  have iw := T.weight D
  have hm0 : 0 ≤ stopMass φ := setIntegral_nonneg (stopSet_measurable φ) fun t _ => by positivity
  have hI0 : 0 < I := lt_of_le_of_lt (mul_nonneg hc (hw0 1 one_pos le_rfl).le) hI
  have wz : 0 < w z := hw0 z hz.1 hz.2.le
  set k := ρ z / w z with hk
  have hρz : 0 ≤ ρ z := D.nonneg z hz.1
  have hk0 : 0 ≤ k := div_nonneg hρz wz.le
  have ez : ρ z = k*w z := by
    rw [hk, div_mul_cancel₀ _ wz.ne']
  -- comparison of the density with the weight on each side of the crossing
  have left (s : ℝ) (hs : s ∈ Ioo (0:ℝ) z) : k*w s ≤ ρ s := by
    have := hw _ _ hs.1 hs.2.le hz.2
    rw [ez] at this
    exact le_of_mul_le_mul_right (by linarith) wz
  have right (s : ℝ) (hs : s ∈ Ioo z 1) : ρ s ≤ k*w s := by
    have := hw _ _ hz.1 hs.1.le hs.2
    rw [ez] at this
    exact le_of_mul_le_mul_right (by linarith) wz
  have lower : k*I ≤ ∫ s in ray, (Ioo (0:ℝ) 1).indicator p s * ρ s := by
    have e : (∫ s in ray, (Ioo (0:ℝ) 1).indicator p s * ρ s) = ∫ s in Ioo (0:ℝ) 1, p s * ρ s := by
      simp_rw [← indicator_mul_left (Ioo (0:ℝ) 1) p ρ]
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (show Ioo (0:ℝ) 1 ⊆ ray from fun _ h => h.1)]
    rw [e, hIdef, ← integral_const_mul]
    have i₁ : IntegrableOn (fun s => k*(p s * w s)) (Ioo (0:ℝ) 1) :=
      ((Continuous.continuousOn (by fun_prop)).integrableOn_compact
        (isCompact_Icc (a := (0:ℝ)) (b := 1))).mono_set Ioo_subset_Icc_self
    have i₂ : IntegrableOn (fun s => p s * ρ s) (Ioo (0:ℝ) 1) := by
      refine (iw.mono_set (show Ioo (0:ℝ) 1 ⊆ ray from fun _ h => h.1)).congr_fun
        (fun s hs => ?_) measurableSet_Ioo
      simp only [indicator_of_mem hs, hρ]
    apply setIntegral_mono_on i₁ i₂ measurableSet_Ioo
    intro s hs
    rcases lt_trichotomy s z with h|rfl|h
    · nlinarith [mul_le_mul_of_nonneg_left (left s ⟨hs.1,h⟩) (h₁ s ⟨hs.1,h⟩).le]
    · rw [ez]; apply le_of_eq; ring
    · nlinarith [mul_le_mul_of_nonpos_left (right s ⟨h,hs.2⟩) (h₂ s ⟨h,hs.2⟩)]
  have top : stopMass φ ≤ k*w 1 := by
    have ht : Filter.Tendsto (fun s : ℝ => k*w s - s*stopMass φ) (nhdsWithin 1 (Iio 1))
        (nhds (k*w 1 - 1*stopMass φ)) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto ht (b := 0) (by
      filter_upwards [Ioo_mem_nhdsLT hz.2] with s hs
      linarith [H.density_stop (hz.1.trans hs.1) hs.2, right s hs])
    linarith
  rcases hk0.eq_or_lt with h0|h0
  · -- the density vanishes from the crossing onward, so only the positive part is seen
    have hm : stopMass φ = 0 := le_antisymm (by rw [← h0] at top; linarith) hm0
    rw [hm, mul_zero]
    apply transfer_positive D.nonneg D.nonzero iw
    intro s hs
    rcases lt_or_ge s z with h|h
    · have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs, h.trans hz.2⟩
      rw [indicator_of_mem hs']
      exact ⟨mul_nonneg (h₁ s ⟨hs,h⟩).le (D.nonneg s hs), mul_pos (h₁ s ⟨hs,h⟩)⟩
    · have : ρ s = 0 := by
        rcases lt_or_ge s 1 with h1|h1
        · rcases h.eq_or_lt with rfl|h
          · rw [ez, ← h0, zero_mul]
          · exact le_antisymm (by simpa [← h0] using right s ⟨h,h1⟩) (D.nonneg s hs)
        · exact density_cap_one h1
      rw [← hρ, this, mul_zero]
      exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
  · refine lt_of_le_of_lt ?_ ((mul_lt_mul_of_pos_left hI h0).trans_le lower)
    calc c * stopMass φ ≤ c*(k*w 1) := mul_le_mul_of_nonneg_left top hc
      _ = _ := by ring

end Curve
end DuffieZhu
