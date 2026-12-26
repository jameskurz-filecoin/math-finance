module
public import DuffieZhu.CubicCurve
public import DuffieZhu.ScaleValue

@[expose] public noncomputable section

/-! ## Two classes: the sharp sufficient count is eight -/

namespace DuffieZhu
open Real MeasureTheory Set

/-! ### The tail integral of `sinc (1 - sinc)` -/

theorem gapTail_integrable {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t => (sinc t - sinc t^2)/t^2) (Ioi c) :=
  sinc_gap_integral.1.mono_set (Ioi_subset_Ioi hc.le)

/-- Upper Taylor polynomial for `(sinc x - sinc² x)/x²` on `(0,∞)`. -/
theorem gap_poly {x : ℝ} (hx : 0 < x) : (sinc x - sinc x^2)/x^2 ≤
    1/6 - 13/360*x^2 + 1/336*x^4 - 251/1814400*x^6 + 2/467775*x^8 - 4/42567525*x^10
      + 1/638512875*x^12 := by
  have h := (taylor_alternate 4 x hx.le).2
  have h' := (taylor_alternate 8 (2*x) (by linarith)).1
  norm_num [sinT, Finset.sum_range_succ, Nat.factorial] at h
  norm_num [cosT, Finset.sum_range_succ, Nat.factorial] at h'
  have e : (sinc x - sinc x^2)/x^2 = (x*sin x - (1 - cos (2*x))/2)/x^4 := by
    rw [sinc_of_ne_zero hx.ne', cos_two_mul, cos_sq']
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h hx.le
  nlinarith

/-- The mass of `(sinc - sinc²)/x²` beyond `π` is above `-0.0232`. -/
theorem gapTail_pi : -(232/10000) ≤ ∫ x in Ioi π, (sinc x - sinc x^2)/x^2 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have I := sinc_gap_integral
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0:ℝ)) (b := π)) measurableSet_Ioi
    (I.1.mono_set Ioc_subset_Ioi_self) (I.1.mono_set (Ioi_subset_Ioi pi_pos.le))
  rw [Ioc_union_Ioi_eq_Ioi pi_pos.le, I.2] at hsplit
  let P : ℝ → ℝ := fun x => 1/6 - 13/360*x^2 + 1/336*x^4 - 251/1814400*x^6 + 2/467775*x^8
    - 4/42567525*x^10 + 1/638512875*x^12
  let Q : ℝ → ℝ := fun x => 1/6*x - 13/1080*x^3 + 1/1680*x^5 - 251/12700800*x^7 + 2/4209975*x^9
    - 4/468242775*x^11 + 1/8300667375*x^13
  have hd (x : ℝ) : HasDerivAt Q (P x) x := by
    have m (n : ℕ) (c : ℝ) := (hasDerivAt_pow (n+1) x).const_mul c
    have := ((((((m 0 (1/6)).sub (m 2 (13/1080))).add (m 4 (1/1680))).sub
      (m 6 (251/12700800))).add (m 8 (2/4209975))).sub (m 10 (4/468242775))).add
      (m 12 (1/8300667375))
    convert this using 1
    · funext x; simp [Q]
    · simp only [P]; push_cast; ring
  have hP : Continuous P := by unfold P; fun_prop
  have h1 : ∫ x in Ioc 0 π, P x = Q π - Q 0 := by
    rw [← intervalIntegral.integral_of_le pi_pos.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hP.intervalIntegrable _ _)
  have h2 : ∫ x in Ioc 0 π, (sinc x - sinc x^2)/x^2 ≤ ∫ x in Ioc 0 π, P x :=
    setIntegral_mono_on (I.1.mono_set Ioc_subset_Ioi_self)
      ((hP.integrableOn_Icc (a := 0) (b := π)).mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      fun x hx => gap_poly hx.1
  have h3 : Q 0 = 0 := by simp [Q]
  have h4 : Q π ≤ π/12 + 232/10000 := by
    have lo (n : ℕ) : (3.141592:ℝ)^n ≤ π^n := pow_le_pow_left₀ (by norm_num) p1.le n
    have hi (n : ℕ) : π^n ≤ (3.141593:ℝ)^n := pow_le_pow_left₀ pi_pos.le p2.le n
    have a3 := lo 3
    have a5 := hi 5
    have a7 := lo 7
    have a9 := hi 9
    have a11 := lo 11
    have a13 := hi 13
    simp only [Q]
    norm_num at a3 a5 a7 a9 a11 a13 p1 p2 ⊢
    linarith
  linarith

/-- Integration by parts for the sine tail. -/
theorem sine_tail {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun x => sin x/x^3) (Ioi z) ∧ |∫ x in Ioi z, sin x/x^3| ≤ 2/z^3 := by
  have t3 := pow_tail (n := 3) (by norm_num) hz
  have t4 := pow_tail (n := 4) (by norm_num) hz
  have i₁ : IntegrableOn (fun x => sin x/x^3) (Ioi z) := by
    refine Integrable.mono' t3.1
      (by fun_prop : Measurable fun x : ℝ => sin x/x^3).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have : 0 < x := hz.trans hx
    rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos (by positivity : 0 < x^3)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one x) (by positivity)
  have b₂ : ∀ᵐ x ∂(volume.restrict (Ioi z)), ‖cos x/x^4‖ ≤ 1/x^4 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have : 0 < x := hz.trans hx
    rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos (by positivity : 0 < x^4)]
    exact div_le_div_of_nonneg_right (abs_cos_le_one x) (by positivity)
  have i₂ : IntegrableOn (fun x => cos x/x^4) (Ioi z) :=
    Integrable.mono' t4.1 (by fun_prop : Measurable fun x : ℝ => cos x/x^4).aestronglyMeasurable b₂
  have hd (x : ℝ) (hx : x ∈ Ici z) :
      HasDerivAt (fun x => -(cos x/x^3)) (sin x/x^3 + 3*(cos x/x^4)) x := by
    have : 0 < x := hz.trans_le hx
    refine (((hasDerivAt_cos x).div (hasDerivAt_pow 3 x) (by positivity)).neg).congr_deriv ?_
    push_cast
    field_simp
    ring
  have lim : Filter.Tendsto (fun x : ℝ => -(cos x/x^3)) Filter.atTop (nhds 0) := by
    rw [← neg_zero]
    refine Filter.Tendsto.neg (squeeze_zero_norm' (a := fun x : ℝ => (x^3)⁻¹) ?_
      ((Filter.tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).inv_tendsto_atTop))
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos (by positivity : 0 < x^3), ← one_div]
    exact div_le_div_of_nonneg_right (abs_cos_le_one x) (by positivity)
  have ftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd (i₁.add (i₂.const_mul 3)) lim
  rw [integral_add i₁ (i₂.const_mul 3), integral_const_mul] at ftc
  refine ⟨i₁, ?_⟩
  have c1 : |∫ x in Ioi z, cos x/x^4| ≤ 1/(3*z^3) := by
    have := norm_integral_le_of_norm_le t4.1 b₂
    rw [t4.2] at this
    norm_num at this ⊢
    exact this
  have c2 : |cos z/z^3| ≤ 1/z^3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < z^3)]
    exact div_le_div_of_nonneg_right (abs_cos_le_one z) (by positivity)
  have e : (∫ x in Ioi z, sin x/x^3) = cos z/z^3 - 3*∫ x in Ioi z, cos x/x^4 := by linarith
  rw [e]
  have e2 : (2:ℝ)/z^3 = 1/z^3 + 3*(1/(3*z^3)) := by field_simp; norm_num
  rw [e2]
  refine (abs_sub _ _).trans (add_le_add c2 ?_)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith

theorem sin_chord {x : ℝ} (h1 : π ≤ x) (h2 : x ≤ 3*π/2) : 2/π*(x - π) ≤ -sin x := by
  have h := mul_le_sin (x := x - π) (by linarith) (by linarith)
  rwa [sin_sub_pi] at h

/-- Scale-free lower bound for the tail integral of `sinc (1 - sinc)`. -/
theorem gapTail_bound {z : ℝ} (hz : 0 < z) :
    -(783/10000) ≤ z * ∫ x in Ioi z, (sinc x - sinc x^2)/x^2 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have G := gapTail_pi
  set g : ℝ → ℝ := fun x => (sinc x - sinc x^2)/x^2 with hg
  have ig {c : ℝ} (hc : 0 < c) : IntegrableOn g (Ioi c) := gapTail_integrable hc
  have split {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      ∫ x in Ioi a, g x = (∫ x in Ioc a b, g x) + ∫ x in Ioi b, g x := by
    rw [← Ioc_union_Ioi_eq_Ioi hab, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((ig ha).mono_set Ioc_subset_Ioi_self) (ig (ha.trans_le hab))]
  rcases le_total z π with h|h
  · have pos : 0 ≤ ∫ x in Ioc z π, g x := by
      refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
      have x0 : 0 < x := hz.trans hx.1
      have s0 : 0 ≤ sinc x := by
        rw [sinc_of_ne_zero x0.ne']
        exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi x0.le hx.2) x0.le
      have s1 := sinc_le_one x
      exact div_nonneg (by nlinarith) (sq_nonneg _)
    rw [split hz h]
    nlinarith
  -- the gain between `π` and `c`, from the chord bound for sine
  have gain {c : ℝ} (hc : π ≤ c) (hc2 : c ≤ 3*π/2) :
      ∫ x in Ioc π c, g x ≤ -((c - π)^2/(π^2*c^2)) := by
    have hcp : 0 < c := pi_pos.trans_le hc
    have hd (x : ℝ) (hx : x ∈ uIcc π c) :
        HasDerivAt (fun x => -((x - π)^2/(π^2*x^2))) (-(2/π*(x-π)/x^3)) x := by
      rw [uIcc_of_le hc] at hx
      have x0 : 0 < x := pi_pos.trans_le hx.1
      have := ((((hasDerivAt_id' x).sub_const π).pow 2).div
        ((hasDerivAt_pow 2 x).const_mul (π^2)) (by positivity)).neg
      refine this.congr_deriv ?_
      have := pi_pos.ne'
      simp only [Pi.pow_apply]
      push_cast
      field_simp
      ring
    have ci : ContinuousOn (fun x => -(2/π*(x-π)/x^3)) (uIcc π c) := by
      rw [uIcc_of_le hc]
      refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_).neg
      exact pow_ne_zero 3 (pi_pos.trans_le hx.1).ne'
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ci.intervalIntegrable
    rw [intervalIntegral.integral_of_le hc, sub_self] at ftc
    have : ∫ x in Ioc π c, g x ≤ ∫ x in Ioc π c, -(2/π*(x-π)/x^3) := by
      have ii := (ci.intervalIntegrable (μ := volume)).1
      refine setIntegral_mono_on ((ig pi_pos).mono_set Ioc_subset_Ioi_self) ii
        measurableSet_Ioc fun x hx => ?_
      have x0 : 0 < x := pi_pos.trans hx.1
      have s := sin_chord hx.1.le (hx.2.trans hc2)
      have e : g x = -(-sin x/x^3) - sin x^2/x^4 := by
        simp only [hg, sinc_of_ne_zero x0.ne']; field_simp
      rw [e]
      have : 2/π*(x-π)/x^3 ≤ -sin x/x^3 := div_le_div_of_nonneg_right s (by positivity)
      have : 0 ≤ sin x^2/x^4 := by positivity
      linarith
    rw [ftc] at this
    simpa using this
  rcases le_total z (3*π/2) with h2|h2
  · have S := split pi_pos h
    have K := gain h h2
    have low : -(232/10000) + (z-π)^2/(π^2*z^2) ≤ ∫ x in Ioi z, g x := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low hz.le)
    have e : z*(-(232/10000) + (z-π)^2/(π^2*z^2)) =
        (-(232/10000)*π^2*z^2 + (z-π)^2)/(π^2*z) := by
      have := pi_pos.ne'
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    -- a quadratic in `z` with negative discriminant
    have q1 : 9.8696 ≤ π^2 := by nlinarith [pi_gt_d6]
    have q2 : π^2 ≤ 9.86961 := by nlinarith [pi_lt_d6, pi_pos]
    have A : 0 ≤ (9.86961 - π^2)*z^2 := mul_nonneg (by linarith) (sq_nonneg _)
    have B : 0 ≤ (π^2 - 9.8696)*z := mul_nonneg (by linarith) hz.le
    have p3 := pi_lt_d6
    have C : 0 ≤ (3.141593 - π)*z := mul_nonneg (by linarith) hz.le
    norm_num at A B C q1 q2 p3 ⊢
    nlinarith [sq_nonneg (z - 3.5734)]
  · rcases le_total z (2*π) with h3|h3
    · have S := split (a := π) (b := 3*π/2) pi_pos (by linarith)
      have S' := split (a := 3*π/2) (b := z) (by positivity) h2
      have K := gain (c := 3*π/2) (by linarith) le_rfl
      have e : (3*π/2 - π)^2/(π^2*(3*π/2)^2) = 1/(9*π^2) := by
        have := pi_pos.ne'
        field_simp; norm_num
      rw [e] at K
      have N : ∫ x in Ioc (3*π/2) z, g x ≤ 0 := by
        refine setIntegral_nonpos measurableSet_Ioc fun x hx => ?_
        have x0 : 0 < x := by linarith [hx.1]
        have s0 : sinc x ≤ 0 := by
          rw [sinc_of_ne_zero x0.ne']
          refine div_nonpos_of_nonpos_of_nonneg ?_ x0.le
          rw [← sin_sub_two_pi]
          exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.2]) (by linarith [hx.1])
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (sinc x)]) (sq_nonneg _)
      have q : 112/10000 ≤ 1/(9*π^2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [pi_pos]
      have low : -(120/10000) ≤ ∫ x in Ioi z, g x := by linarith
      nlinarith
    · have t4 := pow_tail (n := 4) (by norm_num) hz
      obtain ⟨i, b⟩ := sine_tail hz
      have low : (∫ x in Ioi z, sin x/x^3) - ∫ x in Ioi z, 1/x^4 ≤ ∫ x in Ioi z, g x := by
        rw [← integral_sub i t4.1]
        refine setIntegral_mono_on (i.sub t4.1) (ig hz) measurableSet_Ioi fun x hx => ?_
        have x0 : 0 < x := hz.trans hx
        have e : g x = sin x/x^3 - sin x^2/x^4 := by
          simp only [hg, sinc_of_ne_zero x0.ne']; field_simp
        rw [e]
        exact sub_le_sub_left (div_le_div_of_nonneg_right (sin_sq_le_one x) (by positivity)) _
      have b' := (abs_le.mp b).1
      rw [t4.2] at low
      norm_num at low
      have : -(7/(3*z^3)) ≤ ∫ x in Ioi z, g x := by
        have e : (7:ℝ)/(3*z^3) = 2/z^3 + 1/(3*z^3) := by field_simp; norm_num
        have e2 : (1:ℝ)/(3*z^3) = (z^3)⁻¹*(1/3) := by field_simp
        rw [e, e2]; linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this hz.le)
      have e : z * -(7/(3*z^3)) = -(7/(3*z^2)) := by field_simp
      rw [e, neg_le_neg_iff, div_le_iff₀ (by positivity)]
      nlinarith

/-! ### Reaching a level before the first zero -/

/-- Before the stop, a level below one that is reached at `l*t` is already reached at an
unstopped frequency in `[t, l*t]`. -/
theorem Curve.reach_unstopped {φ : ℝ → ℝ} (H : Curve φ) {t l y : ℝ} (ht : 0 < t) (hl : 1 ≤ l)
    (hs : t ∉ stopSet φ) (hy0 : 0 ≤ y) (hy : y < stopR φ (l*t)) (hy1 : y < 1) :
    ∃ τ, t ≤ τ ∧ τ ≤ l*t ∧ τ ∉ stopSet φ ∧ y^2 < 1 - φ τ := by
  have hlt : t ≤ l*t := le_mul_of_one_le_left ht.le hl
  by_cases h : l*t ∈ stopSet φ
  swap
  · have : 0 < l*t := by positivity
    rw [stopR, ite_eq_right h, ite_eq_left this] at hy
    exact ⟨l*t, hlt, le_rfl, h, (lt_sqrt hy0).mp hy⟩
  obtain ⟨s, h0, h1, h2⟩ := h
  have hts : t ≤ s := by
    by_contra! q
    exact hs ⟨s, h0, q.le, h2⟩
  have hy2 : y^2 < 1 := by nlinarith
  obtain ⟨m, hm1, hm2⟩ := exists_between hy2
  have hgap : Continuous fun τ => 1 - φ τ := continuous_const.sub H.cont
  let Z : Set ℝ := {τ | t ≤ τ ∧ m ≤ 1 - φ τ}
  have hZ : IsClosed Z := (isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_const hgap)
  have hb : BddBelow Z := ⟨t, fun τ hτ => hτ.1⟩
  have hsZ : s ∈ Z := ⟨hts, by linarith⟩
  have hmem : sInf Z ∈ Z := hZ.csInf_mem ⟨s, hsZ⟩ hb
  refine ⟨sInf Z, hmem.1, (csInf_le hb hsZ).trans h1, ?_, hm1.trans_le hmem.2⟩
  rintro ⟨r, r0, r1, r2⟩
  have htr : t ≤ r := by
    by_contra! q
    exact hs ⟨r, r0, q.le, r2⟩
  have g0 : 1 - φ t < 1 := gap_lt ht hs
  -- otherwise the level `m` would be crossed strictly earlier
  have hcross : ∃ c ∈ Icc t r, max m (1 - φ t) = 1 - φ c := by
    obtain ⟨c, hc, e⟩ := intermediate_value_Icc htr hgap.continuousOn
      (show max m (1 - φ t) ∈ Icc (1 - φ t) (1 - φ r) from
        ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩)
    exact ⟨c, hc, e.symm⟩
  obtain ⟨c, hc, e⟩ := hcross
  have hcZ : c ∈ Z := ⟨hc.1, by rw [← e]; exact le_max_left _ _⟩
  have : c = r := le_antisymm hc.2 (r1.trans (csInf_le hb hcZ))
  rw [this] at e
  have : max m (1 - φ t) < 1 := max_lt hm2 g0
  linarith

/-! ### Two density weights and their splice -/

theorem cubic_density {ν : Measure ℝ} (hν : IsMixing ν) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy1 : y < 1) : density (stopR (cf (unimodalLaw ν))) y * cubicW (x^2) ≤
      density (stopR (cf (unimodalLaw ν))) x * cubicW (y^2) := by
  have H := unimodal_curve hν
  set φ := cf (unimodalLaw ν) with hφ
  have hy : 0 < y := hx.trans_le hxy
  have hx2 : x^2 ≤ y^2 := pow_le_pow_left₀ hx.le hxy 2
  have hy2 : y^2 < 1 := by nlinarith
  have Wx := cubicW_pos (sq_nonneg x) (hx2.trans hy2.le)
  have Wy := cubicW_pos (sq_nonneg y) hy2.le
  have Wxy := cubicW_anti (sq_nonneg x) hx2
  have hl1 : 1 ≤ y*cubicW (x^2)/(x*cubicW (y^2)) :=
    (one_le_div (by positivity)).mpr (mul_le_mul hxy Wxy Wy.le hy.le)
  have h := H.density_of_step hx hy (by linarith : 0 < y*cubicW (x^2)/(x*cubicW (y^2)))
    fun t ht hr => ?_
  · have e : y*cubicW (x^2)/(x*cubicW (y^2))*x*density (stopR φ) y =
        y*(density (stopR φ) y*cubicW (x^2)/cubicW (y^2)) := by field_simp
    rw [e] at h
    exact (div_le_iff₀ Wy).mp (le_of_mul_le_mul_left h hy)
  · by_cases hs : t ∈ stopSet φ
    · rw [stopR, ite_eq_left hs]; linarith
    obtain ⟨τ, a, b, c, d⟩ := H.reach_unstopped ht hl1 hs hy.le hr hy1
    rw [stopR, ite_eq_right hs, ite_eq_left ht, lt_sqrt hx.le]
    by_contra! q
    have M := cubic_monotone hν ht (b := τ) (fun u hu => by
      have : u ∉ stopSet φ := fun ⟨r, r0, r1, r2⟩ => c ⟨r, r0, r1.trans hu.2, r2⟩
      exact (Curve.gap_lt (ht.trans_le hu.1) this).le) (left_mem_Icc.mpr a) (right_mem_Icc.mpr a) a
    have τ0 := ht.trans_le a
    have g1 := unimodal_gap_pos hν ht
    have g2 := unimodal_gap_pos hν τ0
    have g3 := Curve.gap_lt τ0 c
    simp only [← hφ] at M g1 g2
    generalize 1 - φ t = D at *
    generalize 1 - φ τ = D' at *
    have WD := cubicW_pos g1.le (q.trans (hx2.trans hy2.le))
    have WD' := cubicW_pos g2.le g3.le
    have m1 : cubicW (x^2) ≤ cubicW D := cubicW_anti g1.le q
    have m2 : cubicW D' ≤ cubicW (y^2) := cubicW_anti (sq_nonneg y) d.le
    rw [div_le_div_iff₀ g1 g2] at M
    have b' : τ*(x*cubicW (y^2)) ≤ y*cubicW (x^2)*t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at b
      exact b
    -- chain the monotone quantity with the two level bounds
    have s1 : t^2*cubicW (x^2)^2*D' ≤ t^2*cubicW D^2*D' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ Wx.le m1 2) (sq_nonneg _)) g2.le
    have s2 : τ^2*cubicW D'^2*D ≤ τ^2*cubicW (y^2)^2*x^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ WD'.le m2 2) (sq_nonneg _)) q
        g1.le (by positivity)
    have s3 := pow_le_pow_left₀ (by positivity) b' 2
    have s4 : t^2*cubicW (x^2)^2*y^2 < t^2*cubicW (x^2)^2*D' :=
      mul_lt_mul_of_pos_left d (by positivity)
    have e1 : (τ*(x*cubicW (y^2)))^2 = τ^2*cubicW (y^2)^2*x^2 := by ring
    have e2 : (y*cubicW (x^2)*t)^2 = t^2*cubicW (x^2)^2*y^2 := by ring
    rw [e1, e2] at s3
    linarith

theorem line_density {ν : Measure ℝ} (hν : IsMixing ν) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy1 : y < 1) : density (stopR (cf (unimodalLaw ν))) y * (x*(2 - x^2)) ≤
      density (stopR (cf (unimodalLaw ν))) x * (y*(2 - y^2)) := by
  have H := unimodal_curve hν
  set φ := cf (unimodalLaw ν) with hφ
  have hy : 0 < y := hx.trans_le hxy
  have hx2 : x^2 ≤ y^2 := pow_le_pow_left₀ hx.le hxy 2
  have hy2 : y^2 < 1 := by nlinarith
  have ax : 0 < 2 - x^2 := by linarith
  have ay : 0 < 2 - y^2 := by linarith
  have hl1 : 1 ≤ (2 - x^2)/(2 - y^2) := (one_le_div ay).mpr (by linarith)
  have h := H.density_of_step hx hy (by linarith : 0 < (2 - x^2)/(2 - y^2)) fun t ht hr => ?_
  · rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ ay] at h
    linarith
  · by_cases hs : t ∈ stopSet φ
    · rw [stopR, ite_eq_left hs]; linarith
    obtain ⟨τ, a, b, _, d⟩ := H.reach_unstopped ht hl1 hs hy.le hr hy1
    rw [stopR, ite_eq_right hs, ite_eq_left ht, lt_sqrt hx.le]
    by_contra! q
    have τ0 := ht.trans_le a
    have M := line_monotone hν (show t ∈ Ioi 0 from ht) (show τ ∈ Ioi 0 from τ0) a
    simp only [← hφ] at M
    rw [div_mul_eq_mul_div, le_div_iff₀ ay] at b
    have s1 : τ*(1 + φ τ) < τ*(2 - y^2) := mul_lt_mul_of_pos_left (by linarith) τ0
    have s2 : t*(2 - x^2) ≤ t*(1 + φ t) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    linarith

/-- The constant matching the two weights at `s = 9/10`. -/
def spliceC : ℝ := 9/10*(2 - (9/10)^2)/cubicW ((9/10)^2)

/-- The cubic weight up to `9/10` and the line weight beyond it. -/
def spliceW (s : ℝ) : ℝ := if s ≤ 9/10 then spliceC*cubicW (s^2) else s*(2 - s^2)

theorem spliceC_pos : 0 < spliceC := by
  unfold spliceC cubicW; norm_num

theorem splice_match : spliceC*cubicW ((9/10)^2) = 9/10*(2 - (9/10)^2) := by
  unfold spliceC cubicW; norm_num

theorem spliceW_continuous : Continuous spliceW := by
  have : Continuous cubicW := by unfold cubicW; fun_prop
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  rintro s rfl
  exact splice_match

theorem spliceW_pos {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : 0 < spliceW s := by
  have h2 : s^2 ≤ 1 := by nlinarith
  unfold spliceW
  split_ifs
  · exact mul_pos spliceC_pos (cubicW_pos (sq_nonneg s) h2)
  · exact mul_pos h0 (by linarith)

theorem splice_density {ν : Measure ℝ} (hν : IsMixing ν) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (hy1 : y < 1) : density (stopR (cf (unimodalLaw ν))) y * spliceW x ≤
      density (stopR (cf (unimodalLaw ν))) x * spliceW y := by
  have low {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :=
    mul_le_mul_of_nonneg_left (cubic_density hν ha hab hb) spliceC_pos.le
  have high {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) := line_density hν ha hab hb
  set ρ := density (stopR (cf (unimodalLaw ν)))
  have ρ0 (s : ℝ) : 0 ≤ ρ s := Curve.density_nonneg s
  unfold spliceW
  split_ifs with h1 h2 h2
  · linarith [low hx hxy hy1]
  · have a := low hx h1 (by norm_num)
    have b := high (a := 9/10) (by norm_num) (not_le.mp h2).le hy1
    rw [← splice_match] at b
    have hc := cubicW_pos (d := (9/10)^2) (by norm_num) (by norm_num)
    have wx := cubicW_pos (sq_nonneg x) (by nlinarith : x^2 ≤ 1)
    have wy : 0 < y*(2 - y^2) := mul_pos (hx.trans_le hxy) (by nlinarith)
    have hc' := mul_pos spliceC_pos hc
    -- multiply the two comparisons through the common value at `9/10`
    have m1 := mul_le_mul_of_nonneg_right b (mul_pos spliceC_pos wx).le
    have m2 := mul_le_mul_of_nonneg_right a wy.le
    refine le_of_mul_le_mul_right ?_ hc'
    linarith
  · exact absurd (hxy.trans h2) h1
  · exact high hx hxy hy1

/-! ### Exact polynomial integrals -/

/-- Horner evaluation of a coefficient list. -/
def evalL : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => a + x*evalL l x

def primL : ℕ → List ℝ → ℝ → ℝ
  | _, [], _ => 0
  | n, a :: l, x => a*x^(n+1)/(n+1) + primL (n+1) l x

theorem primL_deriv (l : List ℝ) : ∀ (n : ℕ) (x : ℝ),
    HasDerivAt (primL n l) (x^n*evalL l x) x := by
  induction l with
  | nil => intro n x; simpa [primL, evalL] using hasDerivAt_const x (0:ℝ)
  | cons a l ih =>
    intro n x
    have h := (((hasDerivAt_pow (n+1) x).const_mul a).div_const ((n:ℝ)+1)).add (ih (n+1) x)
    refine h.congr_deriv ?_
    have : (n:ℝ)+1 ≠ 0 := by positivity
    simp only [evalL]
    push_cast
    field_simp
    ring

theorem evalL_continuous (l : List ℝ) : Continuous (evalL l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact continuous_const.add (continuous_id.mul ih)

theorem evalL_integral (l : List ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Ioc a b, evalL l x = primL 0 l b - primL 0 l a := by
  rw [← intervalIntegral.integral_of_le hab]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primL 0 l) (a := a) (b := b)
    (f' := evalL l) (fun x _ => by simpa using primL_deriv l 0 x)
    ((evalL_continuous l).intervalIntegrable _ _)
  exact h

/-- The exact weighted kernel integral at `K = 2`, `M = 8` exceeds the tail loss. -/
theorem two_margin : 6264/10000 < ∫ s in Ioo (0:ℝ) 1, gapKernel 2 8 s * spliceW s := by
  have hc : Continuous fun s => gapKernel 2 8 s * spliceW s :=
    (gapKernel_continuous 2 8).mul spliceW_continuous
  have ii : IntegrableOn (fun s => gapKernel 2 8 s * spliceW s) (Ioc 0 1) :=
    (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  have u : Ioc (0:ℝ) (9/10) ∪ Ioc (9/10) 1 = Ioc 0 1 :=
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← u, setIntegral_union
    (Set.disjoint_left.mpr fun x (h1 : x ∈ Ioc (0:ℝ) (9/10)) (h2 : x ∈ Ioc (9/10:ℝ) 1) =>
      absurd h1.2 (not_le.mpr h2.1)) measurableSet_Ioc
    (ii.mono_set (u ▸ subset_union_left)) (ii.mono_set (u ▸ subset_union_right))]
  let l₁ : List ℝ := [0, 0, 80, 0, -(348), 0, 6077/10, 0, -(31633/50), 0, 4011/10, 0, -(287/2), 0, 1073/50, 0, 69/50, 0, -(27/50)]
  let l₂ : List ℝ := [0, 0, 0, 160, 0, -(752), 0, 1456, 0, -(1680), 0, 1232, 0, -(560), 0, 144, 0, -(16)]
  have e₁ : ∫ s in Ioc (0:ℝ) (9/10), gapKernel 2 8 s * spliceW s =
      spliceC*(primL 0 l₁ (9/10) - primL 0 l₁ 0) := by
    rw [← evalL_integral l₁ (by norm_num), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [spliceW, ite_eq_left hs.2, gapKernel, cubicW, l₁, evalL]
    norm_num
    ring
  have e₂ : ∫ s in Ioc (9/10:ℝ) 1, gapKernel 2 8 s * spliceW s =
      primL 0 l₂ 1 - primL 0 l₂ (9/10) := by
    rw [← evalL_integral l₂ (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [spliceW, ite_eq_right (not_le.mpr hs.1), gapKernel, l₂, evalL]
    norm_num
    ring
  rw [e₁, e₂]
  simp only [l₁, l₂, primL, spliceC, cubicW]
  norm_num

/-- **Two classes.** Eight other dealers suffice for every symmetric unimodal law. -/
theorem two_unimodal_gain {ν : Measure ℝ} (hν : IsMixing ν) : 0 < gain (unimodalLaw ν) 2 8 := by
  have S := unimodal_isSymLaw hν
  have := S.prob
  have := hν.prob
  have H := unimodal_curve hν
  refine weighted_curve_gain S.symm S.integrable H le_rfl (by norm_num) spliceW_continuous
    (fun s => spliceW_pos) (splice_density hν) (c := 6264/10000) (by norm_num) ?_ ?_
  · refine tail_loss hν.nonneg H (g := fun x => 8*(sinc x - sinc x^2)) (C := 16) (by fun_prop)
      (fun x => ?_) (by norm_num) (by simp) (fun z hz => ?_) (fun t => ?_) ?_
    · have a := neg_one_le_sinc x
      have b := sinc_le_one x
      rw [abs_le]
      constructor <;> nlinarith
    · have e : (fun x => 8*(sinc x - sinc x^2)/x^2) = fun x => 8*((sinc x - sinc x^2)/x^2) := by
        funext x; ring
      rw [e, integral_const_mul]
      linarith [gapTail_bound hz]
    · have f := sinc_mix_integrable (ν := ν) t
      have f2 : Integrable (fun y => sinc (t*y)^2) ν :=
        Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y => by
          rw [norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _))
      have J : (∫ y, sinc (t*y) ∂ν)^2 ≤ ∫ y, sinc (t*y)^2 ∂ν := by
        set m := ∫ y, sinc (t*y) ∂ν with hm
        have := integral_mono (((f.const_mul (2*m)).sub (integrable_const (m^2)))) f2 fun y => by
          simp only [Pi.sub_apply]; nlinarith [sq_nonneg (sinc (t*y) - m)]
        simp only [Pi.sub_apply] at this
        rw [integral_sub (f.const_mul _) (integrable_const _), integral_const_mul, ← hm] at this
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
        linarith
      rw [integral_const_mul, integral_sub f f2]
      rw [← unimodal_cf hν] at J ⊢
      have e : h 2 8 (cf (unimodalLaw ν) t) + 1 =
          8*(cf (unimodalLaw ν) t - cf (unimodalLaw ν) t^2) + cf (unimodalLaw ν) t^8 := by
        simp only [h]; norm_num; ring
      rw [e]
      have : 0 ≤ cf (unimodalLaw ν) t^8 := by positivity
      linarith
    · simp only [add_div]
      exact ((gain_represents S.symm S.integrable (by norm_num) _).integrable.mono_set
        fun t ht => stopSet_pos ht).add H.stopMass_integrable
  · have : spliceW 1 = 1 := by
      rw [spliceW, ite_eq_right (by norm_num)]; norm_num
    rw [this, mul_one]
    exact two_margin

theorem unimodal_clearing_two {μ : Measure ℝ} (hμ : IsUnimodalLaw μ) {M : ℕ} (hm : 8 ≤ M) :
    0 < gain μ 2 M := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  have S := unimodal_isSymLaw hν
  have := S.prob
  exact gain_pos_mono S.symm S.integrable (by omega) hm (two_unimodal_gain hν)

end DuffieZhu
