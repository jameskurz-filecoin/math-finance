module
public import DuffieZhu.UniformUpper

@[expose] public noncomputable section

/-! ## Sharpness: the uniform law fails one dealer below the threshold

For `U` uniform on `[-1,1]` the saving is negative at `(K, M) = (2, 7)` and at `M = 4K-2` for
every `K ≥ 3`. With monotonicity in `M` this gives the exact thresholds for the class of
symmetric unimodal laws. -/

namespace DuffieZhu
open Real MeasureTheory Set

/-! ### Two classes -/

theorem uniform_two_seven : gain uniformLaw 2 7 < 0 := by
  have L := uniform_mom_lower (M := 7) (by norm_num)
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  rw [gaussM_zero] at L
  have r : (1.64:ℝ) ≤ √(π/((7:ℕ)/6)) := by
    apply le_sqrt_of_sq_le
    norm_num
    linarith
  have t : 1/((((7:ℕ):ℝ)+1)*π^(7+1)) ≤ 1/1000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) pi_gt_three.le (7+1)
    norm_num at this ⊢
    linarith
  have s : (2:ℝ) ≤ 2 + 3/185/(((7:ℕ):ℝ)/6) - 135/4/185^2/(((7:ℕ):ℝ)/6)^2 := by norm_num
  have m : 7/6*(1.64/2)*2 ≤ ((7:ℕ):ℝ)/6*(√(π/((7:ℕ)/6))/2)*
      (2 + 3/185/(((7:ℕ):ℝ)/6) - 135/4/185^2/(((7:ℕ):ℝ)/6)^2) := by
    refine mul_le_mul ?_ s (by norm_num) (by positivity)
    push_cast
    linarith
  have : 7/6*(π/2) < mom uniformLaw 7*(π/2) := by
    norm_num at m L t ⊢
    linarith
  have := lt_of_mul_lt_mul_right this (by positivity)
  rw [gain, show 2-1 = 1 by rfl, uniform_mom_two, uniform_mom_one]
  norm_num
  linarith

/-! ### The third uniform moment -/

/-- Characteristic function of the sum of a variable and an independent uniform. -/
theorem cos_add_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS : Measurable S) (t : ℝ) :
    ∫ p : Ω × ℝ, cos (t*(S p.1 + p.2)) ∂(P.prod uniformLaw) = (∫ ω, cos (t*S ω) ∂P)*sinc t := by
  rw [integral_prod _ (Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    (Filter.Eventually.of_forall fun p => abs_cos_le_one _)), ← integral_mul_const]
  congr 1
  funext ω
  have i₁ : Integrable (fun y : ℝ => cos (t*S ω)*cos (t*y)) uniformLaw :=
    (cos_integrable t).const_mul _
  have i₂ : Integrable (fun y : ℝ => sin (t*S ω)*sin (t*y)) uniformLaw :=
    (Integrable.of_bound (by fun_prop) 1
      (Filter.Eventually.of_forall fun y => abs_sin_le_one _)).const_mul _
  simp only [mul_add, cos_add]
  rw [integral_sub i₁ i₂, integral_const_mul, integral_const_mul, sin_integral_zero uniform_neg,
    mul_zero, sub_zero]
  exact congrArg _ (uniform_cf t)

/-- The clipped square that measures the increment from a third uniform. -/
def clip (v : ℝ) : ℝ := max (1 - |v|) 0^2

theorem clip_continuous : Continuous clip := by unfold clip; fun_prop

theorem clip_bound (v : ℝ) : ‖clip v‖ ≤ 1 := by
  have h : max (1 - |v|) 0 ≤ 1 := max_le (by linarith [abs_nonneg v]) zero_le_one
  rw [norm_eq_abs, clip, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (le_max_right _ _) h

theorem uniform_shift_all (s : ℝ) : ∫ u, |s + u| ∂uniformLaw = |s| + clip s/2 := by
  rcases le_total |s| 1 with h|h
  · rw [uniform_shift h, clip, max_eq_left (by linarith), ← sq_abs s]
    ring
  · rw [clip, max_eq_right (by linarith)]
    have hi : Integrable (fun u : ℝ => u) uniformLaw :=
      (integrable_norm_iff (f := fun x : ℝ => x) (by fun_prop)).mp uniform_isSymLaw.integrable
    have z : ∫ u, u ∂uniformLaw = 0 := by rw [uniform_integral, integral_id]; norm_num
    rcases le_total 0 s with q|q
    · rw [abs_of_nonneg q] at h ⊢
      rw [integral_congr_ae (g := fun u => s + u) (uniform_mem.mono fun u hu =>
        abs_of_nonneg (by linarith [(abs_le.mp hu).1])), integral_add (integrable_const _) hi, z]
      simp
    · rw [abs_of_nonpos q] at h ⊢
      rw [integral_congr_ae (g := fun u => -s - u) (uniform_mem.mono fun u hu => by
        have := (abs_le.mp hu).2
        change |s + u| = _
        rw [abs_of_nonpos (by linarith)]; ring), integral_sub (integrable_const _) hi, z]
      simp

theorem clip_shift {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∫ u, clip (x + u) ∂uniformLaw = (2 - x^3)/6 := by
  rw [uniform_integral, intervalIntegral.integral_comp_add_left (fun v => clip v) x]
  have ii (a b : ℝ) : IntervalIntegrable clip volume a b := clip_continuous.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii (x + -1) 0) (ii 0 (x+1)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii 0 1) (ii 1 (x+1))]
  have e₁ : ∫ v in (x + -1)..0, clip v = ∫ v in (x + -1)..0, (v + 1)^2 :=
    intervalIntegral.integral_congr fun v hv => by
      rw [uIcc_of_le (by linarith)] at hv
      simp only [clip, abs_of_nonpos hv.2]
      rw [max_eq_left (by linarith [hv.1])]; ring
  have e₂ : ∫ v in (0:ℝ)..1, clip v = ∫ v in (0:ℝ)..1, (1 - v)^2 :=
    intervalIntegral.integral_congr fun v hv => by
      rw [uIcc_of_le zero_le_one] at hv
      simp only [clip, abs_of_nonneg hv.1]
      rw [max_eq_left (by linarith [hv.2])]
  have e₃ : ∫ v in (1:ℝ)..(x+1), clip v = ∫ v in (1:ℝ)..(x+1), (0:ℝ) :=
    intervalIntegral.integral_congr fun v hv => by
      rw [uIcc_of_le (by linarith)] at hv
      simp only [clip]
      rw [max_eq_right (by linarith [hv.1, le_abs_self v])]; norm_num
  rw [e₁, e₂, e₃, intervalIntegral.integral_comp_add_right (fun v => v^2) 1,
    intervalIntegral.integral_comp_sub_left (fun v => v^2) 1, integral_pow, integral_pow]
  norm_num
  ring

theorem clip_neg (v : ℝ) : clip (-v) = clip v := by simp [clip]

theorem clip_shift_abs {x : ℝ} (h : |x| ≤ 1) :
    ∫ u, clip (x + u) ∂uniformLaw = (2 - |x|^3)/6 := by
  rcases le_total 0 x with q|q
  · rw [abs_of_nonneg q] at h ⊢
    exact clip_shift q h
  · rw [abs_of_nonpos q] at h ⊢
    rw [← clip_shift (by linarith) h]
    have := integral_map (μ := uniformLaw) (φ := fun x => -x) (f := fun u => clip (-x + u))
      (by fun_prop) (clip_continuous.comp (by fun_prop)).aestronglyMeasurable
    rw [uniform_neg] at this
    rw [this]
    congr 1
    funext u
    rw [← clip_neg]
    congr 1; ring

theorem uniform_cube : ∫ u, |u|^3 ∂uniformLaw = 1/4 := by
  have c : Continuous fun u : ℝ => |u|^3 := by fun_prop
  rw [uniform_integral, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  have h₁ : ∫ u in (-1:ℝ)..0, |u|^3 = ∫ u in (-1:ℝ)..0, -u^3 :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le (by norm_num)] at hu
      simp only [abs_of_nonpos hu.2]; ring
  have h₂ : ∫ u in (0:ℝ)..1, |u|^3 = ∫ u in (0:ℝ)..1, u^3 :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le (by norm_num)] at hu
      simp only [abs_of_nonneg hu.1]
  rw [h₁, h₂, intervalIntegral.integral_neg, integral_pow, integral_pow]
  norm_num

/-- `E|U₁ + U₂ + U₃| = 13/16`. -/
theorem uniform_mom_three : mom uniformLaw 3 = 13/16 := by
  have S := uniform_isSymLaw
  have h : Integrable (fun x : ℝ => x) uniformLaw :=
    (integrable_norm_iff (f := fun x : ℝ => x) (by fun_prop)).mp S.integrable
  have h2 : Integrable (fun p : ℝ × ℝ => p.1 + p.2) (uniformLaw.prod uniformLaw) :=
    (h.comp_fst uniformLaw).add (h.comp_snd uniformLaw)
  have h3 : Integrable (fun q : (ℝ × ℝ) × ℝ => |(q.1.1 + q.1.2) + q.2|)
      ((uniformLaw.prod uniformLaw).prod uniformLaw) :=
    ((h2.comp_fst uniformLaw).add (h.comp_snd (uniformLaw.prod uniformLaw))).abs
  have c2 (t : ℝ) : ∫ p : ℝ × ℝ, cos (t*(p.1 + p.2)) ∂(uniformLaw.prod uniformLaw) =
      sinc t^2 := by
    rw [cos_add_uniform (S := fun x : ℝ => x) measurable_id, sq]
    exact congrArg (· * sinc t) (uniform_cf t)
  have R := abs_cost (P := (uniformLaw.prod uniformLaw).prod uniformLaw)
    (S := fun q => (q.1.1 + q.1.2) + q.2) (by fun_prop) h3
  simp only [cos_add_uniform (P := uniformLaw.prod uniformLaw) (S := fun p : ℝ × ℝ => p.1 + p.2)
    (by fun_prop), c2] at R
  have R' : Represents (fun t => (1 - cf uniformLaw t^3)/t^2)
      (∫ q : (ℝ × ℝ) × ℝ, |(q.1.1 + q.1.2) + q.2| ∂((uniformLaw.prod uniformLaw).prod uniformLaw)) := by
    simpa only [uniform_cf, ← pow_succ] using R
  rw [(mom_cost S.symm S.integrable 3).unique R', integral_prod _ h3]
  simp only [uniform_shift_all]
  have ic : Integrable (fun p : ℝ × ℝ => clip (p.1 + p.2)) (uniformLaw.prod uniformLaw) :=
    Integrable.of_bound (clip_continuous.comp (by fun_prop)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => clip_bound _)
  have e2 : ∫ p : ℝ × ℝ, |p.1 + p.2| ∂(uniformLaw.prod uniformLaw) = 2/3 := by
    have R2 := abs_cost (P := uniformLaw.prod uniformLaw) (S := fun p => p.1 + p.2)
      (by fun_prop) h2.abs
    simp only [c2] at R2
    rw [← uniform_mom_two]
    refine R2.unique ?_
    simpa only [uniform_cf] using mom_cost S.symm S.integrable 2
  have e3 : ∫ p : ℝ × ℝ, clip (p.1 + p.2) ∂(uniformLaw.prod uniformLaw) = 7/24 := by
    rw [integral_prod _ ic, integral_congr_ae (g := fun x => (2 - |x|^3)/6)
      (uniform_mem.mono fun x hx => clip_shift_abs hx), integral_div,
      integral_sub (integrable_const _) (Integrable.of_bound (by fun_prop) 1
        (uniform_mem.mono fun x hx => by
          rw [norm_eq_abs, abs_pow, abs_abs]; exact pow_le_one₀ (abs_nonneg _) hx)), uniform_cube]
    norm_num
  rw [integral_add h2.abs (ic.div_const 2), integral_div, e2, e3]
  norm_num

/-! ### Three classes -/

theorem uniform_three_ten : gain uniformLaw 3 10 < 0 := by
  have L := uniform_mom_lower (M := 10) (by norm_num)
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  rw [gaussM_zero] at L
  have r : (1.3729:ℝ) ≤ √(π/((10:ℕ)/6)) := by
    apply le_sqrt_of_sq_le
    norm_num at p1 ⊢
    linarith
  have t : 1/((((10:ℕ):ℝ)+1)*π^(10+1)) ≤ 1/1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) pi_gt_three.le (10+1)
    norm_num at this ⊢
    linarith
  have s : (2.0093:ℝ) ≤ 2 + 3/185/(((10:ℕ):ℝ)/6) - 135/4/185^2/(((10:ℕ):ℝ)/6)^2 := by norm_num
  have m : 10/6*(1.3729/2)*2.0093 ≤ ((10:ℕ):ℝ)/6*(√(π/((10:ℕ)/6))/2)*
      (2 + 3/185/(((10:ℕ):ℝ)/6) - 135/4/185^2/(((10:ℕ):ℝ)/6)^2) := by
    refine mul_le_mul ?_ s (by norm_num) (by positivity)
    push_cast
    linarith
  have : 35/24*(π/2) < mom uniformLaw 10*(π/2) := by
    norm_num at m L t p2 ⊢
    linarith
  have := lt_of_mul_lt_mul_right this (by positivity)
  rw [gain, show 3-1 = 2 by rfl, uniform_mom_three, uniform_mom_two]
  norm_num
  linarith

/-! ### Four or more classes -/

/-- The Gaussian majorant of the bilateral increment, with `n = K-1`. -/
def incU (n : ℝ) : ℝ :=
  1/6 - 73/1480/n + 33969/766640/n^2 - 1269/34225/n^3 + 24057/1095200/n^4

theorem uniform_increment_upper {n : ℕ} (hn : 3 ≤ n) {c b : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hb : π ≤ b)
    (tail : ∀ x > π, sinc x^n*(1 - sinc x)/x^2 ≤ (Ioi b).indicator (fun x => c*(1/x^p)) x) :
    (mom uniformLaw (n+1) - mom uniformLaw n)*(π/2) ≤
      gaussM 0 (n/6)*incU n + c*(1/((p-1)*b^(p-1))) := by
  have R := uniform_increment (K := n+1) (by omega)
  rw [Nat.add_sub_cancel] at R
  rw [← scale_eq, ← R.eq]
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  set a : ℝ := n/6 with ha
  have a0 : 0 < a := by positivity
  have b0 : 0 < b := pi_pos.trans_le hb
  let cs : Fin 7 → ℝ := ![1/6, -(1/120), 1/5040 - n/1110, n/22200, -(n/932400) + n^2/410700,
    -(n^2/8214000), n^2/344988000]
  have g (k : Fin 7) := (gaussM_integrable k.1 a0).const_mul (cs k)
  have t := pow_tail hp b0
  have ti : IntegrableOn ((Ioi b).indicator fun x : ℝ => c*(1/x^p)) ray :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr (t.1.const_mul c)).integrableOn
  have tv : ∫ x in ray, (Ioi b).indicator (fun x : ℝ => c*(1/x^p)) x =
      c*(1/((p-1)*b^(p-1))) := by
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi b0.le), integral_const_mul, t.2]
  have gs : IntegrableOn (fun x : ℝ => ∑ k : Fin 7, cs k*((x^2)^k.1*exp (-a*x^2))) ray :=
    integrable_finsetSum _ fun k _ => g k
  have e (x : ℝ) : ∑ k : Fin 7, cs k*((x^2)^k.1*exp (-a*x^2)) =
      exp (-a*x^2)*gaussP n (x^2)*(1/6 - x^2/120 + (x^2)^2/5040) := by
    simp only [Fin.sum_univ_succ, cs, gaussP]
    simp
    ring
  have key : (∫ x in ray, sinc x^n*(1 - sinc x)/x^2) ≤
      ∫ x in ray, ((∑ k : Fin 7, cs k*((x^2)^k.1*exp (-a*x^2))) +
        (Ioi b).indicator (fun x : ℝ => c*(1/x^p)) x) := by
    refine setIntegral_mono_on R.integrable (gs.add ti) measurableSet_Ioi fun x hx => ?_
    have x0 : 0 < x := hx
    have q : 0 ≤ 1/6 - x^2/120 + (x^2)^2/5040 := by nlinarith [sq_nonneg (x^2 - 21)]
    have m0 : 0 ≤ exp (-a*x^2)*gaussP n (x^2) := mul_nonneg (exp_pos _).le (gaussP_pos _ _)
    rw [e]
    rcases le_or_gt x π with h|h
    · rw [indicator_of_notMem (show x ∉ Ioi b from not_lt.mpr (h.trans hb)), add_zero,
        div_le_iff₀ (by positivity)]
      have m1 := sinc_pow_gauss n x0 h
      rw [← ha] at m1
      calc _ ≤ exp (-a*x^2)*gaussP n (x^2)*(x^2*(1/6 - x^2/120 + (x^2)^2/5040)) :=
            mul_le_mul m1 (gap_upper x0) (sub_nonneg.mpr (sinc_le_one x)) m0
        _ = _ := by ring
    · exact (tail x h).trans (le_add_of_nonneg_left (mul_nonneg m0 q))
  refine key.trans (le_of_eq ?_)
  rw [integral_add gs ti, integral_finsetSum _ fun k _ => g k, tv]
  congr 1
  simp only [integral_const_mul]
  change ∑ k : Fin 7, cs k*gaussM k.1 a = _
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := gaussM_vals a0
  have hna : (n:ℝ) = 6*a := by rw [ha]; ring
  simp only [Fin.sum_univ_succ, cs]
  simp [v1, v2, v3, v4, v5, v6]
  rw [incU, hna]
  field_simp
  ring

theorem incU_bound {n : ℝ} (hn : 4 ≤ n) :
    6*(2 + 1/(2*n) - 1/(16*n^2) + 1/(64*n^3))*incU n + 47/1000/n ≤
      2 + 3/185/((4*n+2)/6) - 135/4/185^2/((4*n+2)/6)^2 := by
  have n0 : 0 < n := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = 1/n := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; positivity
  have z1 : z ≤ 1/4 := by rw [hz]; exact one_div_le_one_div_of_le (by norm_num) hn
  have hnz : n = 1/z := by rw [hz]; field_simp
  have two : (0:ℝ) < 2 + z := by linarith
  have eA : 6*(2 + 1/(2*n) - 1/(16*n^2) + 1/(64*n^3))*incU n + 47/1000/n =
      6*(2 + z/2 - z^2/16 + z^3/64)*(1/6 - 73/1480*z + 33969/766640*z^2 - 1269/34225*z^3
        + 24057/1095200*z^4) + 47/1000*z := by
    rw [hnz, incU]; field_simp
  have eB : 2 + 3/185/((4*n+2)/6) - 135/4/185^2/((4*n+2)/6)^2 =
      (2*(2+z)^2 + 9/185*z*(2+z) - 135*9/4/185^2*z^2)/(2+z)^2 := by
    rw [hnz]; field_simp; ring
  rw [eA, eB, le_div_iff₀ (by positivity)]
  obtain ⟨w, hw⟩ : ∃ w, w = 1/4 - z := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by linarith
  have key : 0 ≤ z*(83918848/4625*w^8 + 152966488064/1197875*(z*w^7)
      + 92311101952/239575*(z^2*w^6) + 774521891888/1197875*(z^3*w^5)
      + 156295317118/239575*(z^4*w^4) + 271484172779/684500*(z^5*w^3)
      + 740729420309/5476000*(z^6*w^2) + 3138765957/153328*(z^7*w)
      + 312986842047/1226624000*z^8) := by positivity
  rw [← sub_nonneg]
  refine key.trans_eq ?_
  rw [hw]
  ring

theorem incU_pos {n : ℝ} (hn : 3 ≤ n) : 0 ≤ incU n := by
  have n0 : 0 < n := by linarith
  unfold incU
  have a : 73/1480/n ≤ 73/1480/3 := by gcongr
  have b : 1269/34225/n^3 ≤ 1269/34225/3^3 := by gcongr
  have c : 0 ≤ 33969/766640/n^2 := by positivity
  have d : 0 ≤ 24057/1095200/n^4 := by positivity
  norm_num at a b ⊢
  linarith

/-- Assembly of the two Gaussian bounds. -/
theorem uniform_assembly {n : ℕ} (hn : 3 ≤ n) {τ δ : ℝ}
    (up : (mom uniformLaw (n+1) - mom uniformLaw n)*(π/2) ≤ gaussM 0 (n/6)*incU n + τ)
    (alg : 6*(2 + 1/(2*(n:ℝ)) - 1/(16*(n:ℝ)^2) + 1/(64*(n:ℝ)^3))*incU n + δ ≤
      2 + 3/185/((4*(n:ℝ)+2)/6) - 135/4/185^2/((4*(n:ℝ)+2)/6)^2)
    (small : (4*n+2)*τ + 1/((4*n+3)*π^(4*n+3)) < (4*n+2)/6*gaussM 0 ((4*n+2)/6)*δ) :
    gain uniformLaw (n+1) (4*n+2) < 0 := by
  have low := uniform_mom_lower (M := 4*n+2) (by omega)
  have cM : ((4*n+2:ℕ):ℝ) = 4*n+2 := by push_cast; ring
  rw [cM, show 4*n+2+1 = 4*n+3 by ring] at low
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  set A : ℝ := (4*n+2)/6 with hA
  have A0 : 0 < A := by positivity
  set ρ : ℝ := 2 + 1/(2*(n:ℝ)) - 1/(16*(n:ℝ)^2) + 1/(64*(n:ℝ)^3) with hρ
  have ρ0 : 0 < ρ := by
    have : 1/(16*(n:ℝ)^2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have : 0 < 1/(2*(n:ℝ)) := by positivity
    have : 0 < 1/(64*(n:ℝ)^3) := by positivity
    linarith
  have ratio : gaussM 0 (n/6) ≤ ρ*gaussM 0 A := by
    rw [gaussM_zero, gaussM_zero, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [← sqrt_sq ρ0.le, ← sqrt_mul (sq_nonneg _)]
    apply sqrt_le_sqrt
    have q : 4 + 2/(n:ℝ) ≤ ρ^2 := by
      obtain ⟨z, hz⟩ : ∃ z, z = 1/(n:ℝ) := ⟨_, rfl⟩
      have z0 : 0 < z := by rw [hz]; positivity
      have z1 : z ≤ 1/3 := by rw [hz]; exact one_div_le_one_div_of_le (by norm_num) hn'
      have e1 : ρ = 2 + z/2 - z^2/16 + z^3/64 := by rw [hρ, hz]; field_simp
      have e2 : 4 + 2/(n:ℝ) = 4 + 2*z := by rw [hz]; ring
      rw [e1, e2]
      have : 0 ≤ z^4*(5/256 - z/512 + z^2/4096) :=
        mul_nonneg (by positivity) (by nlinarith [sq_nonneg z])
      nlinarith
    calc π/((n:ℝ)/6) = (4 + 2/(n:ℝ))*(π/A) := by rw [hA]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right q (by positivity)
  have gA := gaussM_pos A0
  have u0 := incU_pos hn'
  have M0 : (0:ℝ) < 4*n+2 := by positivity
  have s1 := mul_le_mul_of_nonneg_left up M0.le
  have s2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ratio u0) M0.le
  have s3 := mul_le_mul_of_nonneg_left alg (mul_pos A0 gA).le
  have e6 : (4*(n:ℝ)+2) = 6*A := by rw [hA]; ring
  have cc : (((4*n+2:ℕ):ℝ)+1) = 4*n+3 := by push_cast; ring
  have low' : A*gaussM 0 A*(2 + 3/185/A - 135/4/185^2/A^2) - 1/((4*n+3)*π^(4*n+3)) ≤
      mom uniformLaw (4*n+2)*(π/2) := by
    convert low using 4; ring
  have G : gain uniformLaw (n+1) (4*n+2)*(π/2) < 0 := by
    rw [gain, Nat.add_sub_cancel, cM]
    have e7 : (4*(n:ℝ)+2)*(ρ*gaussM 0 A*incU n) = A*gaussM 0 A*(6*ρ*incU n) := by
      rw [e6]; ring
    rw [e7] at s2
    linarith
  exact neg_of_mul_neg_left G (by positivity)

theorem uniform_four : gain uniformLaw 4 14 < 0 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have tail (x : ℝ) (hx : x > π) : sinc x^3*(1 - sinc x)/x^2 ≤
      (Ioi (2*π)).indicator (fun x => 1*(1/x^5)) x := by
    have x0 : 0 < x := pi_pos.trans hx
    have hd := sub_nonneg.mpr (sinc_le_one x)
    rcases le_or_gt x (2*π) with h|h
    · rw [indicator_of_notMem (show x ∉ Ioi (2*π) from not_lt.mpr h)]
      have : sinc x ≤ 0 := by
        rw [sinc_of_ne_zero x0.ne']
        refine div_nonpos_of_nonpos_of_nonneg ?_ x0.le
        rw [← sin_sub_two_pi]
        exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      have c : sinc x^3 ≤ 0 := by
        rw [show sinc x^3 = sinc x^2*sinc x by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) this
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg c hd) (sq_nonneg _)
    · rw [indicator_of_mem (show x ∈ Ioi (2*π) from h)]
      have e : 1*(1/x^5) = (1/x)^3/x^2 := by field_simp
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have b : sinc x ≤ 1/x := by
        rw [sinc_of_ne_zero x0.ne']; exact div_le_div_of_nonneg_right (sin_le_one x) x0.le
      rcases le_total 0 (sinc x) with q|q
      · calc _ ≤ sinc x^3*1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = sinc x^3 := mul_one _
          _ ≤ _ := pow_le_pow_left₀ q b 3
      · have c : sinc x^3 ≤ 0 := by
          rw [show sinc x^3 = sinc x^2*sinc x by ring]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) q
        exact (mul_nonpos_of_nonpos_of_nonneg c hd).trans (by positivity)
  have up := uniform_increment_upper (n := 3) le_rfl (p := 5) (by norm_num)
    (by linarith : π ≤ 2*π) tail
  have r : (1.16:ℝ) ≤ √(π/((4*((3:ℕ):ℝ)+2)/6)) := by
    apply le_sqrt_of_sq_le
    norm_num at p1 ⊢
    linarith
  refine uniform_assembly (n := 3) le_rfl (δ := 1/100) up ?_ ?_
  · norm_num [incU]
  · rw [gaussM_zero]
    have t1 : 1/((((5:ℕ):ℝ)-1)*(2*π)^(5-1)) ≤ 1/6000 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6.28) (by linarith : (6.28:ℝ) ≤ 2*π) (5-1)
      norm_num at this ⊢
      linarith
    have t2 : 1/((4*((3:ℕ):ℝ)+3)*π^(4*3+3)) ≤ 1/1000000 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) pi_gt_three.le (4*3+3)
      norm_num at this ⊢
      linarith
    norm_num at t1 t2 r ⊢
    linarith

theorem uniform_large {n : ℕ} (hn : 4 ≤ n) : gain uniformLaw (n+1) (4*n+2) < 0 := by
  have p1 := pi_gt_d4
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have tail (x : ℝ) (hx : x > π) : sinc x^n*(1 - sinc x)/x^2 ≤
      (Ioi π).indicator (fun x => 6087/5000*(1/x^(n+2))) x := by
    have x0 : 0 < x := pi_pos.trans hx
    rw [indicator_of_mem (show x ∈ Ioi π from hx)]
    have e : 6087/5000*(1/x^(n+2)) = (1/x)^n*(6087/5000)/x^2 := by
      rw [pow_add, one_div_pow]; field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have b : |sinc x| ≤ 1/x := by
      rw [sinc_of_ne_zero x0.ne', abs_div, abs_of_pos x0]
      exact div_le_div_of_nonneg_right (abs_sin_le_one x) x0.le
    have c : sinc x^n ≤ (1/x)^n :=
      ((le_abs_self _).trans_eq (abs_pow _ _)).trans (pow_le_pow_left₀ (abs_nonneg _) b n)
    exact mul_le_mul c (by linarith [sinc_floor x]) (sub_nonneg.mpr (sinc_le_one x))
      (by positivity)
  have up := uniform_increment_upper (by omega : 3 ≤ n) (by omega) le_rfl tail
  refine uniform_assembly (by omega : 3 ≤ n) (δ := 47/1000/n) up (incU_bound hn') ?_
  -- the crude tail decays geometrically
  have r : (1.534:ℝ) ≤ (4*n+2)/6*gaussM 0 ((4*n+2)/6) := by
    rw [gaussM_zero]
    have A3 : (3:ℝ) ≤ (4*n+2)/6 := by linarith
    generalize ((4*(n:ℝ)+2)/6) = A at *
    have A0 : 0 < A := by linarith
    have : A*(√(π/A)/2) = √(π*A)/2 := by
      have : √(π*A) = A*√(π/A) := by
        rw [show π*A = A^2*(π/A) by field_simp, sqrt_mul (sq_nonneg _), sqrt_sq A0.le]
      rw [this]; ring
    rw [this]
    have : (3.068:ℝ) ≤ √(π*A) := by
      apply le_sqrt_of_sq_le
      norm_num at p1 ⊢
      nlinarith
    linarith
  have geo : (n:ℝ)*305 ≤ 4*π^(n+1) := by
    clear up tail r
    induction n, hn using Nat.le_induction with
    | base =>
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) p1.le (4+1)
      norm_num at this ⊢
      linarith
    | succ m hm ih =>
      have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
      have := ih hm' (by linarith)
      rw [pow_succ]
      push_cast
      nlinarith [pi_gt_three]
  have P0 : 0 < π^(n+1) := by positivity
  have t1 : (4*(n:ℝ)+2)*(6087/5000*(1/((((n+2:ℕ):ℝ)-1)*π^(n+2-1)))) ≤ 6087/1250/π^(n+1) := by
    have e : (((n+2:ℕ):ℝ)-1) = n+1 := by push_cast; ring
    rw [e, show n+2-1 = n+1 by omega]
    have : (4*(n:ℝ)+2)*(6087/5000*(1/((n+1)*π^(n+1)))) =
        6087/5000*((4*n+2)/(n+1))/π^(n+1) := by field_simp
    rw [this]
    refine div_le_div_of_nonneg_right ?_ P0.le
    have : (4*(n:ℝ)+2)/(n+1) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have t2 : 1/((4*(n:ℝ)+3)*π^(4*n+3)) ≤ 1/1000/π^(n+1) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : π^(4*n+3) = π^(3*n+2)*π^(n+1) := by rw [← pow_add]; congr 1; ring
    rw [this, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ P0.le
    have q : (1000:ℝ) ≤ π^(3*n+2) := by
      calc (1000:ℝ) ≤ 3^7 := by norm_num
        _ ≤ π^7 := pow_le_pow_left₀ (by norm_num) pi_gt_three.le 7
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  have t3 : 6087/1250/π^(n+1) + 1/1000/π^(n+1) < 1.534*(47/1000/n) := by
    rw [← add_div, ← mul_div_assoc, div_lt_div_iff₀ P0 n0]
    norm_num
    nlinarith
  calc _ ≤ 6087/1250/π^(n+1) + 1/1000/π^(n+1) := add_le_add t1 t2
    _ < 1.534*(47/1000/n) := t3
    _ ≤ _ := mul_le_mul_of_nonneg_right r (by positivity)

/-- The uniform law fails at `M = 4K-2` for every `K ≥ 3`. -/
theorem uniform_fails {K : ℕ} (hk : 3 ≤ K) : gain uniformLaw K (4*K-2) < 0 := by
  rcases (show K = 3 ∨ K = 4 ∨ 5 ≤ K by omega) with rfl|rfl|h
  · exact uniform_three_ten
  · exact uniform_four
  · obtain ⟨n, rfl⟩ : ∃ n, K = n+1 := ⟨K-1, by omega⟩
    rw [show 4*(n+1)-2 = 4*n+2 by omega]
    exact uniform_large (by omega)

/-! ### The exact thresholds -/

theorem uniform_fails_below {K m M : ℕ} (h : gain uniformLaw K M < 0) (hm : m ≤ M) :
    gain uniformLaw K m ≤ 0 := by
  have S := uniform_isSymLaw
  by_contra! q
  rcases Nat.eq_zero_or_pos m with rfl|h1
  · simp [gain, mom_zero] at q
  · exact absurd (gain_pos_mono S.symm S.integrable h1 hm q) h.not_gt

/-- **Sharp threshold, three or more classes.** Clearing helps every nondegenerate symmetric
unimodal law with finite mean if and only if there are at least `4K-1` other dealers. -/
theorem unimodal_threshold {K : ℕ} (hk : 3 ≤ K) (M : ℕ) :
    (∀ μ, IsUnimodalLaw μ → 0 < gain μ K M) ↔ 4*K-1 ≤ M := by
  refine ⟨fun h => ?_, fun h μ hμ => unimodal_clearing hμ hk h⟩
  by_contra! q
  exact absurd (h _ uniform_isUnimodal)
    (uniform_fails_below (uniform_fails hk) (by omega : M ≤ 4*K-2)).not_gt

/-- **Sharp threshold, two classes.** The exact count is eight. -/
theorem unimodal_threshold_two (M : ℕ) :
    (∀ μ, IsUnimodalLaw μ → 0 < gain μ 2 M) ↔ 8 ≤ M := by
  refine ⟨fun h => ?_, fun h μ hμ => unimodal_clearing_two hμ h⟩
  by_contra! q
  exact absurd (h _ uniform_isUnimodal)
    (uniform_fails_below uniform_two_seven (by omega : M ≤ 7)).not_gt

end DuffieZhu
