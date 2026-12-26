module
public import DuffieZhu.TwoClasses
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public noncomputable section

/-! ## Gaussian majorants and lower bounds for uniform sums

On `(0,π]` sinc is below `exp(-x²/6) (1 - x⁴/185)`. All resulting integrals are Gaussian
moments with rational ratios. -/

namespace DuffieZhu
open Real MeasureTheory Set

/-! ### Alternating bounds for the exponential -/

def expT (n : ℕ) (v : ℝ) : ℝ := ∑ k ∈ Finset.range n, (-1)^k * v^k / k.factorial

theorem expT_deriv (n : ℕ) (v : ℝ) : HasDerivAt (expT (n+1)) (-expT n v) v := by
  have e : expT (n+1) = fun v => (∑ k ∈ Finset.range n,
      (-1:ℝ)^(k+1) * v^(k+1) / (k+1).factorial) + 1 := by
    funext v; simp [expT, Finset.sum_range_succ']
  rw [e, expT, ← Finset.sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun k _ => ?_).add_const _
  have h := ((hasDerivAt_pow (k+1) v).const_mul ((-1:ℝ)^(k+1))).div_const ((k+1).factorial : ℝ)
  convert h using 1
  rw [Nat.factorial_succ, pow_succ (-1:ℝ) k]
  push_cast
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem exp_alternate (n : ℕ) : ∀ v ≥ (0:ℝ), 0 ≤ (-1)^n * (exp (-v) - expT n v) := by
  induction n with
  | zero => intro v _; simpa [expT] using (exp_pos (-v)).le
  | succ n ih =>
    intro v hv
    refine nonneg_of_hasDeriv (f := fun v => (-1)^(n+1) * (exp (-v) - expT (n+1) v))
      (by simp [expT, Finset.sum_range_succ'])
      (f' := fun v => (-1)^n * (exp (-v) - expT n v))
      (fun v => ((((hasDerivAt_neg v).exp).sub (expT_deriv n v)).const_mul _).congr_deriv ?_)
      ih hv
    rw [pow_succ]
    ring

theorem exp_quintic {v : ℝ} (hv : 0 ≤ v) :
    1 - v + v^2/2 - v^3/6 + v^4/24 - v^5/120 ≤ exp (-v) := by
  have h := exp_alternate 6 v hv
  norm_num [expT, Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_quadratic {v : ℝ} (hv : 0 ≤ v) : exp (-v) ≤ 1 - v + v^2/2 := by
  have h := exp_alternate 3 v hv
  norm_num [expT, Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-! ### Pointwise majorants -/

theorem sinc_gauss {x : ℝ} (hx : 0 < x) (hp : x ≤ π) :
    sinc x ≤ exp (-(x^2/6)) * (1 - x^4/185) := by
  have hu : x^2 ≤ 10 := by nlinarith [pi_lt_d4]
  have hq := sinc_nine hx
  have he := exp_quintic (v := x^2/6) (by positivity)
  have hx2 : 0 ≤ x^2 := sq_nonneg x
  rw [show x^4 = (x^2)^2 by ring, show x^6 = (x^2)^3 by ring, show x^8 = (x^2)^4 by ring] at hq
  rw [show x^4 = (x^2)^2 by ring]
  generalize x^2 = u at *
  have h1 : 0 ≤ 1 - u^2/185 := by nlinarith
  refine hq.trans (le_trans ?_ (mul_le_mul_of_nonneg_right he h1))
  obtain ⟨v, hv⟩ : ∃ v, v = 10 - u := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by linarith
  have key : 0 ≤ u^2*(1/666000000*v^5 + 169/4195800000*(u*v^4) + 79/786712500*(u^2*v^3)
      + 63797/604195200000*(u^3*v^2) + 13943/302097600000*(u^4*v)
      + 653/81648000000*u^5) := by positivity
  rw [← sub_nonneg]
  refine key.trans_eq ?_
  rw [hv]
  ring

/-- The polynomial factor of the Gaussian majorant. -/
def gaussP (m : ℕ) (u : ℝ) : ℝ := 1 - m*u^2/185 + (m*u^2/185)^2/2

theorem gaussP_pos (m : ℕ) (u : ℝ) : 0 ≤ gaussP m u := by
  unfold gaussP
  nlinarith [sq_nonneg (m*u^2/185 - 1)]

theorem sinc_pow_gauss (m : ℕ) {x : ℝ} (hx : 0 < x) (hp : x ≤ π) :
    sinc x^m ≤ exp (-(m/6)*x^2) * gaussP m (x^2) := by
  have h0 : 0 ≤ sinc x := by
    rw [sinc_of_ne_zero hx.ne']
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.le hp) hx.le
  have h1 : 0 ≤ 1 - x^4/185 := by
    have : x^2 ≤ 10 := by nlinarith [pi_lt_d4]
    nlinarith [sq_nonneg (x^2)]
  refine (pow_le_pow_left₀ h0 (sinc_gauss hx hp) m).trans ?_
  rw [mul_pow, ← exp_natCast_mul]
  have e : (m:ℝ) * -(x^2/6) = -(m/6)*x^2 := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have a : (1 - x^4/185)^m ≤ exp (-(m*(x^2)^2/185)) := by
    have := one_sub_le_exp_neg (x^4/185)
    refine (pow_le_pow_left₀ h1 this m).trans_eq ?_
    rw [← exp_natCast_mul]
    congr 1; ring
  exact a.trans (exp_quadratic (by positivity))

theorem gap_upper {x : ℝ} (hx : 0 < x) :
    1 - sinc x ≤ x^2*(1/6 - x^2/120 + (x^2)^2/5040) := by
  have h := (taylor_alternate 3 x hx.le).2
  norm_num [sinT, Finset.sum_range_succ, Nat.factorial] at h
  have : x*(1 - x^2*(1/6 - x^2/120 + (x^2)^2/5040)) ≤ sin x := by linarith
  rw [sinc_of_ne_zero hx.ne']
  have := (le_div_iff₀' hx).mpr this
  linarith

/-! ### Gaussian moments -/

def gaussM (k : ℕ) (a : ℝ) : ℝ := ∫ t in ray, (t^2)^k * exp (-a*t^2)

theorem gaussM_integrable (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (t^2)^k * exp (-a*t^2)) ray := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq ha
    (show (-1:ℝ) < ((2*k:ℕ):ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (2*k)])
  simpa only [Real.rpow_natCast, pow_mul] using h

theorem gaussM_zero (a : ℝ) : gaussM 0 a = √(π/a)/2 := by
  simpa [gaussM] using integral_gaussian_Ioi a

theorem gaussM_succ (k : ℕ) {a : ℝ} (ha : 0 < a) :
    gaussM (k+1) a = (2*k+1)/(2*a)*gaussM k a := by
  have f (j : ℕ) : gaussM j a = a^(-((j:ℝ)+1/2))*(1/2)*Gamma ((j:ℝ)+1/2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2*j:ℕ):ℝ)) (b := a)
      two_pos (by linarith [Nat.cast_nonneg (α := ℝ) (2*j)]) ha
    have e1 : (((2*j:ℕ):ℝ)+1)/2 = (j:ℝ)+1/2 := by push_cast; ring
    have e2 : -(((2*j:ℕ):ℝ)+1)/2 = -((j:ℝ)+1/2) := by push_cast; ring
    rw [e1, e2] at h
    rw [← h, gaussM]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [Real.rpow_natCast, Real.rpow_two, pow_mul]
  rw [f, f]
  have hk : (k:ℝ)+1/2 ≠ 0 := by positivity
  have e3 : ((k+1:ℕ):ℝ)+1/2 = ((k:ℝ)+1/2)+1 := by push_cast; ring
  rw [e3, Real.Gamma_add_one hk, neg_add, Real.rpow_add ha, Real.rpow_neg_one]
  field_simp

theorem gaussM_vals {a : ℝ} (ha : 0 < a) :
    gaussM 1 a = gaussM 0 a/(2*a) ∧ gaussM 2 a = 3*gaussM 0 a/(4*a^2) ∧
    gaussM 3 a = 15*gaussM 0 a/(8*a^3) ∧ gaussM 4 a = 105*gaussM 0 a/(16*a^4) ∧
    gaussM 5 a = 945*gaussM 0 a/(32*a^5) ∧ gaussM 6 a = 10395*gaussM 0 a/(64*a^6) := by
  have h1 := gaussM_succ 0 ha
  have h2 := gaussM_succ 1 ha
  have h3 := gaussM_succ 2 ha
  have h4 := gaussM_succ 3 ha
  have h5 := gaussM_succ 4 ha
  have h6 := gaussM_succ 5 ha
  norm_num at h1 h2 h3 h4 h5 h6
  rw [h6, h5, h4, h3, h2, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem gaussM_pos {a : ℝ} (ha : 0 < a) : 0 < gaussM 0 a := by
  rw [gaussM_zero]; positivity

/-- `∫₀^∞ (1 - e^{-at²})/t² dt = 2a ∫₀^∞ e^{-at²} dt`. -/
theorem heat_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (1 - exp (-a*t^2))/t^2) ray ∧
      ∫ t in ray, (1 - exp (-a*t^2))/t^2 = 2*a*gaussM 0 a := by
  have b0 (t : ℝ) : 0 ≤ 1 - exp (-a*t^2) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
  have b1 (t : ℝ) : 1 - exp (-a*t^2) ≤ a*t^2 := by
    have h := one_sub_le_exp_neg (a*t^2)
    rw [← neg_mul] at h
    linarith
  have b2 (t : ℝ) : 1 - exp (-a*t^2) ≤ 1 := by linarith [exp_pos (-a*t^2)]
  have m : Measurable fun t : ℝ => (1 - exp (-a*t^2))/t^2 := by fun_prop
  have i : IntegrableOn (fun t : ℝ => (1 - exp (-a*t^2))/t^2) ray := by
    rw [ray, ← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
    apply IntegrableOn.union
    · apply Integrable.mono' (integrableOn_const (C := a)) m.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h := ht.1
      rw [norm_eq_abs, abs_of_nonneg (div_nonneg (b0 t) (sq_nonneg _)),
        div_le_iff₀ (by positivity)]
      exact b1 t
    · apply Integrable.mono' (pow_tail (n := 2) le_rfl one_pos).1 m.aestronglyMeasurable
      filter_upwards with t
      rw [norm_eq_abs, abs_of_nonneg (div_nonneg (b0 t) (sq_nonneg _))]
      exact div_le_div_of_nonneg_right (b2 t) (sq_nonneg _)
  refine ⟨i, ?_⟩
  have g : IntegrableOn (fun t : ℝ => 2*a*exp (-a*t^2)) ray := by
    have := (gaussM_integrable 0 ha).const_mul (2*a)
    simp only [pow_zero, one_mul] at this
    exact this
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : HasDerivAt (fun t => -((1 - exp (-a*t^2))/t))
      ((1 - exp (-a*t^2))/t^2 - 2*a*exp (-a*t^2)) t := by
    have t0 : t ≠ 0 := (show 0 < t from ht).ne'
    have h1 := ((((hasDerivAt_pow 2 t).const_mul (-a)).exp).const_sub 1)
    refine ((h1.div (hasDerivAt_id' t) t0).neg).congr_deriv ?_
    push_cast
    field_simp
    ring
  have c0 : ContinuousWithinAt (fun t : ℝ => -((1 - exp (-a*t^2))/t)) (Ici 0) 0 := by
    have : Filter.Tendsto (fun t : ℝ => -((1 - exp (-a*t^2))/t)) (nhdsWithin 0 (Ici 0))
        (nhds 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ => a*t) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rcases (show 0 ≤ t from ht).eq_or_lt with rfl|h
        · simp
        rw [norm_neg, norm_eq_abs, abs_of_nonneg (div_nonneg (b0 t) h.le), div_le_iff₀ h]
        linarith [b1 t, show a*t*t = a*t^2 by ring]
      · have : Continuous fun t : ℝ => a*t := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [ContinuousWithinAt] using this
  have lim : Filter.Tendsto (fun t : ℝ => -((1 - exp (-a*t^2))/t)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ => t⁻¹) ?_ tendsto_inv_atTop_zero
    filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    rw [norm_neg, norm_eq_abs, abs_of_nonneg (div_nonneg (b0 t) ht.le), ← one_div]
    exact div_le_div_of_nonneg_right (b2 t) ht.le
  have ftc := integral_Ioi_of_hasDerivAt_of_tendsto c0 hd (i.sub g) lim
  rw [integral_sub i g, integral_const_mul] at ftc
  simp only [gaussM, pow_zero, one_mul]
  simp only [div_zero, neg_zero, sub_zero] at ftc
  change _ = 2*a*∫ t in Ioi 0, exp (-a*t^2)
  linarith

/-! ### A lower bound for uniform moments -/

/-- `(π/2) a_M` is at least its Gaussian value with a fourth-order correction. -/
theorem uniform_mom_lower {M : ℕ} (hM : 1 ≤ M) :
    M/6*gaussM 0 (M/6)*(2 + 3/185/(M/6) - 135/4/185^2/(M/6)^2) - 1/((M+1)*π^(M+1)) ≤
      mom uniformLaw M * (π/2) := by
  have S := uniform_isSymLaw
  have C := mom_cost S.symm S.integrable M
  rw [← scale_eq, ← C.eq]
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  set A : ℝ := M/6 with hA
  have A0 : 0 < A := by positivity
  have H := heat_integral A0
  have g1 := gaussM_integrable 1 A0
  have g3 := gaussM_integrable 3 A0
  have t := pow_tail (n := M+2) (by omega) pi_pos
  have ti : IntegrableOn ((Ioi π).indicator fun x : ℝ => 1/x^(M+2)) ray :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr t.1).integrableOn
  have tv : ∫ x in ray, (Ioi π).indicator (fun x : ℝ => 1/x^(M+2)) x = 1/((M+1)*π^(M+1)) := by
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi pi_pos.le), t.2]
    push_cast
    congr 2
    ring
  have j1 := g1.const_mul (M/185)
  have j3 := g3.const_mul (M^2/185^2/2)
  have j13 : IntegrableOn (fun x : ℝ => M/185*((x^2)^1*exp (-A*x^2))
      - M^2/185^2/2*((x^2)^3*exp (-A*x^2))) ray := j1.sub j3
  have jj : IntegrableOn (fun x : ℝ => (1 - exp (-A*x^2))/x^2 + (M/185*((x^2)^1*exp (-A*x^2))
      - M^2/185^2/2*((x^2)^3*exp (-A*x^2)))) ray := H.1.add j13
  have key : (∫ x in ray, ((1 - exp (-A*x^2))/x^2 + (M/185*((x^2)^1*exp (-A*x^2))
      - M^2/185^2/2*((x^2)^3*exp (-A*x^2))) - (Ioi π).indicator (fun x : ℝ => 1/x^(M+2)) x)) ≤
      ∫ x in ray, (1 - cf uniformLaw x^M)/x^2 := by
    refine setIntegral_mono_on (jj.sub ti) C.integrable measurableSet_Ioi
      fun x hx => ?_
    have x0 : 0 < x := hx
    have e : (1 - exp (-A*x^2))/x^2 + (M/185*((x^2)^1*exp (-A*x^2))
        - M^2/185^2/2*((x^2)^3*exp (-A*x^2))) = (1 - exp (-A*x^2)*gaussP M (x^2))/x^2 := by
      unfold gaussP; field_simp; ring
    rw [e, uniform_cf]
    rcases le_or_gt x π with h|h
    · rw [indicator_of_notMem (show x ∉ Ioi π from not_lt.mpr h), sub_zero]
      have := sinc_pow_gauss M x0 h
      rw [← hA] at this
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    · rw [indicator_of_mem (show x ∈ Ioi π from h)]
      have e2 : 1/x^(M+2) = (1/x^M)/x^2 := by rw [pow_add]; field_simp
      rw [e2, ← sub_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have a := mul_nonneg (exp_pos (-A*x^2)).le (gaussP_pos M (x^2))
      have b : sinc x^M ≤ 1/x^M := by
        have : |sinc x| ≤ 1/x := by
          rw [sinc_of_ne_zero x0.ne', abs_div, abs_of_pos x0]
          exact div_le_div_of_nonneg_right (abs_sin_le_one x) x0.le
        calc sinc x^M ≤ |sinc x|^M := (le_abs_self _).trans_eq (abs_pow _ _)
          _ ≤ (1/x)^M := pow_le_pow_left₀ (abs_nonneg _) this M
          _ = 1/x^M := by rw [div_pow, one_pow]
      linarith
  refine le_trans (le_of_eq ?_) key
  rw [integral_sub jj ti, integral_add H.1 j13, integral_sub j1 j3,
    integral_const_mul, integral_const_mul, H.2, tv]
  change _ = 2*A*gaussM 0 A + (M/185*gaussM 1 A - M^2/185^2/2*gaussM 3 A) - _
  rw [(gaussM_vals A0).1, (gaussM_vals A0).2.2.1]
  have hMA : (M:ℝ) = 6*A := by rw [hA]; ring
  rw [hMA]
  field_simp
  ring

/-- The bilateral increment in Fourier form. -/
theorem uniform_increment {K : ℕ} (hk : 1 ≤ K) :
    Represents (fun t => sinc t^(K-1)*(1 - sinc t)/t^2)
      (mom uniformLaw K - mom uniformLaw (K-1)) := by
  have S := uniform_isSymLaw
  have H := mom_cost S.symm S.integrable K
  have J := mom_cost S.symm S.integrable (K-1)
  have e : (fun t => sinc t^(K-1)*(1 - sinc t)/t^2) = fun t =>
      (1 - cf uniformLaw t^K)/t^2 - (1 - cf uniformLaw t^(K-1))/t^2 := by
    funext t
    rw [uniform_cf, show sinc t^K = sinc t^(K-1)*sinc t by
      rw [← pow_succ, Nat.sub_add_cancel hk]]
    ring
  rw [e]
  refine ⟨H.integrable.sub J.integrable, ?_⟩
  rw [integral_sub H.integrable J.integrable, H.eq, J.eq]
  ring

end DuffieZhu
