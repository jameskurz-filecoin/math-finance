module
public import DuffieZhu.Unimodal

@[expose] public noncomputable section

/-! ## A rational dilation curve for sinc

The function `x² (1/(1 - sinc x) - 3/10)` is nondecreasing on `(0,∞)`. This gives a bound
for `1 - sinc (l x)` by a concave rational function of `1 - sinc x`, for every real `l ≥ 1`,
and concavity passes it to all mixtures. The only analytic input is the elementary inequality
`9 sinc x + 3 sinc² x ≤ 5 cos x + 7`. -/

namespace DuffieZhu
open Real MeasureTheory Set Finset

/-! ### Alternating Taylor bounds -/

def sinT (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range n, (-1)^k * x^(2*k+1) / (2*k+1).factorial
def cosT (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range n, (-1)^k * x^(2*k) / (2*k).factorial

theorem sinT_deriv (n : ℕ) (x : ℝ) : HasDerivAt (sinT n) (cosT n x) x := by
  unfold sinT cosT
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := ((hasDerivAt_pow (2*k+1) x).const_mul ((-1:ℝ)^k)).div_const ((2*k+1).factorial : ℝ)
  convert h using 1
  rw [Nat.factorial_succ]
  push_cast
  have : ((2*k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem cosT_deriv (n : ℕ) (x : ℝ) : HasDerivAt (cosT (n+1)) (-sinT n x) x := by
  have e : cosT (n+1) = fun x => (∑ k ∈ range n,
      (-1:ℝ)^(k+1) * x^(2*(k+1)) / (2*(k+1)).factorial) + 1 := by
    funext x; simp [cosT, sum_range_succ']
  rw [e, sinT, ← sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun k _ => ?_).add_const _
  have h := ((hasDerivAt_pow (2*(k+1)) x).const_mul ((-1:ℝ)^(k+1))).div_const
    ((2*(k+1)).factorial : ℝ)
  convert h using 1
  rw [show 2*(k+1) = (2*k+1)+1 by ring, Nat.factorial_succ (2*k+1), pow_succ (-1:ℝ) k]
  push_cast
  have : ((2*k+1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem nonneg_of_hasDeriv {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hn : ∀ x ≥ 0, 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact hn x (le_of_lt hx)
  simpa [h0] using hm self_mem_Ici hx hx

/-- The partial Taylor sums of cosine and sine alternate around the function on `[0,∞)`. -/
theorem taylor_alternate (n : ℕ) : ∀ x ≥ (0:ℝ),
    0 ≤ (-1)^(n+1) * (cos x - cosT (n+1) x) ∧ 0 ≤ (-1)^(n+1) * (sin x - sinT (n+1) x) := by
  have toSin (n : ℕ) (hc : ∀ x ≥ (0:ℝ), 0 ≤ (-1)^(n+1) * (cos x - cosT (n+1) x)) :
      ∀ x ≥ (0:ℝ), 0 ≤ (-1)^(n+1) * (sin x - sinT (n+1) x) := fun x hx =>
    nonneg_of_hasDeriv (f := fun x => (-1)^(n+1) * (sin x - sinT (n+1) x))
      (by simp [sinT]) (fun x => ((hasDerivAt_sin x).sub (sinT_deriv (n+1) x)).const_mul _) hc hx
  induction n with
  | zero =>
    have hc : ∀ x ≥ (0:ℝ), 0 ≤ (-1)^(0+1) * (cos x - cosT (0+1) x) := fun x _ => by
      simp [cosT, cos_le_one]
    exact fun x hx => ⟨hc x hx, toSin 0 hc x hx⟩
  | succ n ih =>
    have hc : ∀ x ≥ (0:ℝ), 0 ≤ (-1)^(n+1+1) * (cos x - cosT (n+1+1) x) := fun x hx =>
      nonneg_of_hasDeriv (f := fun x => (-1)^(n+1+1) * (cos x - cosT (n+1+1) x))
        (by simp [cosT, sum_range_succ'])
        (fun x => ((hasDerivAt_cos x).sub (cosT_deriv (n+1) x)).const_mul _)
        (fun x hx => by rw [pow_succ]; linarith [(ih x hx).2]) hx
    exact fun x hx => ⟨hc x hx, toSin (n+1) hc x hx⟩

/-! ### The curve inequality -/

theorem sinc_quintic {x : ℝ} (hx : 0 < x) : sinc x ≤ 1 - x^2/6 + x^4/120 := by
  have h := (taylor_alternate 2 x hx.le).2
  norm_num [sinT, sum_range_succ, Nat.factorial] at h
  rw [sinc_of_ne_zero hx.ne', div_le_iff₀ hx]
  linarith

theorem cos_lower {x : ℝ} (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 ≤ cos x := by
  have h := (taylor_alternate 5 x hx).1
  norm_num [cosT, sum_range_succ, Nat.factorial] at h
  linarith

theorem sinc_curve (x : ℝ) : 9*sinc x + 3*sinc x^2 ≤ 5*cos x + 7 := by
  wlog hx : 0 < x generalizing x
  · rcases eq_or_lt_of_le (not_lt.mp hx) with rfl|h
    · norm_num
    · simpa using this (-x) (by linarith)
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  rcases le_or_gt x π with h|h
  · have hs : 0 ≤ sinc x := by
      rw [sinc_of_ne_zero hx.ne']
      exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.le h) hx.le
    have hu : x^2 ≤ 10 := by nlinarith
    have hq := sinc_quintic hx
    have hc := cos_lower hx.le
    have hsq : sinc x^2 ≤ (1 - x^2/6 + x^4/120)^2 := pow_le_pow_left₀ hs hq 2
    have key : 0 ≤ (x^2)^3 * ((10-x^2)^2/72000 + 13/672000*(x^2*(10-x^2))
        + 37/9072000*(x^2)^2) := by
      have := sub_nonneg.mpr hu
      positivity
    have e : 5*(1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800) + 7
        - 9*(1 - x^2/6 + x^4/120) - 3*(1 - x^2/6 + x^4/120)^2 =
        (x^2)^3 * ((10-x^2)^2/72000 + 13/672000*(x^2*(10-x^2)) + 37/9072000*(x^2)^2) := by ring
    linarith
  · have hc := neg_one_le_cos x
    rcases le_or_gt x (2*π) with h2|h2
    · have : sinc x ≤ 0 := by
        rw [sinc_of_ne_zero hx.ne']
        refine div_nonpos_of_nonpos_of_nonneg ?_ hx.le
        rw [← sin_sub_two_pi]
        exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      nlinarith [neg_one_le_sinc x]
    · have h1 : sinc x ≤ 1/6 := by
        refine (sinc_le_inv_abs hx.ne').trans ?_
        rw [abs_of_pos hx, one_div]
        exact inv_anti₀ (by norm_num) (by linarith)
      nlinarith [neg_one_le_sinc x]

/-! ### Dilations -/

theorem sinc_lt_one {x : ℝ} (hx : 0 < x) : sinc x < 1 := by
  rw [sinc_of_ne_zero hx.ne', div_lt_one hx]
  exact sin_lt hx

theorem sinc_hasDeriv {x : ℝ} (hx : 0 < x) : HasDerivAt sinc ((cos x - sinc x)/x) x := by
  have h := (hasDerivAt_sin x).div (hasDerivAt_id' x) hx.ne'
  have e : (fun y => sin y / y) =ᶠ[nhds x] sinc := by
    filter_upwards [eventually_ne_nhds hx.ne'] with y hy
    rw [sinc_of_ne_zero hy]
  refine (h.congr_of_eventuallyEq e.symm).congr_deriv ?_
  rw [sinc_of_ne_zero hx.ne']
  field_simp

/-- The curve invariant is nondecreasing. -/
theorem curve_monotone :
    MonotoneOn (fun x => x^2/(1 - sinc x) - 3/10*x^2) (Ioi (0:ℝ)) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => x^2/(1 - sinc x) - 3/10*x^2)
      (x/5 * (5*cos x + 7 - 9*sinc x - 3*sinc x^2) / (1 - sinc x)^2) x := by
    have hp : 1 - sinc x ≠ 0 := (sub_pos.mpr (sinc_lt_one hx)).ne'
    have h := ((hasDerivAt_pow 2 x).div ((sinc_hasDeriv hx).const_sub 1) hp).sub
      ((hasDerivAt_pow 2 x).const_mul (3/10))
    refine h.congr_deriv ?_
    push_cast
    field_simp
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(hd x hx').deriv]
  have := sinc_curve x
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)

/-- Dilation bound for one uniform component, for every real `l ≥ 1`. -/
theorem sinc_dilation {l : ℝ} (hl : 1 ≤ l) (x : ℝ) :
    (1 - sinc (l*x)) * (1 + 3/10*(l^2-1)*(1 - sinc x)) ≤ l^2*(1 - sinc x) := by
  wlog hx : 0 < x generalizing x
  · rcases eq_or_lt_of_le (not_lt.mp hx) with rfl|h
    · simp
    · simpa using this (-x) (by linarith)
  have hl0 : 0 < l := by linarith
  have hlx : 0 < l*x := by positivity
  have H := curve_monotone (show x ∈ Set.Ioi 0 from hx) (show l*x ∈ Set.Ioi 0 from hlx)
    (le_mul_of_one_le_left hx.le hl)
  have a := sub_pos.mpr (sinc_lt_one hx)
  have b := sub_pos.mpr (sinc_lt_one hlx)
  simp only at H
  generalize 1 - sinc x = d at *
  generalize 1 - sinc (l*x) = e at *
  have H' : 1/d - 3/10 ≤ l^2*(1/e - 3/10) := by
    have : x^2*(1/d - 3/10) ≤ x^2*(l^2*(1/e - 3/10)) := by
      calc _ = x^2/d - 3/10*x^2 := by ring
        _ ≤ (l*x)^2/e - 3/10*(l*x)^2 := H
        _ = _ := by ring
    exact le_of_mul_le_mul_left this (by positivity)
  have := mul_le_mul_of_nonneg_left H' (mul_pos a b).le
  have e1 : d*e*(1/d - 3/10) = e - 3/10*(d*e) := by field_simp
  have e2 : d*e*(l^2*(1/e - 3/10)) = l^2*d - 3/10*l^2*(d*e) := by field_simp
  rw [e1, e2] at this
  linarith

/-- Dilation bound for every symmetric unimodal law. Concavity of the rational curve passes
the pointwise bound through the mixture. -/
theorem unimodal_dilation {ν : Measure ℝ} (hν : IsMixing ν) {l : ℝ} (hl : 1 ≤ l) (t : ℝ) :
    (1 - cf (unimodalLaw ν) (l*t)) * (1 + 3/10*(l^2-1)*(1 - cf (unimodalLaw ν) t)) ≤
      l^2*(1 - cf (unimodalLaw ν) t) := by
  have := hν.prob
  have hp := unimodal_prob hν
  have hD : 0 ≤ 1 - cf (unimodalLaw ν) t := sub_nonneg.mpr (cf_range t).2
  set c : ℝ := 3/10*(l^2-1) with hc
  have hc0 : 0 ≤ c := by rw [hc]; nlinarith
  set D := 1 - cf (unimodalLaw ν) t with hDdef
  have hP : 0 < 1 + c*D := by positivity
  -- tangent line to `d ↦ l² d / (1 + c d)` at `D`
  have pt (y : ℝ) : (1 - sinc (l*t*y)) * (1 + c*D)^2 ≤
      l^2*(1 - sinc (t*y)) + l^2*c*D^2 := by
    have h := sinc_dilation hl (t*y)
    rw [← mul_assoc, ← hc] at h
    have d0 : 0 ≤ 1 - sinc (t*y) := sub_nonneg.mpr (sinc_le_one _)
    generalize 1 - sinc (t*y) = d at *
    generalize 1 - sinc (l*t*y) = e at *
    have hq : 0 < 1 + c*d := by positivity
    have h1 : e * (1 + c*D)^2 * (1 + c*d) ≤ (l^2*d + l^2*c*D^2) * (1 + c*d) := by
      have a1 := mul_le_mul_of_nonneg_right h (sq_nonneg (1 + c*D))
      have a2 : 0 ≤ l^2*c*(d - D)^2 := by positivity
      nlinarith
    exact le_of_mul_le_mul_right h1 hq
  have i1 := sinc_mix_integrable (ν := ν) (l*t)
  have i2 := sinc_mix_integrable (ν := ν) t
  have j1 : Integrable (fun y => 1 - sinc (l*t*y)) ν := (integrable_const _).sub i1
  have j2 : Integrable (fun y => 1 - sinc (t*y)) ν := (integrable_const _).sub i2
  have H := integral_mono (j1.mul_const ((1+c*D)^2))
    ((j2.const_mul (l^2)).add (integrable_const (l^2*c*D^2))) pt
  simp only [Pi.add_apply] at H
  rw [integral_mul_const, integral_add (j2.const_mul (l^2)) (integrable_const _),
    integral_const_mul, integral_sub (integrable_const _) i1, integral_sub (integrable_const _) i2,
    ← unimodal_cf hν, ← unimodal_cf hν] at H
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at H
  rw [← hDdef] at H
  have e : l^2*D + l^2*c*D^2 = l^2*D*(1 + c*D) := by ring
  rw [e, sq, ← mul_assoc] at H
  exact le_of_mul_le_mul_right H hP

end DuffieZhu
