module
public import DuffieZhu.TailLoss
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public noncomputable section

/-! ## The sharper dilation curve for two classes

For `K = 2` the rational curve is not sharp enough. The characteristic function of a mixture
is differentiable and satisfies `t d'(t) ≤ 2d - 3/5 d² - 9/50 d³` for `d = 1 - φ`. Together
with the monotonicity of `t (1 + φ(t))` this gives a spliced polynomial weight. -/

namespace DuffieZhu
open Real MeasureTheory Set

/-! ### The cubic inequality -/

theorem sinc_nine {x : ℝ} (hx : 0 < x) :
    sinc x ≤ 1 - x^2/6 + x^4/120 - x^6/5040 + x^8/362880 := by
  have h := (taylor_alternate 4 x hx.le).2
  norm_num [sinT, Finset.sum_range_succ, Nat.factorial] at h
  rw [sinc_of_ne_zero hx.ne', div_le_iff₀ hx]
  linarith

/-- The cubic curve inequality on `[0,√10]`, by an exact Bernstein expansion. -/
theorem cubic_poly {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 10) :
    0 ≤ (1 - u/2 + u^2/24 - u^3/720 + u^4/40320 - u^5/3628800) + 7/5
      - 9/5*(1 - u/6 + u^2/120 - u^3/5040 + u^4/362880)
      - 3/5*(1 - u/6 + u^2/120 - u^3/5040 + u^4/362880)^2
      - 9/50*(1 - (1 - u/6 + u^2/120 - u^3/5040 + u^4/362880))^3 := by
  obtain ⟨v, hv⟩ : ∃ v, v = 10 - u := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by linarith
  have key : 0 ≤ u^3*(1/25200000000000*(u^0*v^9) +
        29/30240000000000*(u^1*v^8) +
        629/113400000000000*(u^2*v^7) +
        6647/423360000000000*(u^3*v^6) +
        500687/19051200000000000*(u^4*v^5) +
        19162771/685843200000000000*(u^5*v^4) +
        73702787/3840721920000000000*(u^6*v^3) +
        106110929/12802406400000000000*(u^7*v^2) +
        5260537/2560481280000000000*(u^8*v^1) +
        927048961/4147979673600000000000*(u^9*v^0)) := by
    positivity
  refine key.trans_eq ?_
  rw [hv]
  ring

theorem cubic_curve (x : ℝ) :
    sinc x - cos x ≤ 2*(1 - sinc x) - 3/5*(1 - sinc x)^2 - 9/50*(1 - sinc x)^3 := by
  wlog hx : 0 < x generalizing x
  · rcases eq_or_lt_of_le (not_lt.mp hx) with rfl|h
    · norm_num
    · simpa using this (-x) (by linarith)
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  suffices H : 0 ≤ cos x + 7/5 - 9/5*sinc x - 3/5*sinc x^2 - 9/50*(1 - sinc x)^3 by linarith
  rcases le_or_gt x π with h|h
  · have hs : 0 ≤ sinc x := by
      rw [sinc_of_ne_zero hx.ne']
      exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.le h) hx.le
    have hu : x^2 ≤ 10 := by nlinarith
    have hq := sinc_nine hx
    have hc := cos_lower hx.le
    have hx2 : 0 ≤ x^2 := sq_nonneg x
    rw [show x^4 = (x^2)^2 by ring, show x^6 = (x^2)^3 by ring, show x^8 = (x^2)^4 by ring] at hq
    rw [show x^4 = (x^2)^2 by ring, show x^6 = (x^2)^3 by ring, show x^8 = (x^2)^4 by ring,
      show x^10 = (x^2)^5 by ring] at hc
    have P := cubic_poly hx2 hu
    generalize x^2 = u at *
    generalize sinc x = f at *
    have hs1 : 1 - u/6 + u^2/120 - u^3/5040 + u^4/362880 ≤ 1 := by
      have : 0 ≤ u*(1/6 - u/120) + u^3*(1/5040 - u/362880) :=
        add_nonneg (mul_nonneg hx2 (by linarith)) (mul_nonneg (by positivity) (by linarith))
      linarith
    generalize 1 - u/6 + u^2/120 - u^3/5040 + u^4/362880 = s at *
    have hb : 0 ≤ 9/5 + 3/5*(f+s) - 9/50*((1-f)^2 + (1-f)*(1-s) + (1-s)^2) := by nlinarith
    linarith [mul_nonneg (sub_nonneg.mpr hq) hb]
  have lb := sinc_floor x
  have hc := neg_one_le_cos x
  rcases le_or_gt x (2*π) with h2|h2
  · have : sinc x ≤ 0 := by
      rw [sinc_of_ne_zero hx.ne']
      refine div_nonpos_of_nonpos_of_nonneg ?_ hx.le
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    generalize sinc x = f at *
    have a : 0 ≤ (-f)*(1087/5000 + f) := mul_nonneg (by linarith) (by linarith)
    have b : 0 ≤ (-f)*((-f)*(1087/5000 + f)) := mul_nonneg (by linarith) a
    nlinarith
  -- beyond `2π` the size of sinc is at most `1/x`
  have poly {f r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 4/25) (h1 : -r ≤ f) (h2 : f ≤ r) :
      7/5 - 9/5*r - 3/5*r^2 - 9/50*(1-r)^3 ≤ 7/5 - 9/5*f - 3/5*f^2 - 9/50*(1-f)^3 := by
    have hb : 0 ≤ 9/5 + 3/5*(f+r) - 9/50*((1-f)^2 + (1-f)*(1-r) + (1-r)^2) := by nlinarith
    linarith [mul_nonneg (sub_nonneg.mpr h2) hb]
  have size {r : ℝ} (hr0 : 0 < r) (hr : 1/r ≤ x) : -r ≤ sinc x ∧ sinc x ≤ r := by
    have h1 : 1 ≤ r*x := by rwa [div_le_iff₀ hr0, mul_comm] at hr
    rw [sinc_of_ne_zero hx.ne', le_div_iff₀ hx, div_le_iff₀ hx]
    constructor <;> linarith [neg_one_le_sin x, sin_le_one x]
  rcases le_or_gt x 7.15 with h3|h3
  · have hc0 : 0 ≤ cos x := by
      rw [← cos_sub_two_pi]
      exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by norm_num at h3 ⊢; linarith)
    obtain ⟨a, b⟩ := size (r := 4/25) (by norm_num) (by norm_num; linarith)
    have := poly (by norm_num) (by norm_num) a b
    norm_num at this
    linarith
  · obtain ⟨a, b⟩ := size (r := 7/50) (by norm_num) (by norm_num at h3 ⊢; linarith)
    have := poly (by norm_num) (by norm_num) a b
    norm_num at this
    linarith

/-! ### Differentiating the characteristic function of a mixture -/

theorem sinc_scale_deriv {y : ℝ} (hy : 0 ≤ y) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => sinc (s*y)) ((cos (s*y) - sinc (s*y))/s) s := by
  rcases hy.eq_or_lt with rfl|hy
  · simpa using hasDerivAt_const s (1:ℝ)
  have h := (sinc_hasDeriv (mul_pos hs hy)).comp s ((hasDerivAt_id' s).mul_const y)
  refine h.congr_deriv ?_
  field_simp

variable {ν : Measure ℝ}

/-- `t φ'(t) = E cos(tY) - φ(t)`. No moment of `Y` is used. -/
theorem unimodal_cf_deriv (hν : IsMixing ν) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cf (unimodalLaw ν)) ((∫ y, cos (t*y) ∂ν - cf (unimodalLaw ν) t)/t) t := by
  have := hν.prob
  have e : cf (unimodalLaw ν) = fun t => ∫ y, sinc (t*y) ∂ν := by
    funext t; exact unimodal_cf hν t
  have hc : Integrable (fun y => cos (t*y)) ν := cos_integrable t
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := t)
    (s := Ioi (t/2)) (F := fun s y => sinc (s*y))
    (F' := fun s y => (cos (s*y) - sinc (s*y))/s) (bound := fun _ => 4/t)
    (Ioi_mem_nhds (half_lt_self ht))
    (Filter.Eventually.of_forall fun s => (sinc_mix_integrable s).aestronglyMeasurable)
    (sinc_mix_integrable t)
    ((hc.sub (sinc_mix_integrable t)).div_const t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y s hs => by
      have hs' : t/2 < s := hs
      have hs0 : 0 < s := by linarith
      rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos hs0, div_le_div_iff₀ hs0 ht]
      have : |cos (s*y) - sinc (s*y)| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [neg_one_le_cos (s*y), cos_le_one (s*y), sinc_le_one (s*y),
          neg_one_le_sinc (s*y)]
      nlinarith)
    (integrable_const _)
    (hν.nonneg.mono fun y hy s hs =>
      sinc_scale_deriv hy ((half_pos ht).trans (show t/2 < s from hs)))
  rw [e]
  refine H.2.congr_deriv ?_
  rw [integral_div, integral_sub hc (sinc_mix_integrable t)]

/-- The cubic differential inequality for every mixture. -/
theorem unimodal_cubic (hν : IsMixing ν) (t : ℝ) :
    cf (unimodalLaw ν) t - ∫ y, cos (t*y) ∂ν ≤ 2*(1 - cf (unimodalLaw ν) t)
      - 3/5*(1 - cf (unimodalLaw ν) t)^2 - 9/50*(1 - cf (unimodalLaw ν) t)^3 := by
  have := hν.prob
  have S := unimodal_prob hν
  have hD : 0 ≤ 1 - cf (unimodalLaw ν) t := sub_nonneg.mpr (cf_range t).2
  have hc : Integrable (fun y => cos (t*y)) ν := cos_integrable t
  have hf := sinc_mix_integrable (ν := ν) t
  set D := 1 - cf (unimodalLaw ν) t with hDdef
  -- tangent line of the concave cubic at `D`
  have pt (y : ℝ) : sinc (t*y) - cos (t*y) ≤ (2*D - 3/5*D^2 - 9/50*D^3
      - (2 - 6/5*D - 27/50*D^2)*D) + (2 - 6/5*D - 27/50*D^2)*(1 - sinc (t*y)) := by
    refine (cubic_curve (t*y)).trans ?_
    have d0 : 0 ≤ 1 - sinc (t*y) := sub_nonneg.mpr (sinc_le_one _)
    generalize 1 - sinc (t*y) = d at *
    have : 0 ≤ (d - D)^2*(3/5 + 9/50*(d + 2*D)) := by positivity
    linarith
  have j : Integrable (fun y => 1 - sinc (t*y)) ν := (integrable_const _).sub hf
  have H := integral_mono (hf.sub hc) ((integrable_const _).add (j.const_mul _)) pt
  simp only [Pi.add_apply, Pi.sub_apply] at H
  rw [integral_sub hf hc, integral_add (integrable_const _) (j.const_mul _), integral_const_mul,
    integral_sub (integrable_const _) hf, ← unimodal_cf hν] at H
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at H
  rw [← hDdef] at H
  linarith

theorem unimodal_gap_pos (hν : IsMixing ν) {t : ℝ} (ht : 0 < t) :
    0 < 1 - cf (unimodalLaw ν) t := by
  have := hν.prob
  have hf := sinc_mix_integrable (ν := ν) t
  have e : 1 - cf (unimodalLaw ν) t = ∫ y, (1 - sinc (t*y)) ∂ν := by
    rw [integral_sub (integrable_const _) hf, unimodal_cf hν]; simp
  have n (y : ℝ) : 0 ≤ 1 - sinc (t*y) := sub_nonneg.mpr (sinc_le_one _)
  rw [e]
  refine lt_of_le_of_ne (integral_nonneg n) fun h => ?_
  have z := (integral_eq_zero_iff_of_nonneg n ((integrable_const _).sub hf)).mp h.symm
  have : (fun y : ℝ => y) =ᵐ[ν] 0 := by
    filter_upwards [z, hν.nonneg] with y h1 h2
    by_contra q
    have : 0 < y := lt_of_le_of_ne h2 (Ne.symm q)
    have h3 := sinc_lt_one (mul_pos ht this)
    simp only [Pi.zero_apply] at h1
    linarith
  have := integral_congr_ae this
  have p := hν.pos
  simp only [Pi.zero_apply, integral_zero] at this
  linarith

/-! ### Two monotone quantities -/

/-- `t (1 + φ(t))` is nondecreasing. -/
theorem line_monotone (hν : IsMixing ν) :
    MonotoneOn (fun t => t*(1 + cf (unimodalLaw ν) t)) (Ioi (0:ℝ)) := by
  have := hν.prob
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t*(1 + cf (unimodalLaw ν) t))
      (1 + ∫ y, cos (t*y) ∂ν) t := by
    refine ((hasDerivAt_id' t).mul ((unimodal_cf_deriv hν ht).const_add 1)).congr_deriv ?_
    field_simp
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  linarith [(cf_range (μ := ν) t).1, show cf ν t = ∫ y, cos (t*y) ∂ν from rfl]

/-- The cubic weight as a function of the gap. -/
def cubicW (d : ℝ) : ℝ := 1 - 3/20*d - 27/800*d^2

theorem cubicW_pos {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) : 0 < cubicW d := by
  unfold cubicW; nlinarith

theorem cubicW_anti {d e : ℝ} (h0 : 0 ≤ d) (h : d ≤ e) : cubicW e ≤ cubicW d := by
  unfold cubicW; nlinarith

/-- `t² W(d(t))² / d(t)` is nondecreasing until the gap reaches one. -/
theorem cubic_monotone (hν : IsMixing ν) {a b : ℝ} (ha : 0 < a)
    (h : ∀ t ∈ Icc a b, 1 - cf (unimodalLaw ν) t ≤ 1) :
    MonotoneOn (fun t => t^2*cubicW (1 - cf (unimodalLaw ν) t)^2/(1 - cf (unimodalLaw ν) t))
      (Icc a b) := by
  set φ := cf (unimodalLaw ν) with hφ
  let E : ℝ → ℝ := fun t => φ t - ∫ y, cos (t*y) ∂ν
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t^2*cubicW (1 - φ t)^2/(1 - φ t))
      (t*cubicW (1 - φ t)*(2*cubicW (1 - φ t)*(1 - φ t)
        - E t*(1 + 3/20*(1 - φ t) + 81/800*(1 - φ t)^2))/(1 - φ t)^2) t := by
    have g := (unimodal_gap_pos hν ht).ne'
    have d1 : HasDerivAt (fun t => 1 - φ t) (E t/t) t :=
      ((unimodal_cf_deriv hν ht).const_sub 1).congr_deriv (by simp only [E, hφ]; ring)
    have d2 : HasDerivAt (fun t => cubicW (1 - φ t)) (-(3/20 + 27/400*(1 - φ t))*(E t/t)) t := by
      have := ((d1.const_mul (3/20)).const_sub 1).sub ((d1.pow 2).const_mul (27/800))
      refine this.congr_deriv ?_
      push_cast; ring
    have d3 := (((hasDerivAt_pow 2 t).mul (d2.pow 2)).div d1 g)
    refine d3.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply]
    change 1 - φ t ≠ 0 at g
    push_cast
    generalize E t = E at *
    have hW : cubicW (1 - φ t) = 1 - 3/20*(1 - φ t) - 27/800*(1 - φ t)^2 := rfl
    rw [hW]
    generalize 1 - φ t = d at *
    field_simp
    ring
  have sub {t : ℝ} (ht : t ∈ Icc a b) : 0 < t := ha.trans_le ht.1
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hd x (sub hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (sub (interior_subset hx))).differentiableAt.differentiableWithinAt)
  intro t ht
  have ht := interior_subset ht
  have t0 := sub ht
  rw [(hd t t0).deriv]
  have g := unimodal_gap_pos hν t0
  have g1 := h t ht
  have c : E t ≤ 2*(1 - φ t) - 3/5*(1 - φ t)^2 - 9/50*(1 - φ t)^3 := unimodal_cubic hν t
  change 0 < 1 - φ t at g
  change 1 - φ t ≤ 1 at g1
  have W := cubicW_pos g.le g1
  refine div_nonneg (mul_nonneg (by positivity) ?_) (sq_nonneg _)
  have hW : cubicW (1 - φ t) = 1 - 3/20*(1 - φ t) - 27/800*(1 - φ t)^2 := rfl
  rw [hW]
  generalize 1 - φ t = d at *
  generalize E t = E at *
  have m := mul_le_mul_of_nonneg_right c
    (show 0 ≤ 1 + 3/20*d + 81/800*d^2 by positivity)
  have : 0 ≤ d^4*(1/1000) := by positivity
  nlinarith [mul_pos g g, mul_pos (mul_pos g g) g, mul_pos (mul_pos g g) (mul_pos g g),
    mul_pos (mul_pos (mul_pos g g) g) (mul_pos g g)]

end DuffieZhu
