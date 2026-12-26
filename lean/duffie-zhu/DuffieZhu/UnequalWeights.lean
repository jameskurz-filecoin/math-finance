module
public import DuffieZhu.Sharpness

@[expose] public noncomputable section

/-! ## Unequal class sizes with two counterparties

Class `0` with weight `w₀` is cleared and the remaining classes have weights `w j`. With two
counterparties, clearing helps every nondegenerate symmetric integrable law as soon as
`∑ √|w j / w₀| ≤ 1/2`, including equality. Unimodality is not needed. -/

namespace DuffieZhu
open Real MeasureTheory Set

/-- Twice the expected exposure saved by clearing the class of weight `w₀` with `M` other
dealers, when the remaining classes have weights `w`. -/
def weightedGain (μ : Measure ℝ) {n : ℕ} (w₀ : ℝ) (w : Fin n → ℝ) (M : ℕ) : ℝ :=
  (M:ℝ)*((∫ x : Fin (n+1) → ℝ, |w₀*x 0 + ∑ j, w j*x j.succ| ∂(Measure.pi fun _ => μ))
    - ∫ x : Fin n → ℝ, |∑ j, w j*x j| ∂(Measure.pi fun _ => μ))
    - ∫ x : Fin M → ℝ, |∑ j, w₀*x j| ∂(Measure.pi fun _ => μ)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem cf_even (t : ℝ) : cf μ (-t) = cf μ t := by simp [cf]

omit [IsProbabilityMeasure μ] in
theorem cf_abs (t : ℝ) : cf μ |t| = cf μ t := by
  rcases abs_choice t with h|h <;> rw [h]
  exact cf_even t

/-- Fourier form of the weighted saving. -/
theorem weighted_represents (hs : μ.map (fun x => -x) = μ)
    (hi : Integrable (fun x : ℝ => |x|) μ) {n : ℕ} (w₀ : ℝ) (w : Fin n → ℝ) (M : ℕ) :
    Represents (fun t => (M*((1 - cf μ (t*w₀))*∏ j, cf μ (t*w j)) - (1 - cf μ (t*w₀)^M))/t^2)
      (weightedGain μ w₀ w M) := by
  have H := weighted_cost hs hi (Fin.cons w₀ w : Fin (n+1) → ℝ)
  have J := weighted_cost hs hi w
  have L := weighted_cost hs hi (fun _ : Fin M => w₀)
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at H
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at L
  have e : (fun t => (M*((1 - cf μ (t*w₀))*∏ j, cf μ (t*w j)) - (1 - cf μ (t*w₀)^M))/t^2) =
      fun t => M*((1 - cf μ (t*w₀)*∏ j, cf μ (t*w j))/t^2 - (1 - ∏ j, cf μ (t*w j))/t^2)
        - (1 - cf μ (t*w₀)^M)/t^2 := by
    funext t; ring
  rw [e]
  have i := (H.integrable.sub J.integrable).const_mul (M:ℝ)
  refine ⟨i.sub L.integrable, ?_⟩
  simp only [Pi.sub_apply] at i
  rw [integral_sub i L.integrable, integral_const_mul, integral_sub H.integrable J.integrable,
    H.eq, J.eq, L.eq, weightedGain]
  ring

theorem one_sub_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h1 : ∀ i, f i ≤ 1)
    (h0 : ∀ i, -1 ≤ f i) : 1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have p : |∏ i ∈ s, f i| ≤ 1 :=
      Finset.prod_induction f (fun x => |x| ≤ 1)
        (fun a b ha hb => by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b])
        (by simp) fun i _ => abs_le.mpr ⟨h0 i, h1 i⟩
    have q := (abs_le.mp p).2
    nlinarith [mul_nonneg (sub_nonneg.mpr (h1 a)) (sub_nonneg.mpr q)]

/-- The characteristic function has zero derivative at the origin. -/
theorem cf_deriv_zero (hi : Integrable (fun x : ℝ => |x|) μ) : HasDerivAt (cf μ) 0 0 := by
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0:ℝ))
    (s := univ) (F := fun t x => cos (t*x)) (F' := fun t x => -sin (t*x)*x)
    (bound := fun x => |x|) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (cos_integrable t).aestronglyMeasurable)
    (cos_integrable 0) (by fun_prop)
    (Filter.Eventually.of_forall fun x t _ => by
      rw [norm_mul, norm_neg, norm_eq_abs, norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)) hi
    (Filter.Eventually.of_forall fun x t _ => by
      simpa using ((hasDerivAt_id' t).mul_const x).cos)
  have := H.2
  simp only [zero_mul, sin_zero, neg_zero, integral_zero] at this
  exact this

/-- A gap that shrinks at most linearly along a geometric sequence must vanish, because its
derivative at the origin is zero. -/
theorem no_linear_gap (hi : Integrable (fun x : ℝ => |x|) μ) {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
    (h : ∀ t > 0, l*(1 - cf μ t) ≤ 1 - cf μ (l*t)) : ∀ t > 0, 1 - cf μ t ≤ 0 := by
  intro t ht
  have it (k : ℕ) : l^k*(1 - cf μ t) ≤ 1 - cf μ (l^k*t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := h (l^k*t) (by positivity)
      rw [← mul_assoc, ← pow_succ'] at a
      have b := mul_le_mul_of_nonneg_left ih h0.le
      rw [← mul_assoc, ← pow_succ'] at b
      exact b.trans a
  have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (cf_deriv_zero hi))
  have seq : Filter.Tendsto (fun k : ℕ => l^k*t) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const t
    · exact (by positivity : l^k*t ≠ 0)
  have lim := hd.comp seq
  have up := le_of_tendsto lim (b := -((1 - cf μ t)/t)) (Filter.Eventually.of_forall fun k => by
    have p : 0 < l^k*t := by positivity
    simp only [Function.comp, zero_add, cf_zero, smul_eq_mul]
    rw [inv_mul_le_iff₀ p]
    have e : l^k*t*(-((1 - cf μ t)/t)) = -(l^k*(1 - cf μ t)) := by field_simp
    rw [e]
    linarith [it k])
  by_contra! q
  linarith [div_pos q ht]

/-- **Two counterparties, unequal weights.** If the square roots of the relative weights sum
to at most one half, clearing with `M = 2` helps every nondegenerate symmetric integrable
law. The boundary case is included. -/
theorem two_counterparty_clearing (hs : μ.map (fun x => -x) = μ)
    (hi : Integrable (fun x : ℝ => |x|) μ) (hx : 0 < ∫ x, |x| ∂μ) {n : ℕ} {w₀ : ℝ}
    (h0 : w₀ ≠ 0) (w : Fin n → ℝ) (hw : ∑ j, √|w j/w₀| ≤ 1/2) : 0 < weightedGain μ w₀ w 2 := by
  have R := weighted_represents hs hi w₀ w 2
  let d : ℝ → ℝ := fun t => 1 - cf μ (t*w₀)
  let l : Fin n → ℝ := fun j => |w j/w₀|
  have l0 (j) : 0 ≤ l j := abs_nonneg _
  have d0 (t) : 0 ≤ d t := sub_nonneg.mpr (cf_range _).2
  have d2 (t) : d t ≤ 2 := by have := (cf_range (μ := μ) (t*w₀)).1; simp only [d]; linarith
  have dl (j) (t : ℝ) : 1 - cf μ (t*w j) = d (l j*t) := by
    simp only [d, l]
    congr 1
    have e : |t*w j| = |(|w j/w₀|) * t * w₀| := by
      rw [abs_mul, abs_mul, abs_mul, abs_abs, abs_div]
      have := abs_pos.mpr h0
      field_simp
    rw [← cf_abs, e, cf_abs]
  have C := weighted_cost hs hi (fun _ : Fin 1 => w₀)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at C
  have dc : Continuous d := continuous_const.sub (cf_continuous.comp (by fun_prop))
  -- the square of the gap is integrable against `dt/t²`
  have sq_int : IntegrableOn (fun t => d t^2/t^2) ray := by
    refine Integrable.mono' (C.integrable.const_mul 2)
      ((dc.pow 2).measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_eq_abs, abs_of_nonneg (by positivity), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      change d t^2 ≤ 2*d t; nlinarith [d0 t, d2 t]) (sq_nonneg _)
  set Q := ∫ t in ray, d t^2/t^2 with hQ
  have scaled {k : ℝ} (hk : 0 < k) : IntegrableOn (fun t => d (k*t)^2/t^2) ray ∧
      ∫ t in ray, d (k*t)^2/t^2 = k*Q := by
    have e : (fun t => d (k*t)^2/t^2) = fun t => k^2*(d (k*t)^2/(k*t)^2) := by
      funext t
      rw [mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
    rw [e]
    refine ⟨(scale_integrable sq_int hk).const_mul _, ?_⟩
    rw [integral_const_mul, integral_comp_mul_left_Ioi (fun t => d t^2/t^2) 0 hk, mul_zero,
      smul_eq_mul, ← hQ]
    field_simp
  -- the bilateral loss from one class, by the arithmetic-geometric inequality
  have cross_int (j) : IntegrableOn (fun t => d t*d (l j*t)/t^2) ray := by
    refine Integrable.mono' (C.integrable.const_mul 2) ((dc.mul (dc.comp
      (continuous_const.mul continuous_id))).measurable.div
        (measurable_id.pow_const 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have a := d0 (l j*t)
    have b := d0 t
    rw [norm_eq_abs, abs_of_nonneg (by positivity), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by change _ ≤ 2*d t; nlinarith [d2 (l j*t)]) (sq_nonneg _)
  have amgm (j) (hj : 0 < l j) (t : ℝ) : √(l j)*(d t^2/t^2) + (√(l j))⁻¹*(d (l j*t)^2/t^2) -
      2*(d t*d (l j*t)/t^2) = (√(l j))⁻¹*((√(l j)*d t - d (l j*t))^2/t^2) := by
    have : √(l j) ≠ 0 := (sqrt_pos.mpr hj).ne'
    field_simp
    ring
  have amgm_int (j) (hj : 0 < l j) : 2*√(l j)*Q - 2*∫ t in ray, d t*d (l j*t)/t^2 =
      ∫ t in ray, (√(l j))⁻¹*((√(l j)*d t - d (l j*t))^2/t^2) := by
    obtain ⟨s1, s2⟩ := scaled hj
    simp_rw [← amgm j hj]
    have a : IntegrableOn (fun t => √(l j)*(d t^2/t^2) + (√(l j))⁻¹*(d (l j*t)^2/t^2)) ray :=
      (sq_int.const_mul _).add (s1.const_mul _)
    rw [integral_sub a ((cross_int j).const_mul 2), integral_add (sq_int.const_mul _)
      (s1.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, s2, ← hQ]
    have : √(l j) ≠ 0 := (sqrt_pos.mpr hj).ne'
    have e : (√(l j))⁻¹*(l j*Q) = √(l j)*Q := by
      nth_rewrite 2 [← mul_self_sqrt hj.le]
      field_simp
    rw [e]; ring
  have cross_le (j) : ∫ t in ray, d t*d (l j*t)/t^2 ≤ √(l j)*Q := by
    rcases (l0 j).eq_or_lt with h|h
    · have z : d 0 = 0 := by simp [d, cf_zero]
      simp [← h, z]
    · have : 0 ≤ ∫ t in ray, (√(l j))⁻¹*((√(l j)*d t - d (l j*t))^2/t^2) :=
        integral_nonneg fun t => by positivity
      linarith [amgm_int j h]
  have ray_pos : 0 < ∫ t in ray, (1 - cf μ (t*w₀))/t^2 := by
    rw [C.eq]
    refine mul_pos ?_ scale_pos
    have e := (mom_one hs hi).symm
    have m1 : ∫ x : Fin 1 → ℝ, |∑ i, w₀*x i| ∂(Measure.pi fun _ => μ) = |w₀| * mom μ 1 := by
      rw [mom, ← integral_const_mul]
      congr 1; funext x; simp [abs_mul]
    rw [m1, ← e]
    exact mul_pos (abs_pos.mpr h0) hx
  have Q0 : 0 < Q := by
    refine transfer_positive (ρ := fun t => d t/t^2)
      (fun t _ => div_nonneg (d0 t) (sq_nonneg _)) ray_pos sq_int fun t ht =>
        ⟨by positivity, fun h => ?_⟩
    have : 0 < d t := (div_pos_iff_of_pos_right (by positivity)).mp h
    positivity
  -- integrate the pointwise lower bound
  have sum_int : IntegrableOn (fun t => ∑ j, d t*d (l j*t)/t^2) ray :=
    integrable_finsetSum _ fun j _ => cross_int j
  have low : Q - 2*∑ j, ∫ t in ray, d t*d (l j*t)/t^2 ≤ weightedGain μ w₀ w 2*scale := by
    rw [← R.eq, ← integral_finsetSum _ fun j _ => cross_int j, hQ, ← integral_const_mul,
      ← integral_sub sq_int (sum_int.const_mul 2)]
    refine setIntegral_mono_on (sq_int.sub (sum_int.const_mul 2)) R.integrable measurableSet_Ioi
      fun t _ => ?_
    have P := one_sub_prod_le Finset.univ (fun j => cf μ (t*w j)) (fun j => (cf_range _).2)
      fun j => (cf_range _).1
    simp only [dl] at P
    have P' := mul_le_mul_of_nonneg_left P (d0 t)
    rw [Finset.mul_sum] at P'
    rw [← Finset.sum_div, ← mul_div_assoc, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    push_cast
    have e : cf μ (t*w₀) = 1 - d t := by simp only [d]; ring
    rw [e]
    nlinarith
  have bound : ∑ j, ∫ t in ray, d t*d (l j*t)/t^2 ≤ (∑ j, √(l j))*Q := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => cross_le j
  refine pos_of_mul_pos_left (lt_of_lt_of_le ?_ low) scale_pos.le
  -- strictness, including the boundary `∑ √λ = 1/2`
  rcases hw.lt_or_eq with hlt|heq
  · have : (∑ j, √(l j))*Q < 1/2*Q := mul_lt_mul_of_pos_right hlt Q0
    linarith
  · have ex : ∃ j, 0 < l j := by
      by_contra! q
      have : ∑ j, √|w j/w₀| = 0 := Finset.sum_eq_zero fun j _ => by
        rw [sqrt_eq_zero']; exact q j
      linarith
    obtain ⟨i, hi0⟩ := ex
    have li : √(l i) ≤ 1/2 := heq ▸ Finset.single_le_sum
      (f := fun j => √(l j)) (fun j _ => sqrt_nonneg _) (Finset.mem_univ i)
    have li1 : l i < 1 := by
      have := mul_self_sqrt hi0.le
      nlinarith [sqrt_nonneg (l i)]
    have strict : ∫ t in ray, d t*d (l i*t)/t^2 < √(l i)*Q := by
      have nn : 0 ≤ ∫ t in ray, (√(l i))⁻¹*((√(l i)*d t - d (l i*t))^2/t^2) :=
        integral_nonneg fun t => by positivity
      rcases nn.lt_or_eq with p|p
      · linarith [amgm_int i hi0]
      exfalso
      -- equality would make the gap self-similar with exponent one half
      have r0 := sqrt_pos.mpr hi0
      have ii : IntegrableOn (fun t => (√(l i))⁻¹*((√(l i)*d t - d (l i*t))^2/t^2)) ray := by
        have a : IntegrableOn (fun t => √(l i)*(d t^2/t^2) + (√(l i))⁻¹*(d (l i*t)^2/t^2)) ray :=
          (sq_int.const_mul _).add ((scaled hi0).1.const_mul _)
        exact (a.sub ((cross_int i).const_mul 2)).congr
          (Filter.Eventually.of_forall fun t => amgm i hi0 t)
      have z := (integral_eq_zero_iff_of_nonneg (fun t => by positivity) ii).mp p.symm
      have z' : (fun t => √(l i)*d t) =ᵐ[volume.restrict ray] fun t => d (l i*t) := by
        filter_upwards [z, ae_restrict_mem measurableSet_Ioi] with t h1 ht
        have ht : 0 < t := ht
        simp only [Pi.zero_apply] at h1
        have h2 : (√(l i)*d t - d (l i*t))^2/t^2 = 0 := by
          rcases mul_eq_zero.mp h1 with q|q
          · exact absurd q (inv_pos.mpr r0).ne'
          · exact q
        have h3 : (√(l i)*d t - d (l i*t))^2 = 0 := by
          rcases div_eq_zero_iff.mp h2 with q|q
          · exact q
          · exact absurd q (by positivity)
        exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h3)
      have E := Measure.eqOn_open_of_ae_eq z' isOpen_Ioi
        (continuous_const.mul dc).continuousOn
        (dc.comp (continuous_const.mul continuous_id)).continuousOn
      have lr : l i ≤ √(l i) := by
        nlinarith [mul_self_sqrt hi0.le]
      have w1 := abs_pos.mpr h0
      -- the gap of `μ` itself inherits the self-similarity
      have ss : ∀ t > 0, l i*(1 - cf μ t) ≤ 1 - cf μ (l i*t) := fun t ht => by
        have e := E (show t/|w₀| ∈ Ioi (0:ℝ) from div_pos ht w1)
        have back (s : ℝ) (hs : 0 < s) : d (s/|w₀|) = 1 - cf μ s := by
          simp only [d]
          rw [← cf_abs, abs_mul, abs_div, abs_abs, div_mul_cancel₀ _ w1.ne', cf_abs]
        simp only at e
        rw [← mul_div_assoc, back t ht, back _ (mul_pos hi0 ht)] at e
        rw [← e]
        exact mul_le_mul_of_nonneg_right lr (sub_nonneg.mpr (cf_range t).2)
      have zero := no_linear_gap hi hi0 li1 ss
      have : ∫ t in ray, (1 - cf μ (t*w₀))/t^2 ≤ 0 := by
        refine setIntegral_nonpos measurableSet_Ioi fun t ht => ?_
        have := zero (|t*w₀|) (abs_pos.mpr (mul_ne_zero (show 0 < t from ht).ne' h0))
        rw [cf_abs] at this
        exact div_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)
      linarith
    have : ∑ j, ∫ t in ray, d t*d (l j*t)/t^2 < ∑ j, √(l j)*Q :=
      Finset.sum_lt_sum (fun j _ => cross_le j) ⟨i, Finset.mem_univ i, strict⟩
    rw [← Finset.sum_mul] at this
    have e : (∑ j, √(l j)) = 1/2 := heq
    rw [e] at this
    linarith

end DuffieZhu
