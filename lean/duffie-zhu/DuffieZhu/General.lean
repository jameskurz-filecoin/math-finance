module
public import DuffieZhu.CoreReduction
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
public import Mathlib.Probability.Independence.Basic

@[expose] public noncomputable section

/-! ## Symmetric integrable laws on the real line

The model of `Defs` restated for native Mathlib probability measures. Moments are
integrals against product measures, so `mom μ m = E|X₁ + ⋯ + X_m|` for independent
copies. Nothing here assumes a second moment or finite support. -/

namespace DuffieZhu
open Real MeasureTheory Set

/-- A nondegenerate symmetric law on `ℝ` with finite mean. -/
structure IsSymLaw (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  symm : μ.map (fun x => -x) = μ
  integrable : Integrable (fun x : ℝ => |x|) μ
  nondeg : 0 < ∫ x, |x| ∂μ

/-- `E|X₁ + ⋯ + X_m|` for independent copies of a variable with law `μ`. -/
def mom (μ : Measure ℝ) (m : ℕ) : ℝ :=
  ∫ x : Fin m → ℝ, |∑ i, x i| ∂(Measure.pi fun _ => μ)

/-- Twice the expected exposure saved by clearing one of `K` classes with `M` other dealers. -/
def gain (μ : Measure ℝ) (K M : ℕ) : ℝ := (M : ℝ) * (mom μ K - mom μ (K-1)) - mom μ M

/-- The characteristic function of a symmetric law. -/
def cf (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x, cos (t*x) ∂μ

/-- `mom` is the absolute moment of any independent family with common law `μ`. -/
theorem mom_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {m : ℕ} {X : Fin m → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : ProbabilityTheory.iIndepFun X P) (hlaw : ∀ i, P.map (X i) = μ) :
    ∫ ω, |∑ i, X i ω| ∂P = mom μ m := by
  have h := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (hX i).aemeasurable)).mp hind
  simp only [hlaw] at h
  rw [mom, ← h, integral_map (measurable_pi_iff.mpr hX).aemeasurable]
  exact (by fun_prop : Measurable fun x : Fin m → ℝ => |∑ i, x i|).aestronglyMeasurable

section General
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem cos_integrable (t : ℝ) : Integrable (fun x : ℝ => cos (t*x)) μ :=
  Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => abs_cos_le_one _)

theorem cf_range (t : ℝ) : -1 ≤ cf μ t ∧ cf μ t ≤ 1 := by
  constructor
  · simpa [cf] using integral_mono (μ := μ) (integrable_const (-1 : ℝ)) (cos_integrable t)
      (fun x => neg_one_le_cos (t*x))
  · simpa [cf] using integral_mono (μ := μ) (cos_integrable t) (integrable_const (1 : ℝ))
      (fun x => cos_le_one (t*x))

theorem cf_zero : cf μ 0 = 1 := by simp [cf]

theorem cf_continuous : Continuous (cf μ) :=
  continuous_of_dominated (bound := fun _ => 1) (fun t => by fun_prop)
    (fun t => Filter.Eventually.of_forall fun x => abs_cos_le_one _) (integrable_const _)
    (Filter.Eventually.of_forall fun x => by fun_prop)

omit [IsProbabilityMeasure μ] in
theorem sin_integral_zero (hs : μ.map (fun x => -x) = μ) (t : ℝ) : ∫ x, sin (t*x) ∂μ = 0 := by
  have h : ∫ x, sin (t*x) ∂(μ.map fun x => -x) = ∫ x, sin (t * -x) ∂μ :=
    integral_map (by fun_prop) (by fun_prop)
  rw [hs] at h
  simp only [mul_neg, sin_neg, integral_neg] at h
  linarith

theorem cexp_integral (hs : μ.map (fun x => -x) = μ) (t : ℝ) :
    ∫ x, Complex.exp (↑(t*x) * Complex.I) ∂μ = (cf μ t : ℂ) := by
  have e (x : ℝ) : Complex.exp (↑(t*x) * Complex.I) =
      ((cos (t*x) : ℝ) : ℂ) + ((sin (t*x) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; rfl
  have i₁ : Integrable (fun x : ℝ => ((cos (t*x) : ℝ) : ℂ)) μ := (cos_integrable t).ofReal
  have i₂ : Integrable (fun x : ℝ => ((sin (t*x) : ℝ) : ℂ) * Complex.I) μ :=
    (Integrable.of_bound (by fun_prop : AEStronglyMeasurable (fun x : ℝ => sin (t*x)) μ) 1
      (Filter.Eventually.of_forall fun x => abs_sin_le_one _)).ofReal.mul_const _
  simp_rw [e]
  rw [integral_add i₁ i₂, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    sin_integral_zero hs]
  simp [cf]

/-- Weighted sums of independent symmetric copies: the characteristic functions multiply. -/
theorem cos_sum (hs : μ.map (fun x => -x) = μ) {n : ℕ} (l : Fin n → ℝ) (t : ℝ) :
    ∫ x : Fin n → ℝ, cos (t * ∑ i, l i * x i) ∂(Measure.pi fun _ => μ) =
      ∏ i, cf μ (t * l i) := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ) (𝕜 := ℂ)
    (fun i x => Complex.exp (↑((t * l i)*x) * Complex.I))
  simp only [cexp_integral hs, ← Complex.exp_sum] at h
  have h' := congrArg Complex.re h
  rw [← Complex.ofReal_prod, Complex.ofReal_re, ← RCLike.re_eq_complex_re, ← integral_re] at h'
  · rw [← h']
    apply integral_congr_ae
    filter_upwards with x
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re,
      Finset.mul_sum]
    simp only [mul_assoc]
  · refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards with x
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, Complex.norm_exp_ofReal_mul_I]

/-- Fourier representation of an absolute moment. Only the first moment is used. -/
theorem abs_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hm : Measurable S) (hS : Integrable (fun ω => |S ω|) P) :
    Represents (fun t => (1 - ∫ ω, cos (t * S ω) ∂P)/t^2) (∫ ω, |S ω| ∂P) := by
  let F : ℝ → Ω → ℝ := fun t ω => (1 - cos (t * S ω))/t^2
  have hF : Measurable (Function.uncurry F) := by
    unfold F; fun_prop
  have hn (t : ℝ) (ω : Ω) : 0 ≤ F t ω :=
    div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)
  have I : Integrable (Function.uncurry F) ((volume.restrict ray).prod P) := by
    refine (integrable_prod_iff' hF.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun ω => (scalar_cost (S ω)).integrable, ?_⟩
    refine (hS.mul_const scale).congr (Filter.Eventually.of_forall fun ω => ?_)
    change |S ω| * scale = ∫ t in ray, ‖F t ω‖
    simp only [norm_eq_abs, abs_of_nonneg (hn _ _)]
    exact (scalar_cost (S ω)).eq.symm
  have e (t : ℝ) : ∫ ω, F t ω ∂P = (1 - ∫ ω, cos (t * S ω) ∂P)/t^2 := by
    have hc : Integrable (fun ω => cos (t * S ω)) P :=
      Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => abs_cos_le_one _)
    unfold F
    rw [integral_div, integral_sub (integrable_const _) hc]
    simp
  constructor
  · exact I.integral_prod_left.congr (Filter.Eventually.of_forall e)
  · simp_rw [← e]
    rw [integral_integral_swap I, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (scalar_cost (S ω)).eq)

theorem sum_integrable (hi : Integrable (fun x : ℝ => |x|) μ) {n : ℕ} (l : Fin n → ℝ) :
    Integrable (fun x : Fin n → ℝ => |∑ i, l i * x i|) (Measure.pi fun _ => μ) := by
  have h : Integrable (fun x : ℝ => x) μ :=
    (integrable_norm_iff (f := fun x : ℝ => x) (by fun_prop)).mp hi
  exact (integrable_finsetSum _ fun i _ =>
    (integrable_comp_eval (μ := fun _ => μ) (i := i) h).const_mul (l i)).abs

/-- The weighted absolute moment and its Fourier representation. -/
theorem weighted_cost (hs : μ.map (fun x => -x) = μ) (hi : Integrable (fun x : ℝ => |x|) μ)
    {n : ℕ} (l : Fin n → ℝ) :
    Represents (fun t => (1 - ∏ i, cf μ (t * l i))/t^2)
      (∫ x : Fin n → ℝ, |∑ i, l i * x i| ∂(Measure.pi fun _ => μ)) := by
  simpa only [cos_sum hs] using abs_cost (P := Measure.pi fun _ : Fin n => μ)
    (S := fun x => ∑ i, l i * x i) (by fun_prop) (sum_integrable hi l)

theorem mom_cost (hs : μ.map (fun x => -x) = μ) (hi : Integrable (fun x : ℝ => |x|) μ) (n : ℕ) :
    Represents (fun t => (1 - cf μ t ^ n)/t^2) (mom μ n) := by
  simpa [mom] using weighted_cost hs hi (fun _ : Fin n => (1:ℝ))

theorem Represents.unique {f : ℝ → ℝ} {v w : ℝ} (h : Represents f v) (h' : Represents f w) :
    v = w :=
  mul_right_cancel₀ scale_pos.ne' (h.eq.symm.trans h'.eq)

omit [IsProbabilityMeasure μ] in
theorem mom_zero : mom μ 0 = 0 := by simp [mom]

theorem mom_one (hs : μ.map (fun x => -x) = μ) (hi : Integrable (fun x : ℝ => |x|) μ) :
    mom μ 1 = ∫ x, |x| ∂μ := by
  refine (mom_cost hs hi 1).unique ?_
  simpa [cf] using abs_cost (P := μ) (S := fun x => x) measurable_id hi

omit [IsProbabilityMeasure μ] in
theorem mom_nonneg (n : ℕ) : 0 ≤ mom μ n := integral_nonneg fun _ => abs_nonneg _

/-- The mean of the leave-one-out sums: the averaging step behind monotonicity in `M`. -/
theorem mom_step (hs : μ.map (fun x => -x) = μ) (hi : Integrable (fun x : ℝ => |x|) μ) (n : ℕ) :
    (n : ℝ) * mom μ (n+1) ≤ (n+1 : ℝ) * mom μ n := by
  let l : Fin (n+1) → Fin (n+1) → ℝ := fun j i => if i = j then 0 else 1
  have hl (j : Fin (n+1)) :
      ∫ x : Fin (n+1) → ℝ, |∑ i, l j i * x i| ∂(Measure.pi fun _ => μ) = mom μ n := by
    refine (weighted_cost hs hi (l j)).unique ?_
    convert mom_cost hs hi n using 5 with t
    rw [Fintype.prod_eq_mul_prod_compl j, Finset.prod_congr rfl
      (g := fun _ => cf μ t) (fun i hi => by
        simp [l, show i ≠ j by simpa using hi])]
    simp [l, cf_zero, Finset.card_compl]
  have key (x : Fin (n+1) → ℝ) : (n:ℝ) * |∑ i, x i| ≤ ∑ j, |∑ i, l j i * x i| := by
    have e : ∑ j, ∑ i, l j i * x i = n * ∑ i, x i := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have h1 (j : Fin (n+1)) : l j i = 1 - if i = j then 1 else 0 := by
        by_cases h : i = j <;> simp [l, h]
      simp [h1]
    calc (n:ℝ) * |∑ i, x i| = |∑ j, ∑ i, l j i * x i| := by
          rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
  have h0 := sum_integrable hi (fun _ : Fin (n+1) => (1:ℝ))
  simp only [one_mul] at h0
  have H := integral_mono (μ := Measure.pi fun _ : Fin (n+1) => μ) (h0.const_mul (n:ℝ))
    (integrable_finsetSum Finset.univ fun j _ => sum_integrable hi (l j)) key
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => sum_integrable hi (l j))] at H
  simpa [hl, mom] using H

theorem mom_antitone (hs : μ.map (fun x => -x) = μ) (hi : Integrable (fun x : ℝ => |x|) μ)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : mom μ n / n ≤ mom μ m / m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    have : 0 < n := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_succ, mul_comm,
      mul_comm (mom μ n)]
    exact mom_step hs hi n

/-- The gain per dealer is nondecreasing in the number of dealers. -/
theorem gain_mono (hs : μ.map (fun x => -x) = μ) (hi : Integrable (fun x : ℝ => |x|) μ)
    (K : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : gain μ K m / m ≤ gain μ K n / n := by
  have : 0 < n := by omega
  simp only [gain, sub_div, mul_div_cancel_left₀ _ (show (m : ℝ) ≠ 0 by positivity),
    mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by positivity)]
  exact sub_le_sub_left (mom_antitone hs hi hm hmn) _

theorem gain_pos_mono (hs : μ.map (fun x => -x) = μ) (hi : Integrable (fun x : ℝ => |x|) μ)
    {K m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (h : 0 < gain μ K m) : 0 < gain μ K n := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have L := (div_pos h (by positivity : (0:ℝ) < m)).trans_le (gain_mono hs hi K hm hmn)
  exact (div_pos_iff_of_pos_right hn).mp L

/-- The Fourier comparison for every symmetric integrable law. -/
theorem gain_represents (hs : μ.map (fun x => -x) = μ) (hi : Integrable (fun x : ℝ => |x|) μ)
    {K : ℕ} (hk : 1 ≤ K) (M : ℕ) :
    Represents (fun t => h K M (cf μ t)/t^2) (gain μ K M) := by
  have H := mom_cost hs hi K
  have J := mom_cost hs hi (K-1)
  have L := mom_cost hs hi M
  have e : (fun t => h K M (cf μ t)/t^2) =
      fun t => M*((1-cf μ t ^ K)/t^2 - (1-cf μ t ^ (K-1))/t^2) - (1-cf μ t ^ M)/t^2 := by
    funext t
    rw [h, show cf μ t ^ K = cf μ t ^ (K-1) * cf μ t by
      rw [← pow_succ, Nat.sub_add_cancel hk]]
    ring
  rw [e]
  have i := (H.integrable.sub J.integrable).const_mul (M:ℝ)
  refine ⟨i.sub L.integrable, ?_⟩
  simp only [Pi.sub_apply] at i
  rw [integral_sub i L.integrable, integral_const_mul, integral_sub H.integrable J.integrable,
    H.eq, J.eq, L.eq, gain]
  ring

/-! ### The three-frequency reduction for general laws -/

theorem cf_tangent (t k d : ℝ)
    (ht : ∀ x, cos (k*arccos (cf μ t)) + d*(cos x - cf μ t) ≤ cos (k*x)) :
    cos (k*arccos (cf μ t)) ≤ cf μ (k*t) := by
  have i : Integrable (fun x => d*(cos (t*x) - cf μ t)) μ :=
    ((cos_integrable t).sub (integrable_const _)).const_mul d
  have i' : Integrable (fun x => cos (k*(t*x))) μ := by
    simpa only [mul_assoc] using cos_integrable (μ := μ) (k*t)
  have H := integral_mono ((integrable_const _).add i) i' (fun x => ht (t*x))
  simp only [Pi.add_apply] at H
  rw [integral_add (integrable_const _) i, integral_const_mul,
    integral_sub (cos_integrable t) (integrable_const _)] at H
  simpa [cf, mul_assoc] using H

/-- The capped angle of the characteristic function. -/
def cfAngle (μ : Measure ℝ) (t : ℝ) : ℝ := min (arccos (cf μ t)) (π/2)

theorem cfAngle_le (t k : ℝ) (hk : k = 2 ∨ k = 3) : cfAngle μ (k*t) ≤ k * cfAngle μ t := by
  have hp : 0 < k := by rcases hk with rfl|rfl <;> norm_num
  by_cases H : π/2 ≤ k * cfAngle μ t
  · exact (min_le_right _ _).trans H
  have A : arccos (cf μ t) ≤ π/2 := by
    by_contra! h
    rw [cfAngle, min_eq_right h.le] at H
    rcases hk with rfl|rfl <;> linarith [pi_pos]
  rw [cfAngle, min_eq_left A] at H
  rw [cfAngle, cfAngle, min_eq_left A]
  have E := cos_arccos (cf_range (μ := μ) t).1 (cf_range t).2
  have F : cos (k*arccos (cf μ t)) ≤ cf μ (k*t) := by
    rcases hk with rfl|rfl
    · apply cf_tangent t 2 (4*cf μ t)
      intro x
      rw [cos_two_mul, E, cos_two_mul]
      obtain ⟨e,h⟩ := tangent_two (cos x) (cf μ t)
      linarith
    · have hz : √3/2 ≤ cf μ t := by
        rw [← cos_pi_div_six, ← E]
        exact cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_pos]) (by linarith)
      apply cf_tangent t 3 (12*(cf μ t)^2-3)
      intro x
      rw [cos_three_mul, E, cos_three_mul]
      obtain ⟨e,h⟩ := tangent_three (neg_one_le_cos x) hz
      linarith
  refine (min_le_left _ _).trans ((arccos_le_arccos F).trans ?_)
  rw [arccos_cos (mul_nonneg hp.le (arccos_nonneg _)) (by linarith [pi_pos])]

omit [IsProbabilityMeasure μ] in
theorem cfAngle_range (t : ℝ) : cfAngle μ t ∈ Icc 0 (π/2) :=
  ⟨le_min (arccos_nonneg _) pi_div_two_pos.le, min_le_right _ _⟩

theorem cos_cfAngle (t : ℝ) : cos (cfAngle μ t) = max (cf μ t) 0 := by
  rcases le_total (cf μ t) 0 with h|h
  · have H := arccos_le_arccos h
    rw [arccos_zero] at H
    rw [cfAngle, min_eq_right H, cos_pi_div_two, max_eq_right h]
  have H := arccos_le_arccos h
  rw [arccos_zero] at H
  rw [cfAngle, min_eq_left H, cos_arccos (cf_range t).1 (cf_range t).2, max_eq_left h]

/-- The scaled angular radius of a general law. -/
def cfRadius (K : ℕ) (μ : Measure ℝ) (t : ℝ) : ℝ := cfAngle μ t * √(K:ℝ)

theorem cfRadius_valid {K : ℕ} (hk : 3 ≤ K) (hs : μ.map (fun x => -x) = μ)
    (hi : Integrable (fun x : ℝ => |x|) μ) (hx : 0 < ∫ x, |x| ∂μ) : Radius (cfRadius K μ) := by
  have h := mom_cost hs hi 1
  simp only [pow_one] at h
  have hr : Measurable (cfRadius K μ) :=
    (((continuous_arccos.comp cf_continuous).min continuous_const).mul
      continuous_const).measurable
  have hn (t : ℝ) : 0 ≤ cfRadius K μ t := mul_nonneg (cfAngle_range t).1 (sqrt_nonneg _)
  have hi' : IntegrableOn (fun t => cfRadius K μ t ^ 2 / t^2) ray := by
    apply Integrable.mono' (h.integrable.const_mul (K*(π^2/2)))
      ((hr.pow_const 2).div (measurable_id.pow_const 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖cfRadius K μ t ^ 2 / t^2‖ ≤ _ * ((1-cf μ t)/t^2)
    rw [norm_eq_abs, abs_of_nonneg (by positivity), ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have H := cos_le_one_sub_mul_cos_sq (show |cfAngle μ t| ≤ π by
      rw [abs_of_nonneg (cfAngle_range t).1]; linarith [(cfAngle_range (μ := μ) t).2,pi_pos])
    rw [cos_cfAngle] at H
    have E : cfAngle μ t ^ 2 ≤ π^2/2*(1-cf μ t) := by
      have L := (le_max_left (cf μ t) 0).trans H
      field_simp at L
      linarith
    rw [cfRadius, mul_pow, sq_sqrt (by positivity), mul_comm _ (K:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left E (Nat.cast_nonneg _)
  refine ⟨hr, hn, hi', ?_, ?_⟩
  · have hp := h.eq.symm ▸ mul_pos (mom_one hs hi ▸ hx) scale_pos
    apply transfer_positive (ρ := fun t => (1-cf μ t)/t^2)
      (fun t _ => div_nonneg (sub_nonneg.mpr (cf_range t).2) (sq_nonneg _)) hp hi'
    intro t ht
    refine ⟨by positivity, fun H => ?_⟩
    have ht' : 0 < cfAngle μ t := by
      refine lt_of_le_of_ne (cfAngle_range t).1 ?_
      intro e
      have L := cos_cfAngle (μ := μ) t
      rw [← e, cos_zero] at L
      have : 0 < 1-cf μ t := (div_pos_iff_of_pos_right (by positivity)).mp H
      exact (max_lt (by linarith : cf μ t < 1) zero_lt_one).ne L.symm
    unfold cfRadius
    positivity
  · intro k hk t
    unfold cfRadius
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cfAngle_le t k hk) (sqrt_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem cfRadius_cap (K : ℕ) (t : ℝ) : cfRadius K μ t ≤ cap K :=
  mul_le_mul_of_nonneg_right (cfAngle_range t).2 (sqrt_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem cfDensity_cap {K : ℕ} (s : ℝ) (hs : cap K ≤ s) : density (cfRadius K μ) s = 0 := by
  have e (t : ℝ) : layer (cfRadius K μ) t s = 0 :=
    indicator_of_notMem (fun h : s ∈ Ioo 0 (cfRadius K μ t) =>
      h.2.not_ge ((cfRadius_cap K t).trans hs)) _
  simp [density,e]

/-- `clearing_of_floor` for every symmetric integrable probability measure. -/
theorem general_clearing_of_floor {K M : ℕ} (hk : 3 ≤ K) (hm : 4*K-1 ≤ M)
    (hs : μ.map (fun x => -x) = μ)
    (hi : Integrable (fun x : ℝ => |x|) μ) (hx : 0 < ∫ x, |x| ∂μ) {c : ℝ} (hc : 0 ≤ c)
    (floor : ∀ t, -c ≤ cf μ t) {p : ℝ → ℝ} (hp : Test p)
    (below : ∀ u ∈ Icc 0 (cap K),
      (∫ s in Ioo 0 u, p s * s) ≤ ∫ s in Ioo 0 u, pK K s * s)
    (endpoint : (∫ s in Ioo 0 (cap K), p s * s) ≤
      -1 - ((↑(4*K-1 : ℕ) : ℝ) * c^(K-1) * (1+c) + c^(4*K-1)))
    (cert : ∀ ρ, Density ρ → (∀ s ≥ cap K, ρ s = 0) → 0 < ∫ s in ray, p s * ρ s) :
    0 < gain μ K M := by
  have hr := cfRadius_valid hk hs hi hx
  obtain ⟨i,e⟩ := layer_fubini hr hp
  have cost := gain_represents hs hi (by omega : 1 ≤ K) (4*K-1)
  have H : 0 < gain μ K (4*K-1) * scale := by
    refine (cert _ (density_valid hr) cfDensity_cap).trans_le ?_
    rw [e, ← cost.eq]
    apply setIntegral_mono_on i cost.integrable measurableSet_Ioi
    intro t _
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rcases le_total 0 (cf μ t) with hφ|hφ
    · refine (below _ ⟨hr.nonneg t,cfRadius_cap K t⟩).trans ?_
      rw [kernel_integral hk (hr.nonneg t) (cfRadius_cap K t), cfRadius,
        mul_div_cancel_right₀ _ (by positivity), cos_cfAngle, max_eq_left hφ]
    · have ha := arccos_le_arccos hφ
      rw [arccos_zero] at ha
      have hc' : cfRadius K μ t = cap K := by
        rw [cfRadius, cfAngle, min_eq_right ha, cap]
      rw [hc']
      refine endpoint.trans ?_
      have hpow (j : ℕ) : |cf μ t ^ j| ≤ c^j := by
        rw [abs_pow, abs_of_nonpos hφ]
        exact pow_le_pow_left₀ (by linarith) (by linarith [floor t]) j
      have hprod : |(↑(4*K-1 : ℕ) : ℝ) * cf μ t^(K-1) * (1-cf μ t)| ≤
          (↑(4*K-1 : ℕ) : ℝ) * c^(K-1) * (1+c) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (show 0 ≤ 1-cf μ t by linarith)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hpow _) (by positivity))
          (by linarith [floor t]) (by linarith) (by positivity)
      unfold h
      linarith only [(abs_le.mp hprod).1,(abs_le.mp (hpow (4*K-1))).1]
  exact gain_pos_mono hs hi (by omega) hm (pos_of_mul_pos_left H scale_pos.le)

/-- `clearing_of_certificate` for every symmetric integrable probability measure. -/
theorem general_clearing_of_certificate {K M : ℕ} (hk : 3 ≤ K) (hm : 4*K-1 ≤ M)
    (hs : μ.map (fun x => -x) = μ)
    (hi : Integrable (fun x : ℝ => |x|) μ) (hx : 0 < ∫ x, |x| ∂μ)
    (ho : Odd K ∨ ∀ t, 0 ≤ cf μ t)
    (cert : ∀ ρ, Density ρ → (∀ s ≥ cap K, ρ s = 0) → 0 < ∫ s in ray, pK K s * ρ s) :
    0 < gain μ K M := by
  have hr := cfRadius_valid hk hs hi hx
  obtain ⟨i,e⟩ := layer_fubini hr (kernel_test K)
  have cost := gain_represents hs hi (by omega : 1 ≤ K) (4*K-1)
  have H : 0 < gain μ K (4*K-1) * scale := by
    refine (cert _ (density_valid hr) cfDensity_cap).trans_le ?_
    rw [e, ← cost.eq]
    apply setIntegral_mono_on i cost.integrable measurableSet_Ioi
    intro t _
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [kernel_integral hk (hr.nonneg t) (cfRadius_cap K t), cfRadius,
      mul_div_cancel_right₀ _ (by positivity), cos_cfAngle]
    rcases le_total 0 (cf μ t) with hφ|hφ
    · rw [max_eq_left hφ]
    rcases ho with ho|ho
    · rw [max_eq_right hφ]
      obtain ⟨L,E⟩ := negative_removal hk ho (cf_range (μ := μ) t).1 hφ
      rwa [E]
    rw [max_eq_left (ho t)]
  exact gain_pos_mono hs hi (by omega) hm (pos_of_mul_pos_left H scale_pos.le)

/-- Exclusion for even class counts: no symmetric integrable law gains when `M ≤ 2K-1`. -/
theorem general_even_gain_nonpos (hs : μ.map (fun x => -x) = μ)
    (hi : Integrable (fun x : ℝ => |x|) μ) {K M : ℕ} (hk : 2 ≤ K) (he : Even K)
    (hm : 1 ≤ M) (hM : M ≤ 2*K-1) : gain μ K M ≤ 0 := by
  apply (mul_le_mul_iff_left₀ scale_pos).mp
  rw [zero_mul, ← (gain_represents hs hi (by omega : 1 ≤ K) M).eq]
  exact integral_nonpos fun t => div_nonpos_of_nonpos_of_nonneg
    (even_kernel hk he hm hM (cf_range t).1 (cf_range t).2) (sq_nonneg _)

end General

end DuffieZhu
