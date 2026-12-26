module
public import DuffieZhu.Stopped

@[expose] public noncomputable section

/-! ## Unconditional clearing thresholds for symmetric unimodal laws

The weighted kernel integral of `Stopped` is a combination of the integrals
`β n = ∫₀¹ (1-x²)ⁿ`, whose recurrence is rational. The comparison between `β (K-1)` and
`β (4K-2)` follows because `β n² (n + 4/5)` is nonincreasing. No numerical certificate,
interval arithmetic or Fourier series enters. -/

namespace DuffieZhu
open Real MeasureTheory Set

/-! ### The Wallis integrals -/

def β (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, (1 - x^2)^n

theorem beta_ii (n : ℕ) (a b : ℝ) : IntervalIntegrable (fun x : ℝ => (1 - x^2)^n) volume a b :=
  Continuous.intervalIntegrable (by fun_prop) _ _

theorem beta_zero : β 0 = 1 := by simp [β]

theorem beta_rec (n : ℕ) : (2*n+3)*β (n+1) = 2*(n+1)*β n := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => x*(1 - x^2)^(n+1))
      ((2*n+3)*(1 - x^2)^(n+1) - 2*(n+1)*(1 - x^2)^n) x := by
    have h := (hasDerivAt_id' x).mul (((hasDerivAt_pow 2 x).const_sub 1).pow (n+1))
    refine h.congr_deriv ?_
    push_cast
    simp only [pow_succ, Pi.pow_apply]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) (0:ℝ) 1)
  rw [intervalIntegral.integral_sub ((beta_ii _ _ _).const_mul _) ((beta_ii _ _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  norm_num at h
  unfold β
  linarith

theorem beta_succ (n : ℕ) : β (n+1) = 2*(n+1)/(2*n+3)*β n := by
  have : (2*(n:ℝ)+3) ≠ 0 := by positivity
  have := beta_rec n
  field_simp
  linarith

theorem beta_pos (n : ℕ) : 0 < β n := by
  induction n with
  | zero => rw [beta_zero]; exact one_pos
  | succ n ih => rw [beta_succ]; positivity

/-- `β n² (n + 4/5)` is nonincreasing. Its limit is `π/4`, which is not needed. -/
theorem beta_sq_antitone : Antitone fun n : ℕ => β n^2*(n + 4/5) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hb := sq_nonneg (β n)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have q : (2*((n:ℝ)+1)/(2*n+3))^2*((n:ℝ)+1+4/5) ≤ n + 4/5 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc β (n+1)^2*(((n+1:ℕ):ℝ) + 4/5) = β n^2*((2*((n:ℝ)+1)/(2*n+3))^2*((n:ℝ)+1+4/5)) := by
        rw [beta_succ]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left q hb

/-! ### The kernel in the coordinate `s = √(1-y)` -/

/-- `F'(s)/s` for `F(s) = h(1-s²)`. -/
def gapKernel (K M : ℕ) (s : ℝ) : ℝ :=
  2*M*(1 - s^2)^(K-2)*(1 - K*s^2 - (1 - s^2)^(M-K+1))

theorem gapKernel_continuous (K M : ℕ) : Continuous (gapKernel K M) := by
  unfold gapKernel; fun_prop

theorem gapKernel_deriv {K M : ℕ} (hk : 2 ≤ K) (hm : K ≤ M) (s : ℝ) :
    HasDerivAt (fun s => h K M (1 - s^2)) (gapKernel K M s * s) s := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k+2 := ⟨K-2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = k+2+m := ⟨M-(k+2), by omega⟩
  have hy : HasDerivAt (fun s : ℝ => 1 - s^2) (-(2*s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub 1
  have hd := (((hy.pow (k+1)).const_mul ((k+2+m : ℕ):ℝ)).mul (hy.const_sub 1)).sub
    ((hy.pow (k+2+m)).const_sub 1)
  refine (hd.congr_deriv ?_)
  simp only [gapKernel, Pi.pow_apply, show k+2-2 = k by omega, show k+2+m-(k+2)+1 = m+1 by omega,
    show k+2+m-1 = k+(m+1) by omega, Nat.add_sub_cancel, pow_add, pow_one]
  push_cast
  ring

theorem gapKernel_integral {K M : ℕ} (hk : 2 ≤ K) (hm : K ≤ M) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ s in Ioo 0 r, (Ioo (0:ℝ) 1).indicator (gapKernel K M) s * s) = h K M (1 - r^2) := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => gapKernel_deriv hk hm s)
    (((gapKernel_continuous K M).mul continuous_id).intervalIntegrable 0 r)
  rw [intervalIntegral.integral_of_le hr, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at e
  have h1 : h K M (1 - 0^2) = 0 := by simp [h]
  rw [h1, sub_zero] at e
  refine Eq.trans ?_ e
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  simp only [indicator_of_mem (show s ∈ Ioo (0:ℝ) 1 from ⟨hs.1,hs.2.trans_le hr1⟩)]

/-- The kernel changes sign exactly once on `(0,1)`, from positive to negative. -/
theorem gapKernel_crossing {K M : ℕ} (hk : 2 ≤ K) (hm : 2*K ≤ M) :
    ∃ z ∈ Ioo (0:ℝ) 1, (∀ s ∈ Ioo (0:ℝ) z, 0 < gapKernel K M s) ∧
      ∀ s ∈ Ioo z 1, gapKernel K M s ≤ 0 := by
  let S : ℝ → ℝ := fun s => ∑ i ∈ Finset.range (M-K+1), (1 - s^2)^i
  have fac (s : ℝ) : gapKernel K M s = 2*M*(1 - s^2)^(K-2)*(s^2*(S s - K)) := by
    have e : S s * (1 - (1 - s^2)) = 1 - (1 - s^2)^(M-K+1) := geom_sum_mul_neg _ _
    rw [gapKernel]
    congr 1
    linarith
  have hS0 : (K:ℝ) < S 0 := by
    simp only [S]
    norm_num
    exact_mod_cast (show K < M-K+1 by omega)
  have hS1 : S 1 < K := by
    have : S 1 = 1 := by simp [S, Finset.sum_range_succ']
    rw [this]
    exact_mod_cast (show 1 < K by omega)
  have hc : Continuous S := by unfold S; fun_prop
  obtain ⟨z, hz, hez⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn
    (show (K:ℝ) ∈ Icc (S 1) (S 0) from ⟨hS1.le, hS0.le⟩)
  have hz0 : 0 < z := hz.1.lt_of_ne (by rintro rfl; linarith)
  have hz1 : z < 1 := hz.2.lt_of_ne (by rintro rfl; linarith)
  have mono (u w : ℝ) (hu : 0 < u) (huw : u < w) (hw : w < 1) : S w < S u := by
    have h1 : 1 - w^2 < 1 - u^2 := by nlinarith
    have h0 : 0 ≤ 1 - w^2 := by nlinarith
    apply Finset.sum_lt_sum (fun i _ => pow_le_pow_left₀ h0 h1.le i)
    exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using h1⟩
  have hM : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  refine ⟨z, ⟨hz0, hz1⟩, fun s hs => ?_, fun s hs => ?_⟩
  · have a : 0 < 1 - s^2 := by nlinarith [hs.1, hs.2]
    have b := sub_pos.mpr (hez ▸ mono s z hs.1 hs.2 hz1)
    have c := hs.1
    rw [fac]
    positivity
  · have a : 0 < 1 - s^2 := by nlinarith [hs.1, hs.2]
    have b := (sub_neg.mpr (hez ▸ mono z s hz0 hs.1 hs.2)).le
    rw [fac]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) b)

/-- The weighted kernel integral in closed form. -/
theorem gapKernel_weighted {K M : ℕ} (hk : 2 ≤ K) (hm : K ≤ M) :
    (∫ s in Ioo (0:ℝ) 1, gapKernel K M s * (1 - 3/20*s^2)) =
      M*(β (K-1)*(1 + 3/20/(2*K+1)) - 2*β (M-1)*(1 - 3/20/(2*M+1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k+2 := ⟨K-2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = k+2+m := ⟨M-(k+2), by omega⟩
  have e (s : ℝ) : gapKernel (k+2) (k+2+m) s * (1 - 3/20*s^2) =
      2*(k+2+m)*(-(17/20)*(k+1)*(1-s^2)^k + (7/10*(k+2)+3/20)*(1-s^2)^(k+1)
        + 3/20*(k+2)*(1-s^2)^(k+2) - 17/20*(1-s^2)^(k+1+m) - 3/20*(1-s^2)^(k+1+m+1)) := by
    simp only [gapKernel, show k+2-2 = k by omega, show k+2+m-(k+2)+1 = m+1 by omega, pow_add,
      pow_one]
    push_cast
    ring
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [e]
  have i (n : ℕ) (c : ℝ) : IntervalIntegrable (fun s : ℝ => c*(1-s^2)^n) volume 0 1 :=
    (beta_ii n 0 1).const_mul c
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((((i _ _).add (i _ _)).add (i _ _)).sub (i _ _)) (i _ _),
    intervalIntegral.integral_sub (((i _ _).add (i _ _)).add (i _ _)) (i _ _),
    intervalIntegral.integral_add ((i _ _).add (i _ _)) (i _ _),
    intervalIntegral.integral_add (i _ _) (i _ _)]
  simp only [intervalIntegral.integral_const_mul]
  change 2*(k+2+m)*(-(17/20)*(k+1)*β k + (7/10*(k+2)+3/20)*β (k+1) + 3/20*(k+2)*β (k+2)
    - 17/20*β (k+1+m) - 3/20*β (k+1+m+1)) = _
  have r0 := beta_rec k
  have r1 := beta_succ (k+1)
  have r2 := beta_succ (k+1+m)
  rw [show k+2-1 = k+1 by omega, show k+2+m-1 = k+1+m by omega, r1, r2]
  have r0' : ((k:ℝ)+1)*β k = (2*k+3)/2*β (k+1) := by linarith
  have e2 : -(17/20)*((k:ℝ)+1)*β k = -(17/20)*((2*k+3)/2*β (k+1)) := by rw [← r0']; ring
  rw [e2]
  push_cast
  have h1 : (2*((k:ℝ)+1)+3) ≠ 0 := by positivity
  have h2 : (2*((k:ℝ)+1+m)+3) ≠ 0 := by positivity
  have h3 : (2*((k:ℝ)+2)+1) ≠ 0 := by positivity
  have h4 : (2*((k:ℝ)+2+m)+1) ≠ 0 := by positivity
  field_simp
  ring

/-! ### From the kernel integral to the gain -/

theorem h_zero {K M : ℕ} (hk : 2 ≤ K) (hm : 1 ≤ M) : h K M 0 = -1 := by
  simp [h, zero_pow (by omega : K-1 ≠ 0), zero_pow (by omega : M ≠ 0)]

/-- The saving is positive once a weighted kernel integral pays for the loss on the
stopped set. The weight `w` is any function with `density / w` nonincreasing. -/
theorem weighted_curve_gain {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : μ.map (fun x => -x) = μ)
    (hi : Integrable (fun x : ℝ => |x|) μ) (H : Curve (cf μ)) {K M : ℕ} (hk : 2 ≤ K)
    (hm : 2*K ≤ M) {w : ℝ → ℝ} (hwc : Continuous w) (hw0 : ∀ s, 0 < s → s ≤ 1 → 0 < w s)
    (hw : ∀ x y, 0 < x → x ≤ y → y < 1 →
      density (stopR (cf μ)) y * w x ≤ density (stopR (cf μ)) x * w y) {c : ℝ} (hc : 0 ≤ c)
    (loss : -c*stopMass (cf μ) ≤ ∫ t in stopSet (cf μ), (h K M (cf μ t) + 1)/t^2)
    (hI : c*w 1 < ∫ s in Ioo (0:ℝ) 1, gapKernel K M s * w s) :
    0 < gain μ K M := by
  obtain ⟨z, hz, h₁, h₂⟩ := gapKernel_crossing hk hm
  have C := H.crossing_compare (gapKernel_continuous K M) hwc hw0 hw hz h₁ h₂ hc hI
  have T : Test ((Ioo (0:ℝ) 1).indicator (gapKernel K M)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      (gapKernel_continuous K M).continuousOn
    refine ⟨(gapKernel_continuous K M).measurable.indicator measurableSet_Ioo, max C 0,
      fun s _ => ?_⟩
    by_cases h : s ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem h]; exact le_max_of_le_left (hC _ (Ioo_subset_Icc_self h))
    · rw [indicator_of_notMem h, norm_zero]; exact le_max_right _ _
  obtain ⟨i, e⟩ := layer_fubini H.radius T
  rw [e] at C
  have cost := gain_represents hs hi (by omega : 1 ≤ K) M
  have split : (∫ t in ray, h K M (cf μ t)/t^2) -
      (∫ t in ray, (∫ s in Ioo 0 (stopR (cf μ) t),
        (Ioo (0:ℝ) 1).indicator (gapKernel K M) s * s)/t^2) =
      ∫ t in stopSet (cf μ), (h K M (cf μ t) + 1)/t^2 := by
    rw [← integral_sub cost.integrable i]
    have : (∫ t in stopSet (cf μ), (h K M (cf μ t) + 1)/t^2) =
        ∫ t in ray, (stopSet (cf μ)).indicator (fun t => (h K M (cf μ t) + 1)/t^2) t := by
      rw [integral_indicator (stopSet_measurable _),
        Measure.restrict_restrict (stopSet_measurable _),
        inter_eq_left.mpr (fun t ht => stopSet_pos ht)]
    rw [this]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht : 0 < t := ht
    obtain ⟨a, b⟩ := Curve.stopR_range (φ := cf μ) t
    simp only
    rw [gapKernel_integral hk (by omega) a b]
    by_cases q : t ∈ stopSet (cf μ)
    · rw [indicator_of_mem q, stopR, ite_eq_left q, one_pow, sub_self, h_zero hk (by omega)]
      ring
    · rw [indicator_of_notMem q, stopR, ite_eq_right q, ite_eq_left ht,
        sq_sqrt (H.gap_nonneg t), sub_sub_cancel, sub_self]
  rw [cost.eq] at split
  have : 0 < gain μ K M * scale := by linarith
  exact pos_of_mul_pos_left this scale_pos.le

theorem curve_gain {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : μ.map (fun x => -x) = μ)
    (hi : Integrable (fun x : ℝ => |x|) μ) (H : Curve (cf μ)) {K M : ℕ} (hk : 2 ≤ K)
    (hm : 2*K ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (loss : -c*stopMass (cf μ) ≤ ∫ t in stopSet (cf μ), (h K M (cf μ t) + 1)/t^2)
    (hI : c*(17/20) < M*(β (K-1)*(1 + 3/20/(2*K+1)) - 2*β (M-1)*(1 - 3/20/(2*M+1)))) :
    0 < gain μ K M := by
  rw [← gapKernel_weighted hk (by omega)] at hI
  exact weighted_curve_gain hs hi H hk hm (w := fun s => 1 - 3/20*s^2) (by fun_prop)
    (fun s h0 h1 => by nlinarith) (fun x y => H.density_weight) hc loss
    (by norm_num at hI ⊢; exact hI)

/-- A pointwise bound on the kernel controls the loss. -/
theorem loss_of_pointwise {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : μ.map (fun x => -x) = μ) (hi : Integrable (fun x : ℝ => |x|) μ) (H : Curve (cf μ))
    {K M : ℕ} (hk : 1 ≤ K) {c : ℝ} (hl : ∀ t, -c ≤ h K M (cf μ t) + 1) :
    -c*stopMass (cf μ) ≤ ∫ t in stopSet (cf μ), (h K M (cf μ t) + 1)/t^2 := by
  have sub : stopSet (cf μ) ⊆ ray := fun t ht => stopSet_pos ht
  have j := H.stopMass_integrable
  have i : IntegrableOn (fun t => (h K M (cf μ t) + 1)/t^2) (stopSet (cf μ)) := by
    simp only [add_div]
    exact ((gain_represents hs hi hk M).integrable.mono_set sub).add j
  rw [stopMass, ← integral_const_mul]
  apply setIntegral_mono_on (j.const_mul (-c)) i (stopSet_measurable _)
  intro t _
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (hl t) (sq_nonneg _)

theorem h_nonneg_branch (K M : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 ≤ h K M y + 1 := by
  have : 0 ≤ 1 - y := by linarith
  have : 0 ≤ (M:ℝ)*y^(K-1)*(1-y) + y^M := by positivity
  unfold h
  linarith

/-- The pointwise loss at floor `-κ`. -/
theorem h_floor (K M : ℕ) {y κ : ℝ} (hκ : 0 ≤ κ) (h0 : -κ ≤ y) (h1 : y ≤ 1) :
    -(M*(1+κ)*κ^(K-1) + κ^M) ≤ h K M y + 1 := by
  rcases le_total 0 y with q|q
  · exact le_trans (neg_nonpos.mpr (by positivity)) (h_nonneg_branch K M q h1)
  have hpow (j : ℕ) : |y^j| ≤ κ^j := by
    rw [abs_pow, abs_of_nonpos q]
    exact pow_le_pow_left₀ (by linarith) (by linarith) j
  have hprod : |(M:ℝ)*y^(K-1)*(1-y)| ≤ M*κ^(K-1)*(1+κ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by linarith : 0 ≤ 1-y)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hpow _) (by positivity)) (by linarith)
      (by linarith) (by positivity)
  unfold h
  linarith only [(abs_le.mp hprod).1, (abs_le.mp (hpow M)).1]

/-! ### Rational comparison of the Wallis integrals -/

/-- The clearing term is below the bilateral term, with an explicit margin. -/
theorem beta_compare {K : ℕ} (hk : 3 ≤ K) :
    β (K-1)*(3/20/(2*K+1) + 3/20/(8*K-1) - 1/20/(K-3/10)) ≤
      β (K-1)*(1 + 3/20/(2*K+1)) -
        2*β (4*K-1-1)*(1 - 3/20/(2*((4*K-1:ℕ):ℝ)+1)) := by
  have hK : (3:ℝ) ≤ K := by exact_mod_cast hk
  have c1 : ((K-1:ℕ):ℝ) = K-1 := by rw [Nat.cast_sub (by omega)]; simp
  have c2 : ((4*K-1-1:ℕ):ℝ) = 4*K-2 := by
    rw [show 4*K-1-1 = 4*K-2 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have c3 : ((4*K-1:ℕ):ℝ) = 4*K-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have A := beta_sq_antitone (show K-1 ≤ 4*K-1-1 by omega)
  simp only [c1, c2] at A
  have b1 := beta_pos (K-1)
  have b2 := beta_pos (4*K-1-1)
  generalize β (K-1) = x at *
  generalize β (4*K-1-1) = y at *
  have d : (0:ℝ) < K - 3/10 := by linarith
  set θ : ℝ := 1/20/(K-3/10) with hθ
  have t0 : 0 < θ := by positivity
  have hd : θ*(K-3/10) = 1/20 := by rw [hθ, div_mul_cancel₀ _ d.ne']
  have key : 2*y ≤ x*(1+θ) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have : (K-1/5)*x^2 ≤ (K-3/10)*(x*(1+θ))^2 := by
      have : (K-3/10)*(x*(1+θ))^2 = x^2*((K-3/10) + 2*(θ*(K-3/10)) + θ*(θ*(K-3/10))) := by ring
      rw [this, hd]
      nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) t0.le]
    have h2 : (K-3/10)*(2*y)^2 ≤ (K-3/10)*(x*(1+θ))^2 := by linarith
    exact le_of_mul_le_mul_left h2 d
  have e : 2*((4*K-1:ℕ):ℝ)+1 = 8*K-1 := by rw [c3]; ring
  rw [e]
  have p : (0:ℝ) < 8*K-1 := by linarith
  set σ : ℝ := 3/20/(8*K-1) with hσ
  have s0 : 0 < σ := by positivity
  have s1 : σ ≤ 1 := by rw [hσ, div_le_one p]; linarith
  have := mul_le_mul_of_nonneg_right key (sub_nonneg.mpr s1)
  nlinarith [mul_pos b1 (mul_pos t0 s0)]

theorem margin_pos {K : ℝ} (hk : 3 ≤ K) :
    0 < 3/20/(2*K+1) + 3/20/(8*K-1) - 1/20/(K-3/10) := by
  have a : 0 < 2*K+1 := by linarith
  have b : 0 < 8*K-1 := by linarith
  have c : 0 < K-3/10 := by linarith
  rw [div_add_div _ _ a.ne' b.ne', div_sub_div _ _ (by positivity) c.ne']
  apply div_pos _ (by positivity)
  nlinarith

theorem margin_large {K : ℝ} (hk : 5 ≤ K) :
    3/100/K ≤ 3/20/(2*K+1) + 3/20/(8*K-1) - 1/20/(K-3/10) := by
  have a : 0 < 2*K+1 := by linarith
  have b : 0 < 8*K-1 := by linarith
  have c : 0 < K-3/10 := by linarith
  have d : 0 < K := by linarith
  rw [div_add_div _ _ a.ne' b.ne', div_sub_div _ _ (by positivity) c.ne',
    div_le_div_iff₀ d (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)) (sub_nonneg.mpr hk)]

/-- The tail loss decays geometrically and is below the margin from five classes on. -/
theorem tail_small {K : ℕ} (hk : 5 ≤ K) :
    207/200*(K:ℝ)*(1087/5000)^(K-1) < 3/100*β (K-1) := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n+5 := ⟨K-5, by omega⟩
  rw [show n+5-1 = n+4 by omega]
  induction n with
  | zero =>
    simp only [beta_succ, beta_zero, Nat.zero_add, show (4:ℕ) = 0+1+1+1+1 by rfl]
    norm_num
  | succ n ih =>
    have ih := ih (by omega)
    rw [show n+1+4 = n+4+1 by omega, beta_succ, pow_succ]
    push_cast at ih ⊢
    have b := beta_pos (n+4)
    have p : (0:ℝ) < (1087/5000)^(n+4) := by positivity
    have q : (9/10:ℝ) ≤ 2*((n:ℝ)+4+1)/(2*(n+4)+3) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have r : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have s := mul_le_mul_of_nonneg_right q b.le
    nlinarith [mul_nonneg r p.le]

/-! ### Three classes and more -/

/-- For odd class counts the oscillating tail costs nothing. -/
theorem odd_curve_gain {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : μ.map (fun x => -x) = μ)
    (hi : Integrable (fun x : ℝ => |x|) μ) (H : Curve (cf μ)) {K : ℕ} (hk : 3 ≤ K)
    (ho : Odd K) : 0 < gain μ K (4*K-1) := by
  refine curve_gain hs hi H (by omega) (by omega) le_rfl
    (loss_of_pointwise hs hi H (by omega) fun t => ?_) ?_
  · rcases le_total 0 (cf μ t) with q|q
    · simpa using h_nonneg_branch K (4*K-1) q (cf_range t).2
    · linarith [(negative_removal hk ho (cf_range (μ := μ) t).1 q).1]
  · have hK : (3:ℝ) ≤ K := by exact_mod_cast hk
    have hM : (0:ℝ) < ((4*K-1:ℕ):ℝ) := by exact_mod_cast (show 0 < 4*K-1 by omega)
    rw [zero_mul]
    exact mul_pos hM ((mul_pos (beta_pos _) (margin_pos hK)).trans_le (beta_compare hk))

/-- From five classes on, the floor `-0.2174` makes the tail negligible for both parities. -/
theorem large_curve_gain {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : μ.map (fun x => -x) = μ) (hi : Integrable (fun x : ℝ => |x|) μ) (H : Curve (cf μ))
    (floor : ∀ t, -(1087/5000) ≤ cf μ t) {K : ℕ} (hk : 5 ≤ K) : 0 < gain μ K (4*K-1) := by
  refine curve_gain hs hi H (by omega) (by omega) (by positivity)
    (loss_of_pointwise hs hi H (by omega) fun t =>
      h_floor K (4*K-1) (by norm_num : (0:ℝ) ≤ 1087/5000) (floor t) (cf_range t).2) ?_
  have hK : (5:ℝ) ≤ K := by exact_mod_cast hk
  have hM : (19:ℝ) ≤ ((4*K-1:ℕ):ℝ) := by exact_mod_cast (show 19 ≤ 4*K-1 by omega)
  have b := beta_pos (K-1)
  have T := tail_small hk
  have B := (mul_le_mul_of_nonneg_left (margin_large hK) b.le).trans (beta_compare (by omega))
  set q : ℝ := (1087/5000)^(K-1) with hq
  have q0 : 0 < q := by positivity
  have q1 : (1087/5000:ℝ)^(4*K-1) ≤ q/1000 := by
    have : (1087/5000:ℝ)^(4*K-1) = q*(1087/5000)^(3*K) := by
      rw [hq, ← pow_add]; congr 1; omega
    have r : (1087/5000:ℝ)^(3*K) ≤ 1/1000 := by
      calc (1087/5000:ℝ)^(3*K) ≤ (1087/5000)^5 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ _ := by norm_num
    rw [this]
    linarith [mul_le_mul_of_nonneg_left r q0.le]
  have T' : 207/200*q < β (K-1)*(3/100/K) := by
    have : β (K-1)*(3/100/K) = 3/100*β (K-1)/K := by ring
    rw [this, lt_div_iff₀ (by linarith)]
    linarith
  calc _ ≤ ((4*K-1:ℕ):ℝ)*(207/200*q) := by nlinarith [mul_le_mul_of_nonneg_right hM q0.le]
    _ < _ := mul_lt_mul_of_pos_left (T'.trans_le B) (by linarith)

end DuffieZhu
