module
public import DuffieZhu.UnconditionalCerts
public import Mathlib.Analysis.Convex.Integral

@[expose] public noncomputable section

/-! ## The oscillating tail beyond the first zero

For four classes the pointwise loss is too crude. Jensen's inequality and Fubini reduce the
loss of a mixture to a one-variable tail integral for sinc. -/

namespace DuffieZhu
open Real MeasureTheory Set

theorem pow_tail {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => 1/x^n) (Ioi c) ∧
      ∫ x in Ioi c, 1/x^n = 1/((n-1)*c^(n-1)) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have e : EqOn (fun x : ℝ => x^(-(n:ℝ))) (fun x => 1/x^n) (Ioi c) := fun x hx => by
    simp [Real.rpow_neg (hc.trans hx).le]
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by linarith) hc).congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt (by linarith) hc]
  have h1 : -(n:ℝ)+1 = -((n-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h1, Real.rpow_neg hc.le, Real.rpow_natCast, Nat.cast_sub (by omega)]
  have : (n:ℝ)-1 ≠ 0 := by linarith
  push_cast
  field_simp

/-- The stopped set is empty or a closed half-line starting at the first zero. -/
theorem Curve.stopSet_eq {φ : ℝ → ℝ} (H : Curve φ) :
    stopSet φ = ∅ ∨ ∃ T > 0, stopSet φ = Ici T := by
  rcases (stopSet φ).eq_empty_or_nonempty with h|⟨t₀, s₀, a, b, c⟩
  · exact .inl h
  right
  obtain ⟨δ, hδ, hsub⟩ := H.stopSet_away
  let Z : Set ℝ := {s | δ ≤ s ∧ φ s ≤ 0}
  have hZ : IsClosed Z := (isClosed_le continuous_const continuous_id).inter
    (isClosed_le H.cont continuous_const)
  have hbdd : BddBelow Z := ⟨δ, fun s hs => hs.1⟩
  have hmem : sInf Z ∈ Z := hZ.csInf_mem ⟨s₀, hsub ⟨s₀, a, le_rfl, c⟩, c⟩ hbdd
  have hT : 0 < sInf Z := hδ.trans_le hmem.1
  refine ⟨sInf Z, hT, Subset.antisymm ?_ fun t ht => ⟨sInf Z, hT, ht, hmem.2⟩⟩
  rintro t ⟨s, h0, h1, h2⟩
  exact (csInf_le hbdd ⟨hsub ⟨s, h0, le_rfl, h2⟩, h2⟩).trans h1

/-- Tail loss for a mixture from a scale-free bound on one component. -/
theorem tail_loss {ν : Measure ℝ} [IsProbabilityMeasure ν] (hn : ∀ᵐ y ∂ν, 0 ≤ y)
    {φ Φ g : ℝ → ℝ} (H : Curve φ) (hg : Measurable g) {C k : ℝ} (hC : ∀ x, |g x| ≤ C)
    (hk : 0 ≤ k) (h0 : 0 ≤ g 0) (hz : ∀ z > 0, -k ≤ z * ∫ x in Ioi z, g x/x^2)
    (hJ : ∀ t, ∫ y, g (t*y) ∂ν ≤ Φ t)
    (hi : IntegrableOn (fun t => Φ t/t^2) (stopSet φ)) :
    -k*stopMass φ ≤ ∫ t in stopSet φ, Φ t/t^2 := by
  rcases H.stopSet_eq with h|⟨T, hT, h⟩
  · simp [stopMass, h]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hm := pow_tail (n := 2) le_rfl hT
  have i2 : IntegrableOn (fun t : ℝ => 1/t^2) (Ici T) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hm.1
  have em : stopMass φ = 1/T := by
    rw [stopMass, h, integral_Ici_eq_integral_Ioi, hm.2]; norm_num
  rw [h] at hi ⊢
  rw [em]
  let F : ℝ → ℝ → ℝ := fun t y => g (t*y)/t^2
  have hF : Measurable (Function.uncurry F) := by unfold F; fun_prop
  have I : Integrable (Function.uncurry F) ((volume.restrict (Ici T)).prod ν) := by
    refine Integrable.mono' ((i2.const_mul C).mul_prod (integrable_const (1:ℝ)))
      hF.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    change ‖g (p.1*p.2)/p.1^2‖ ≤ C*(1/p.1^2)*1
    rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sq_nonneg p.1), mul_one, mul_one_div]
    exact div_le_div_of_nonneg_right (hC _) (sq_nonneg _)
  have low : (∫ t in Ici T, ∫ y, F t y ∂ν) ≤ ∫ t in Ici T, Φ t/t^2 := by
    refine integral_mono I.integral_prod_left hi fun t => ?_
    change ∫ y, g (t*y)/t^2 ∂ν ≤ _
    rw [integral_div]
    exact div_le_div_of_nonneg_right (hJ t) (sq_nonneg _)
  refine le_trans ?_ low
  rw [integral_integral_swap I]
  have comp : ∀ᵐ y ∂ν, -k*(1/T) ≤ ∫ t in Ici T, F t y := by
    filter_upwards [hn] with y hy
    rw [integral_Ici_eq_integral_Ioi]
    rcases hy.eq_or_lt with rfl|hy
    · refine le_trans ?_ (setIntegral_nonneg measurableSet_Ioi fun t _ => ?_)
      · have : 0 ≤ k*(1/T) := by positivity
        linarith
      · change 0 ≤ g (t*0)/t^2
        rw [mul_zero]; positivity
    · have e : (∫ t in Ioi T, F t y) = y * ∫ x in Ioi (T*y), g x/x^2 := by
        have h := integral_comp_mul_right_Ioi (fun x => g x/x^2) T hy
        rw [smul_eq_mul] at h
        have e' : (fun t => F t y) = fun t => y^2*(g (t*y)/(t*y)^2) := by
          funext t
          change g (t*y)/t^2 = _
          rw [mul_pow, ← mul_div_assoc, mul_comm (t^2), mul_div_mul_left _ _ (by positivity)]
        rw [e', integral_const_mul, h]
        field_simp
      rw [e]
      have := hz (T*y) (by positivity)
      have q : y * ∫ x in Ioi (T*y), g x/x^2 = (T*y * ∫ x in Ioi (T*y), g x/x^2)/T := by
        field_simp
      rw [q, le_div_iff₀ hT]
      calc -k*(1/T)*T = -k := by field_simp
        _ ≤ _ := this
  have := integral_mono_ae (integrable_const _) I.integral_prod_right comp
  simpa using this

/-! ### Four classes -/

/-- The negative part of sinc. -/
def sincNeg (x : ℝ) : ℝ := max (-sinc x) 0

theorem sincNeg_nonneg (x : ℝ) : 0 ≤ sincNeg x := le_max_right _ _

theorem sincNeg_le (x : ℝ) : sincNeg x ≤ 1087/5000 :=
  max_le (by linarith [sinc_floor x]) (by norm_num)

theorem sincNeg_le_inv {x : ℝ} (hx : 0 < x) : sincNeg x ≤ 1/x := by
  refine max_le ?_ (by positivity)
  rw [sinc_of_ne_zero hx.ne', ← neg_div]
  exact div_le_div_of_nonneg_right (by linarith [neg_one_le_sin x]) hx.le

theorem sincNeg_zero {x : ℝ} (hx : 0 < x) (h : x ≤ π) : sincNeg x = 0 := by
  refine max_eq_right (neg_nonpos.mpr ?_)
  rw [sinc_of_ne_zero hx.ne']
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.le h) hx.le

theorem sincNeg_continuous : Continuous sincNeg := continuous_sinc.neg.max continuous_const

/-- Scale-free bound for the cubed negative part. -/
theorem sincNeg_cube_tail {z : ℝ} (hz : 0 < z) :
    z * ∫ x in Ioi z, sincNeg x^3/x^2 ≤ 503/100000 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have ii {c : ℝ} (hc : 0 < c) : IntegrableOn (fun x => sincNeg x^3/x^2) (Ioi c) := by
    refine Integrable.mono' ((pow_tail (n := 2) le_rfl hc).1.const_mul ((1087/5000)^3))
      ((sincNeg_continuous.measurable.pow_const 3).div
        (measurable_id.pow_const 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have := sincNeg_nonneg x
    rw [norm_eq_abs, abs_of_nonneg (by positivity), mul_one_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ this (sincNeg_le x) 3) (sq_nonneg _)
  -- a two-piece envelope, constant before `b` and `1/x³` after it
  have env {c b : ℝ} (hc : 0 < c) (hcb : c ≤ b) :
      ∫ x in Ioi c, sincNeg x^3/x^2 ≤ (1087/5000)^3*(1/c - 1/b) + 1/(4*b^4) := by
    have hb : 0 < b := hc.trans_le hcb
    have t2c := pow_tail (n := 2) le_rfl hc
    have t2b := pow_tail (n := 2) le_rfl hb
    have t5 := pow_tail (n := 5) (by norm_num) hb
    have mid : ∫ x in Ioc c b, (1:ℝ)/x^2 = 1/c - 1/b := by
      have := setIntegral_union (Ioc_disjoint_Ioi_same (a := c) (b := b)) measurableSet_Ioi
        (t2c.1.mono_set Ioc_subset_Ioi_self) t2b.1
      rw [Ioc_union_Ioi_eq_Ioi hcb, t2c.2, t2b.2] at this
      norm_num at this ⊢
      linarith
    rw [← Ioc_union_Ioi_eq_Ioi hcb, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((ii hc).mono_set Ioc_subset_Ioi_self) (ii hb), ← mid, ← integral_const_mul]
    refine add_le_add ?_ ?_
    · refine setIntegral_mono_on ((ii hc).mono_set Ioc_subset_Ioi_self)
        ((t2c.1.mono_set Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc fun x _ => ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sincNeg_nonneg x) (sincNeg_le x) 3)
        (sq_nonneg _)
    · have : (1:ℝ)/(4*b^4) = ∫ x in Ioi b, 1/x^5 := by rw [t5.2]; norm_num
      rw [this]
      refine setIntegral_mono_on (ii hb) t5.1 measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hb.trans hx
      calc sincNeg x^3/x^2 ≤ (1/x)^3/x^2 := div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (sincNeg_nonneg x) (sincNeg_le_inv hx0) 3) (sq_nonneg _)
        _ = 1/x^5 := by field_simp
  have mid {c : ℝ} (h1 : 3.1415 ≤ c) (h2 : c ≤ 4.6) :
      ∫ x in Ioi c, sincNeg x^3/x^2 ≤ (1087/5000)^3/c - 0.00167 := by
    refine (env (by linarith) h2).trans ?_
    rw [mul_sub, mul_one_div]
    norm_num
    linarith
  have neg0 (x : ℝ) : 0 ≤ sincNeg x^3/x^2 :=
    div_nonneg (pow_nonneg (sincNeg_nonneg x) 3) (sq_nonneg _)
  rcases le_total z π with h|h
  · have e : ∫ x in Ioi z, sincNeg x^3/x^2 = ∫ x in Ioi π, sincNeg x^3/x^2 := by
      rw [← Ioc_union_Ioi_eq_Ioi h, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((ii hz).mono_set Ioc_subset_Ioi_self) (ii pi_pos)]
      rw [setIntegral_congr_fun (g := fun _ => (0:ℝ)) measurableSet_Ioc fun x hx => by
        simp only [sincNeg_zero (hz.trans hx.1) hx.2]; norm_num]
      simp
    have M := mid p1.le (by linarith)
    have N : 0 ≤ ∫ x in Ioi π, sincNeg x^3/x^2 := integral_nonneg neg0
    rw [e]
    calc _ ≤ π * ∫ x in Ioi π, sincNeg x^3/x^2 := mul_le_mul_of_nonneg_right h N
      _ ≤ π * ((1087/5000)^3/π - 0.00167) := mul_le_mul_of_nonneg_left M pi_pos.le
      _ = (1087/5000)^3 - 0.00167*π := by field_simp
      _ ≤ _ := by norm_num at p1 ⊢; linarith
  · rcases le_total z 4.6 with h6|h6
    · calc _ ≤ z * ((1087/5000)^3/z - 0.00167) :=
            mul_le_mul_of_nonneg_left (mid (by linarith) h6) hz.le
        _ = (1087/5000)^3 - 0.00167*z := by field_simp
        _ ≤ _ := by norm_num at p1 ⊢; linarith
    · have E := env hz le_rfl
      rw [sub_self, mul_zero, zero_add] at E
      calc _ ≤ z * (1/(4*z^4)) := mul_le_mul_of_nonneg_left E hz.le
        _ = 1/(4*z^3) := by field_simp
        _ ≤ 1/(4*4.6^3) := by gcongr
        _ ≤ _ := by norm_num

theorem four_unimodal_gain {ν : Measure ℝ} (hν : IsMixing ν) :
    0 < gain (unimodalLaw ν) 4 (4*4-1) := by
  have S := unimodal_isSymLaw hν
  have := S.prob
  have := hν.prob
  have H := unimodal_curve hν
  set φ := cf (unimodalLaw ν) with hφ
  have fl (t : ℝ) : -(1087/5000) ≤ φ t := by
    have := unimodal_cf_floor hν t; norm_num at this ⊢; exact this
  refine curve_gain (K := 4) (M := 4*4-1) S.symm S.integrable H (by norm_num) (by norm_num)
    (c := 18.27*(503/100000)) (by norm_num) ?_ ?_
  · have hcube : ConvexOn ℝ univ fun y : ℝ => max (-y) 0^3 := by
      refine ConvexOn.pow ?_ (fun y _ => le_max_right _ _) 3
      exact ((concaveOn_id convex_univ).neg).sup (convexOn_const 0 convex_univ)
    refine tail_loss hν.nonneg H (g := fun x => -(18.27*sincNeg x^3)) (C := 18.27)
      ((sincNeg_continuous.pow 3).const_mul _).neg.measurable (fun x => ?_) (by norm_num) ?_
      (fun z hz => ?_) (fun t => ?_) ?_
    · have a := sincNeg_nonneg x
      have b := pow_le_one₀ (n := 3) a ((sincNeg_le x).trans (by norm_num))
      rw [abs_neg, abs_of_nonneg (by positivity)]
      linarith
    · simp [sincNeg]
    · have e : (fun x => -(18.27*sincNeg x^3)/x^2) = fun x => -18.27*(sincNeg x^3/x^2) := by
        funext x; ring
      rw [e, integral_const_mul]
      nlinarith [sincNeg_cube_tail hz]
    · -- Jensen for the convex function `y ↦ (max (-y) 0)³`
      have J := hcube.map_integral_le (μ := ν) (f := fun y => sinc (t*y))
        (by fun_prop) isClosed_univ (by simp) (sinc_mix_integrable t) (by
          refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun y => ?_)
          · exact (((continuous_sinc.comp (continuous_const.mul continuous_id)).neg.max
              continuous_const).pow 3).aestronglyMeasurable
          · have a := sincNeg_nonneg (t*y)
            change ‖sincNeg (t*y)^3‖ ≤ 1
            rw [norm_eq_abs, abs_of_nonneg (by positivity)]
            exact pow_le_one₀ a ((sincNeg_le _).trans (by norm_num)))
      rw [← unimodal_cf hν] at J
      change max (-φ t) 0^3 ≤ ∫ y, sincNeg (t*y)^3 ∂ν at J
      rw [integral_neg, integral_const_mul]
      refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left J (by norm_num))) ?_
      have r := fl t
      have r1 := H.le_one t
      change _ ≤ h 4 (4*4-1) (φ t) + 1
      rcases le_total 0 (φ t) with q|q
      · rw [max_eq_right (by linarith)]
        simpa using h_nonneg_branch 4 (4*4-1) q r1
      · rw [max_eq_left (by linarith)]
        generalize φ t = y at *
        obtain ⟨u, rfl⟩ : ∃ u, y = -u := ⟨-y, by ring⟩
        have u0 : 0 ≤ u := by linarith
        have u1 : u ≤ 1087/5000 := by linarith
        have u12 : u^12 ≤ 1/1000 := (pow_le_pow_left₀ u0 u1 12).trans (by norm_num)
        have u3 : 0 ≤ u^3 := by positivity
        have e : h 4 (4*4-1) (-u) + 1 = -(u^3*(15*(1+u) + u^12)) := by
          simp only [h]; norm_num; ring
        rw [e, neg_neg, mul_comm]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) u3)
    · simp only [add_div]
      exact ((gain_represents S.symm S.integrable (by norm_num) _).integrable.mono_set
        fun t ht => stopSet_pos ht).add H.stopMass_integrable
  · norm_num [beta_succ, beta_zero]

/-- **Sufficiency for three or more classes.** Clearing one of `K ≥ 3` classes with
`M ≥ 4K-1` other dealers strictly reduces expected exposure for every nondegenerate
symmetric unimodal law with finite mean. There are no further hypotheses. -/
theorem unimodal_clearing {μ : Measure ℝ} (hμ : IsUnimodalLaw μ) {K M : ℕ} (hk : 3 ≤ K)
    (hm : 4*K-1 ≤ M) : 0 < gain μ K M := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  have S := unimodal_isSymLaw hν
  have := S.prob
  have H := unimodal_curve hν
  refine gain_pos_mono S.symm S.integrable (by omega) hm ?_
  rcases (show K = 3 ∨ K = 4 ∨ 5 ≤ K by omega) with rfl|rfl|h
  · exact odd_curve_gain S.symm S.integrable H le_rfl (by decide)
  · exact four_unimodal_gain hν
  · exact large_curve_gain S.symm S.integrable H (fun t => by
      have := unimodal_cf_floor hν t; norm_num at this ⊢; exact this) h

end DuffieZhu
