module
public import DuffieZhu.RademacherAndEven
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public noncomputable section

/-! ## Capped angles and the negative branch -/

namespace DuffieZhu
open Real MeasureTheory Set Filter

theorem tangent_two (y z : ℝ) :
    (2*y^2-1) - (2*z^2-1) - 4*z*(y-z) = 2*(y-z)^2 ∧ 0 ≤ 2*(y-z)^2 :=
  ⟨by ring, by positivity⟩

theorem tangent_three {y z : ℝ} (hy : -1 ≤ y) (hz : √3/2 ≤ z) :
    (4*y^3-3*y) - (4*z^3-3*z) - (12*z^2-3)*(y-z) = 4*(y-z)^2*(y+2*z) ∧
    0 ≤ 4*(y-z)^2*(y+2*z) := by
  refine ⟨by ring, mul_nonneg (by positivity) ?_⟩
  linarith [sqrt_le_sqrt (show (1:ℝ) ≤ 3 by norm_num), sqrt_one]

theorem phi_range (X : SymLaw) (t : ℝ) : -1 ≤ phi X t ∧ phi X t ≤ 1 := by
  constructor
  · simpa [phi] using X.mono (f := fun _ => -1) (fun x => neg_one_le_cos (t*x))
  · simpa [phi] using X.mono (g := fun _ => 1) (fun x => cos_le_one (t*x))

theorem phi_tangent (X : SymLaw) (t k d : ℝ)
    (ht : ∀ x, cos (k*arccos (phi X t)) + d*(cos x - phi X t) ≤ cos (k*x)) :
    cos (k*arccos (phi X t)) ≤ phi X (k*t) := by
  have H := X.mono (fun x => ht (t*x))
  rw [X.add, X.const, X.mul, X.sub, X.const] at H
  simpa only [← mul_assoc, phi, sub_self, mul_zero, add_zero] using H

theorem angle (X : SymLaw) (t k : ℝ) (hk : k = 2 ∨ k = 3) :
    theta X (k*t) ≤ k * theta X t := by
  have hp : 0 < k := by rcases hk with rfl|rfl <;> norm_num
  by_cases H : π/2 ≤ k * theta X t
  · exact (min_le_right _ _).trans H
  have A : arccos (phi X t) ≤ π/2 := by
    by_contra! h
    rw [theta, min_eq_right h.le] at H
    rcases hk with rfl|rfl <;> linarith [pi_pos]
  rw [theta, min_eq_left A] at H
  rw [theta, theta, min_eq_left A]
  have E := cos_arccos (phi_range X t).1 (phi_range X t).2
  have F : cos (k*arccos (phi X t)) ≤ phi X (k*t) := by
    rcases hk with rfl|rfl
    · apply phi_tangent X t 2 (4*phi X t)
      intro x
      rw [cos_two_mul, E, cos_two_mul]
      obtain ⟨e,h⟩ := tangent_two (cos x) (phi X t)
      linarith
    · have hz : √3/2 ≤ phi X t := by
        rw [← cos_pi_div_six, ← E]
        exact cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_pos]) (by linarith)
      apply phi_tangent X t 3 (12*(phi X t)^2-3)
      intro x
      rw [cos_three_mul, E, cos_three_mul]
      obtain ⟨e,h⟩ := tangent_three (neg_one_le_cos x) hz
      linarith
  refine (min_le_left _ _).trans ((arccos_le_arccos F).trans ?_)
  rw [arccos_cos (mul_nonneg hp.le (arccos_nonneg _)) (by linarith [pi_pos])]

theorem negative_removal {K : ℕ} (hk : 3 ≤ K) (ho : Odd K)
    {y : ℝ} (hy : -1 ≤ y) (hy' : y ≤ 0) :
    -1 ≤ h K (4*K-1) y ∧ h K (4*K-1) 0 = -1 := by
  have hl : 0 ≤ -y := by linarith
  have he : Even (K-1) := by obtain ⟨j,rfl⟩ := ho; exact ⟨j, by omega⟩
  have hm : Odd (4*K-1) := ⟨2*K-1, by omega⟩
  have hw : y^(K-1) = (-y)^(K-1) := (he.neg_pow y).symm
  have ht : y^(4*K-1) = -(-y)^(4*K-1) := by rw [hm.neg_pow, neg_neg]
  have hp := pow_le_pow_of_le_one hl (by linarith : -y ≤ 1) (by omega : K-1 ≤ 4*K-1)
  constructor
  · rw [h, hw, ht]
    have h1 : (1:ℝ) ≤ ↑(4*K-1) := by exact_mod_cast (show 1 ≤ 4*K-1 by omega)
    have : (-y)^(K-1) ≤ (↑(4*K-1):ℝ) * (-y)^(K-1) * (1-y) := by
      exact (le_mul_of_one_le_left (by positivity) h1).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    linarith
  · simp [h, zero_pow (by omega : K-1 ≠ 0), zero_pow (by omega : 4*K-1 ≠ 0)]

theorem truncation {x y B₁ B₂ : ℝ} (hxy : y ≤ x) (hB : B₁ ≤ B₂) :
    min x B₁ - min y B₁ ≤ min x B₂ - min y B₂ := by
  simp only [min_def]
  split_ifs <;> linarith

/-- Rational consequences of the corrected outward estimates in the audit. -/
theorem asymptotic_margins {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/101) :
    0.0329034*x < x*(0.07025 - 3.772*x) ∧
    0.176098 < 0.2813 - 2.166*x - 3.772*x^2 - 2*(0.03902+0.270*x) := by
  constructor
  · nlinarith [mul_pos hx (show 0 < 0.07025 - 3.772*x - 0.0329034 by linarith)]
  · nlinarith [pow_le_pow_left₀ hx.le hx' 2]

theorem uniform_margin :
    (0.0315:ℝ) + 0.0114 + 0.0006 - 0.0554 < 0 := by norm_num

/-! ## Small divisors -/

theorem power_separation {m : ℕ} (hm : 1 ≤ m) (n : ℤ) :
    1 ≤ |(3:ℝ)^m - (2:ℝ)^n| := by
  have h3 : (3:ℝ) ≤ 3^m := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hm
  cases n with
  | negSucc k =>
    rw [zpow_negSucc]
    have := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k+1))
    exact le_trans (by linarith) (le_abs_self _)
  | ofNat k =>
    change 1 ≤ |(3:ℝ)^m - (2:ℝ)^(k:ℤ)|
    rw [zpow_natCast]
    have hne : (3:ℕ)^m ≠ 2^k := by
      by_cases h : k = 0
      · subst k
        have := pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) hm
        norm_num at *
        omega
      intro e
      have ho : Odd ((3:ℕ)^m) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
      rw [e] at ho
      exact Nat.not_even_iff_odd.mpr ho ((show Even (2:ℕ) from ⟨1,rfl⟩).pow_of_ne_zero h)
    rcases lt_or_gt_of_ne hne with h|h
    · have H : (3:ℝ)^m+1 ≤ 2^k := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have H : (2:ℝ)^k+1 ≤ 3^m := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)

theorem log_gap {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (h : 1 ≤ |a-b|) :
    a⁻¹ * log 2 ≤ |log a - log b| := by
  have ha' : 0 < a := by linarith
  have chord : a⁻¹ * log 2 ≤ log (1+a⁻¹) := by
    have H := strictConcaveOn_log_Ioi.concaveOn.2
      (show (2:ℝ) ∈ Ioi 0 by norm_num) (show (1:ℝ) ∈ Ioi 0 by norm_num)
      (inv_nonneg.mpr ha'.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ ha))
      (show a⁻¹ + (1-a⁻¹) = 1 by ring)
    simp only [smul_eq_mul, log_one, mul_zero, add_zero] at H
    convert H using 2
    ring
  apply chord.trans
  rcases le_total a b with hab|hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
    have H : 1+a⁻¹ ≤ b/a := by field_simp; linarith
    have L := log_le_log (by positivity) H
    rw [Real.log_div hb.ne' ha'.ne'] at L
    exact L.trans (by rw [← neg_sub]; exact neg_le_abs _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
    have H : 1+a⁻¹ ≤ a/b := by
      rw [le_div_iff₀ hb, add_mul, one_mul]
      linarith [inv_mul_le_one_of_le₀ hab ha'.le]
    have L := log_le_log (by positivity) H
    rw [Real.log_div ha'.ne' hb.ne'] at L
    exact L.trans (le_abs_self _)

theorem log_separation {m : ℕ} (hm : 1 ≤ m) (n : ℤ) :
    ((3:ℝ)^m)⁻¹ ≤ |m * logb 2 3 - n| := by
  have H := log_gap (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)) (by positivity)
    (power_separation hm n)
  rw [log_pow, log_zpow] at H
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  apply (mul_le_mul_iff_left₀ hl).mp
  rw [show |(m:ℝ)*logb 2 3-n| * log 2 = |(m:ℝ)*log 3-n*log 2| by
    rw [← abs_of_pos hl, ← abs_mul, abs_of_pos hl, logb]; field_simp]
  exact H

theorem integer_distance {m : ℕ} (hm : 1 ≤ m) :
    ((3:ℝ)^m)⁻¹ ≤ Metric.infDist (m * logb 2 3) (Set.range fun n : ℤ => (n : ℝ)) := by
  apply (Metric.le_infDist (Set.range_nonempty _)).mpr
  rintro _ ⟨n,rfl⟩
  rw [Real.dist_eq]
  exact log_separation hm n

theorem sine_separation {m : ℕ} (hm : 1 ≤ m) :
    4*((3:ℝ)^m)⁻¹ ≤ 2*|sin (π*m*logb 2 3)| := by
  let x := m * logb 2 3
  let n := round x
  have H : |π*(x-n)| ≤ π/2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round x) pi_pos.le]
  have E := mul_abs_le_abs_sin H
  rw [abs_mul, abs_of_pos pi_pos, mul_sub, mul_comm π (n:ℝ), sin_sub_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      ← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at E
  rw [mul_assoc π]
  change _ ≤ 2*|sin (π*x)|
  have L : ((3:ℝ)^m)⁻¹ ≤ |x-n| := log_separation hm n
  linarith

/-! ## Comparison at a single change of sign -/

def firstIntegral (D : ℝ → ℝ) := ∫ u in Ioi (0:ℝ), D u * u
def tailIntegral (D : ℝ → ℝ) := ∫ u in Ioi (2:ℝ), |D u| * u

/-- D denotes H'. Compare to the ratio at the crossing before using the
lower bound on that ratio. The tail only needs the sign of ω. -/
theorem sign_change {D ω : ℝ → ℝ} {z β : ℝ}
    (hz : z ∈ Ioo (0:ℝ) 2) (hb : 0 < β)
    (hpos : ∀ u ∈ Ioo (0:ℝ) z, 0 ≤ D u)
    (hneg : ∀ u > z, D u ≤ 0) (ht : ∀ u > 2, 0 ≤ ω u)
    (hmono : MonotoneOn (fun u => ω u / u) (Ioc (0:ℝ) 2))
    (hmin : β ≤ ω z / z)
    (hw : IntegrableOn (fun u => D u * ω u) (Ioi (0:ℝ)))
    (hIT : firstIntegral D + tailIntegral D < 0) :
    (∫ u in Ioi (0:ℝ), D u * ω u) ≤ β*(firstIntegral D + tailIntegral D) ∧
    β*(firstIntegral D + tailIntegral D) < 0 := by
  have hi : IntegrableOn (fun u => D u * u) (Ioi (0:ℝ)) := by
    by_contra h
    have e : firstIntegral D = 0 := integral_undef h
    have hn : 0 ≤ tailIntegral D := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (abs_nonneg _) (by linarith [show 2 < u from hu])
    linarith
  let t := (Ioi (2:ℝ)).indicator (fun u => |D u| * u)
  have htI : IntegrableOn t (Ioi (0:ℝ)) := by
    apply (hi.abs.indicator (measurableSet_Ioi (a := (2:ℝ)))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp [t, Set.indicator, abs_mul, abs_of_pos (show 0 < u from hu)]
  have htE : (∫ u in Ioi (0:ℝ), t u) = tailIntegral D := by
    unfold t tailIntegral
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 2))]
  refine ⟨le_trans ?_ (mul_le_mul_of_nonpos_right hmin hIT.le), mul_neg_of_pos_of_neg hb hIT⟩
  rw [firstIntegral, ← htE, ← integral_add hi htI, ← integral_const_mul]
  apply integral_mono_ae hw ((hi.add htI).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change D u * ω u ≤ ω z / z * (D u * u + t u)
  have hu0 : 0 < u := hu
  have hz' : z ∈ Ioc (0:ℝ) 2 := ⟨hz.1,hz.2.le⟩
  by_cases hu2 : 2 < u
  · have H := hneg u (hz.2.trans hu2)
    rw [show t u = |D u| * u from indicator_of_mem (show u ∈ Ioi (2:ℝ) from hu2) _, abs_of_nonpos H, neg_mul,
        add_neg_cancel, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg H (ht u hu2)
  have hu' : u ∈ Ioc (0:ℝ) 2 := ⟨hu0,le_of_not_gt hu2⟩
  rw [show t u = 0 from indicator_of_notMem (show u ∉ Ioi (2:ℝ) from hu2) _, add_zero, mul_left_comm]
  rcases lt_trichotomy u z with h|rfl|h
  · exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hu0).mp (hmono hu' hz' h.le)) (hpos u ⟨hu0,h⟩)
  · rw [div_mul_cancel₀ _ hu0.ne']
  · exact mul_le_mul_of_nonpos_left ((le_div_iff₀ hu0).mp (hmono hz' hu' h.le)) (hneg u h)

/-! ## Dilation identities and the piecewise linear certificate -/

/-- Work with Lebesgue measure on the positive half line. -/
abbrev ray := Ioi (0:ℝ)

def cob (k : ℝ) (g : ℝ → ℝ) (s : ℝ) := g s - g (s/k)/k
def dropAt (k : ℝ) (ρ : ℝ → ℝ) (s : ℝ) := ρ s - ρ (k*s)

structure Density (ρ : ℝ → ℝ) : Prop where
  integrable : IntegrableOn ρ ray
  nonneg : ∀ s > 0, 0 ≤ ρ s
  nonzero : 0 < ∫ s in ray, ρ s
  two : ∀ s > 0, ρ (2*s) ≤ ρ s
  three : ∀ s > 0, ρ (3*s) ≤ ρ s

theorem scale_integrable {f : ℝ → ℝ} (hf : IntegrableOn f ray) {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun s => f (k*s)) ray := by
  apply (integrableOn_Ioi_comp_mul_left_iff f 0 hk).mpr
  rwa [mul_zero]

theorem drop_positive {ρ : ℝ → ℝ} (hρ : Density ρ) :
    0 < ∫ s in ray, dropAt 2 ρ s := by
  unfold dropAt
  rw [integral_sub hρ.integrable (scale_integrable hρ.integrable (by norm_num : (0:ℝ) < 2)),
    integral_comp_mul_left_Ioi ρ 0 (by norm_num : (0:ℝ) < 2), mul_zero, smul_eq_mul]
  linarith [hρ.nonzero]

theorem transfer_positive {ρ f : ℝ → ℝ}
    (hn : ∀ s > 0, 0 ≤ ρ s) (hp : 0 < ∫ s in ray, ρ s)
    (hf : IntegrableOn f ray)
    (hs : ∀ s > 0, 0 ≤ f s ∧ (0 < ρ s → 0 < f s)) :
    0 < ∫ s in ray, f s := by
  have ha : 0 ≤ᵐ[volume.restrict ray] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h
    exact (hs s h).1
  refine lt_of_le_of_ne (integral_nonneg_of_ae ha) ?_
  intro e
  have ef := (integral_eq_zero_iff_of_nonneg_ae ha hf).mp e.symm
  have er : ρ =ᵐ[volume.restrict ray] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ef] with s h hg
    exact le_antisymm (le_of_not_gt fun hh => (hs s h).2 hh |>.ne <| hg.symm) (hn s h)
  rw [integral_congr_ae er] at hp
  simp at hp

/-- Change variables in the backward shift, including the Jacobian. -/
theorem summation_by_parts {ρ g : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hi : IntegrableOn (fun s => g s * ρ s) ray)
    (hj : IntegrableOn (fun s => g s * ρ (k*s)) ray) :
    IntegrableOn (fun s => cob k g s * ρ s) ray ∧
    (∫ s in ray, cob k g s * ρ s) = ∫ s in ray, g s * dropAt k ρ s := by
  let F := fun s => g s * ρ (k*s)
  have e : (fun s => cob k g s * ρ s) =
      fun s => g s * ρ s - F (k⁻¹*s)/k := by
    funext s
    simp only [F, cob, ← mul_assoc k, mul_inv_cancel₀ hk.ne', one_mul, div_eq_inv_mul]
    ring
  have i := (scale_integrable hj (inv_pos.mpr hk)).div_const k
  rw [e]
  refine ⟨hi.sub i, ?_⟩
  simp only [dropAt, mul_sub]
  rw [integral_sub hi i, integral_sub hi hj, integral_div,
    integral_comp_mul_left_Ioi F 0 (inv_pos.mpr hk), inv_inv, mul_zero, smul_eq_mul,
    mul_div_cancel_left₀ _ hk.ne']

theorem weighted_shift {ρ g : ℝ → ℝ} (hρ : Density ρ) {k : ℝ} (hk : 0 < k)
    (hdec : ∀ s > 0, ρ (k*s) ≤ ρ s) (hg : Measurable g)
    (hi : IntegrableOn (fun s => g s * ρ s) ray) :
    IntegrableOn (fun s => g s * ρ (k*s)) ray := by
  have h := scale_integrable hρ.integrable hk
  apply Integrable.mono' hi.norm (hg.aestronglyMeasurable.mul h.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  simp only [Pi.mul_apply, norm_mul, norm_eq_abs, abs_of_nonneg (hρ.nonneg s hs'),
    abs_of_nonneg (hρ.nonneg _ (mul_pos hk hs'))]
  exact mul_le_mul_of_nonneg_left (hdec s hs') (abs_nonneg _)

theorem cob_nonneg {ρ g : ℝ → ℝ} (hρ : Density ρ) {k : ℝ} (hk : 0 < k)
    (hdec : ∀ s > 0, ρ (k*s) ≤ ρ s) (hg : Measurable g)
    (hi : IntegrableOn (fun s => g s * ρ s) ray) (hn : ∀ s > 0, 0 ≤ g s) :
    IntegrableOn (fun s => cob k g s * ρ s) ray ∧ 0 ≤ ∫ s in ray, cob k g s * ρ s := by
  obtain ⟨i,e⟩ := summation_by_parts hk hi (weighted_shift hρ hk hdec hg hi)
  refine ⟨i, e.symm ▸ ?_⟩
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_nonneg (hn s hs) (sub_nonneg.mpr (hdec s hs))

/-- Residual certificate. No uniform lower bound at the origin is required. -/
theorem pl_positive {ρ p g₂ g₃ : ℝ → ℝ} {A : ℝ} (hρ : Density ρ)
    (cap : ∀ s ≥ A, ρ s = 0) (ip : IntegrableOn (fun s => p s * ρ s) ray)
    (m₂ : Measurable g₂) (m₃ : Measurable g₃)
    (i₂ : IntegrableOn (fun s => g₂ s * ρ s) ray)
    (i₃ : IntegrableOn (fun s => g₃ s * ρ s) ray)
    (n₂ : ∀ s > 0, 0 ≤ g₂ s) (n₃ : ∀ s > 0, 0 ≤ g₃ s)
    (res : ∀ s ∈ Ioo (0:ℝ) A, 0 < p s - cob 2 g₂ s - cob 3 g₃ s) :
    0 < ∫ s in ray, p s * ρ s := by
  obtain ⟨j₂,h₂⟩ := cob_nonneg hρ (by norm_num) hρ.two m₂ i₂ n₂
  obtain ⟨j₃,h₃⟩ := cob_nonneg hρ (by norm_num) hρ.three m₃ i₃ n₃
  have H := transfer_positive hρ.nonneg hρ.nonzero ((ip.sub j₂).sub j₃)
    (by
      intro s hs
      simp only [Pi.sub_apply, ← sub_mul]
      rcases lt_or_ge s A with h|h
      · exact ⟨mul_nonneg (res s ⟨hs,h⟩).le (hρ.nonneg s hs), mul_pos (res s ⟨hs,h⟩)⟩
      · simp [cap s h])
  rw [integral_sub' (ip.sub j₂) j₃, integral_sub' ip j₂] at H
  linarith

/-! ## Bounded dyadic primitives and the periodic certificate -/

/-- A bounded measurable multiplier on the positive half-line. -/
structure Test (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  bound : ∃ C : ℝ, ∀ s > 0, ‖g s‖ ≤ C

namespace Test

theorem weight {g ρ : ℝ → ℝ} (hg : Test g) (hρ : Density ρ) :
    IntegrableOn (fun s => g s * ρ s) ray := by
  obtain ⟨C,hC⟩ := hg.bound
  apply hρ.integrable.bdd_mul (c := C) hg.meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact hC s hs

theorem sub {g f : ℝ → ℝ} (hg : Test g) (hf : Test f) :
    Test (fun s => g s - f s) := by
  obtain ⟨C,hC⟩ := hg.bound
  obtain ⟨D,hD⟩ := hf.bound
  exact ⟨hg.meas.sub hf.meas, C+D, fun s hs =>
    (norm_sub_le _ _).trans (add_le_add (hC s hs) (hD s hs))⟩

theorem dilate {g : ℝ → ℝ} (hg : Test g) {k : ℝ} (hk : 0 < k) :
    Test (fun s => k*g (k*s)) := by
  obtain ⟨C,hC⟩ := hg.bound
  refine ⟨measurable_const.mul (hg.meas.comp (measurable_const.mul measurable_id)),
    ‖k‖*C, fun s hs => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _ (mul_pos hk hs)) (norm_nonneg _)

end Test

/-- Dyadic primitive divided by s. This normalization keeps it bounded
even at zero, so integrable densities need no truncation in the proof. -/
def U (p : ℝ → ℝ) (s : ℝ) :=
  ∑' j : ℕ, (1/2:ℝ)^j * p ((1/2:ℝ)^j*s)

def S (p : ℝ → ℝ) (s : ℝ) := s * U p s

/-- Full periodization in the variable s = 2^y. -/
def period (p : ℝ → ℝ) (s : ℝ) :=
  S p s + ∑' j : ℕ, (2^(j+1)*s) * p (2^(j+1)*s)

theorem dyadic_bound {p : ℝ → ℝ} (hp : Test p) :
    Test (U p) ∧ ∀ s > 0, Summable (fun j : ℕ => (1/2:ℝ)^j * p ((1/2:ℝ)^j*s)) := by
  obtain ⟨C,hC⟩ := hp.bound
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_right C
  have H (s : ℝ) (hs : 0 < s) (j : ℕ) :
      ‖(1/2:ℝ)^j * p ((1/2:ℝ)^j*s)‖ ≤ (1/2:ℝ)^j*C := by
    rw [norm_mul, norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC _ (by positivity)) (by positivity)
  have A (s : ℝ) (hs : 0 < s) := Summable.of_norm_bounded hg (H s hs)
  refine ⟨⟨?_, ∑' j : ℕ, (1/2:ℝ)^j*C, ?_⟩, A⟩
  · exact Measurable.tsum fun j => measurable_const.mul
      (hp.meas.comp (measurable_const.mul measurable_id))
  · intro s hs
    exact (norm_tsum_le_tsum_norm (A s hs).norm).trans
      ((A s hs).norm.tsum_le_tsum (H s hs) hg)

theorem dyadic_difference {p : ℝ → ℝ} (hp : Test p) (s : ℝ) (hs : 0 < s) :
    cob 2 (U p) s = p s := by
  unfold cob U
  rw [((dyadic_bound hp).2 s hs).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, ← tsum_div_const]
  have e (j : ℕ) : (1/2:ℝ)^(j+1) * p ((1/2:ℝ)^(j+1)*s) =
      ((1/2:ℝ)^j * p ((1/2:ℝ)^j*(s/2)))/2 := by
    rw [pow_succ, show (1/2:ℝ)^j*(1/2)*s = (1/2:ℝ)^j*(s/2) by ring]
    ring
  simp_rw [e]
  ring

/-- Strictness follows from the exact loss of half the mass under doubling.
This is summation by parts after integrating over all dyadic annuli. -/
theorem cob_strict {ρ g : ℝ → ℝ} (hρ : Density ρ) (hg : Test g)
    (hn : ∀ s > 0, 0 < g s) :
    IntegrableOn (fun s => cob 2 g s * ρ s) ray ∧ 0 < ∫ s in ray, cob 2 g s * ρ s := by
  have i := hg.weight hρ
  have j := weighted_shift hρ (by norm_num) hρ.two hg.meas i
  obtain ⟨H,e⟩ := summation_by_parts (by norm_num : (0:ℝ) < 2) i j
  refine ⟨H, ?_⟩
  rw [e]
  have hD (s : ℝ) (hs : 0 < s) : 0 ≤ dropAt 2 ρ s := sub_nonneg.mpr (hρ.two s hs)
  apply transfer_positive hD (drop_positive hρ)
  · simp only [dropAt, mul_sub]
    exact i.sub j
  · intro s hs
    exact ⟨mul_nonneg (hn s hs).le (hD s hs), mul_pos (hn s hs)⟩

theorem dyadic_summation {ρ p : ℝ → ℝ} (hρ : Density ρ) (hp : Test p) :
    (∫ s in ray, p s * ρ s) = ∫ s in ray, U p s * (ρ s - ρ (2*s)) := by
  have hg := (dyadic_bound hp).1
  have i := hg.weight hρ
  have j := weighted_shift hρ (by norm_num) hρ.two hg.meas i
  refine Eq.trans ?_ (summation_by_parts (by norm_num : (0:ℝ) < 2) i j).2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [dyadic_difference hp _ hs]

/-- Multiplicative coordinates q(s) = Q(log₂ s), with cutoff b = s₁. -/
structure Certificate (p q : ℝ → ℝ) (b c : ℝ) : Prop where
  base : 0 < b
  measurable : Measurable q
  periodic : ∀ s > 0, q (2*s) = q s
  bounded : ∀ s > 0, |q s| ≤ c
  small : ∀ s ∈ Ioo (0:ℝ) (b/3), 0 < p s
  large : ∀ s ≥ 2*b, p s ≤ 0
  B : ∀ s ∈ Ico (b/3) b, 2*c < S p s
  C : ∀ s > 0, q (3*s) - q s < period p s

def cut (q : ℝ → ℝ) (b c s : ℝ) := if b ≤ s then (c + q s)/s else 0

namespace Certificate
variable {p q : ℝ → ℝ} {b c : ℝ} (H : Certificate p q b c)
include H

theorem cut_test : Test (cut q b c) := by
  have hb := H.base
  have hc := (abs_nonneg _).trans (H.bounded 1 one_pos)
  refine ⟨Measurable.ite (measurableSet_le measurable_const measurable_id)
    ((measurable_const.add H.measurable).div measurable_id) measurable_const, 2*c/b, ?_⟩
  intro s hs
  obtain ⟨h₁,h₂⟩ := abs_le.mp (H.bounded s hs)
  rw [norm_eq_abs, cut]
  split
  · rw [abs_of_nonneg (div_nonneg (by linarith) hs.le)]
    exact (div_le_div_of_nonneg_right (by linarith) hs.le).trans
      (div_le_div_of_nonneg_left (by positivity) hb (by assumption))
  · rw [abs_zero]; positivity

theorem cut_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ cob 2 (cut q b c) s := by
  have hn := (abs_le.mp (H.bounded s hs)).1
  have e : q (s/2) = q s := by simpa [show 2*(s/2) = s by ring] using (H.periodic (s/2) (by positivity)).symm
  simp only [cob, cut, e]
  split_ifs with h k
  · apply le_of_eq
    field_simp
    ring
  · simpa using div_nonneg (show 0 ≤ c + q s by linarith) hs.le
  · linarith
  · norm_num

theorem period_le {s : ℝ} (hs : b ≤ s) : period p s ≤ S p s := by
  have hs' := H.base.trans_le hs
  apply add_le_of_nonpos_right
  apply tsum_nonpos
  intro j
  have h2 : (2:ℝ) ≤ 2^(j+1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ j+1 by omega)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (H.large _ (mul_le_mul h2 hs H.base.le (by positivity)))

theorem potential_pos (hp : Test p) (s : ℝ) (hs : 0 < s) :
    0 < U p s - (3*cut q b c (3*s) - cut q b c s) := by
  rcases lt_or_ge s (b/3) with h|h
  · have hn (j : ℕ) : 0 < (1/2:ℝ)^j * p ((1/2:ℝ)^j*s) :=
      mul_pos (by positivity) (H.small _ ⟨by positivity,
        lt_of_le_of_lt (mul_le_of_le_one_left hs.le
          (pow_le_one₀ (by norm_num) (by norm_num))) h⟩)
    simp only [cut, ite_eq_right (by linarith [H.base] : ¬ b ≤ 3*s),
      ite_eq_right (by linarith [H.base] : ¬ b ≤ s), mul_zero, sub_zero]
    exact ((dyadic_bound hp).2 s hs).tsum_pos (fun j => (hn j).le) 0 (hn 0)
  apply (mul_pos_iff_of_pos_left hs).mp
  rw [mul_sub, ← S, mul_sub, cut, ite_eq_left (by linarith : b ≤ 3*s),
    show s*(3*((c+q (3*s))/(3*s))) = c+q (3*s) by field_simp]
  rw [cut]
  split
  · rename_i hb
    rw [mul_div_cancel₀ _ hs.ne']
    linarith [(H.C s hs).trans_le (H.period_le hb)]
  · rename_i hb
    linarith [(abs_le.mp (H.bounded (3*s) (by positivity))).2, H.B s ⟨h,lt_of_not_ge hb⟩]

end Certificate

theorem dyadic_positive {ρ p q : ℝ → ℝ} {b c : ℝ} (hρ : Density ρ) (hp : Test p)
    (H : Certificate p q b c) : 0 < ∫ s in ray, p s * ρ s := by
  let F := cut q b c
  let g := fun s => U p s - (3*F (3*s) - F s)
  let d := fun s => 3*cob 2 F (3*s)
  have hF : Test F := H.cut_test
  have hg : Test g := (dyadic_bound hp).1.sub
    ((hF.dilate (by norm_num : (0:ℝ) < 3)).sub hF)
  have hD : Test (cob 2 F) := by
    have e : cob 2 F = fun s => F s - (1/2)*F ((1/2)*s) := by
      funext s
      simp only [cob, one_div, inv_mul_eq_div]
    rw [e]
    exact hF.sub (hF.dilate (by norm_num))
  have hd : Test d := hD.dilate (by norm_num)
  have hn : ∀ s > 0, 0 ≤ d s :=
    fun s hs => mul_nonneg (by norm_num) (H.cut_nonneg _ (by positivity))
  obtain ⟨ig,pg⟩ := cob_strict hρ hg (H.potential_pos hp)
  obtain ⟨id,pd⟩ := cob_nonneg hρ (by norm_num) hρ.three hd.meas (hd.weight hρ) hn
  refine lt_of_lt_of_eq (add_pos_of_pos_of_nonneg pg pd) ?_
  rw [← integral_add ig id]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [← add_mul, ← dyadic_difference hp s hs]
  simp only [g, d, cob, show 3*(s/3) = s by ring, show 3*(s/2) = 3*s/2 by ring]
  ring

end DuffieZhu

/-! ## The scaled angular kernel -/

namespace DuffieZhu
open Real Set MeasureTheory

def cap (K : ℕ) := π/2 * √(K:ℝ)

def profile (K : ℕ) (s : ℝ) :=
  let a := s / √(K:ℝ)
  let y := cos a
  (↑(4*K-1):ℝ)/K * sinc a * y^(K-2) * (1-K*(1-y)-y^(3*K))

def pK (K : ℕ) := (Ioo 0 (cap K)).indicator (profile K)

theorem profile_continuous (K : ℕ) : Continuous (profile K) := by
  unfold profile
  fun_prop

theorem kernel_test (K : ℕ) : Test (pK K) := by
  have hc := profile_continuous K
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := cap K)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨hc.measurable.indicator measurableSet_Ioo, max C 0, ?_⟩
  intro s hs
  by_cases h : s ∈ Ioo 0 (cap K)
  · rw [pK, indicator_of_mem h]
    exact le_max_of_le_left (hC _ (Ioo_subset_Icc_self h))
  rw [pK, indicator_of_notMem h, norm_zero]
  exact le_max_right _ _

theorem g_small {y : ℝ} {K : ℕ} (hy : 0 < y) (hy' : y < 1) (hK : 0 < K)
    (H : K*(1-y) ≤ (1:ℝ)/2) : 0 < 1-K*(1-y)-y^(3*K) := by
  have hd : 0 < K*(1-y) := mul_pos (by positivity) (by linarith)
  have e : (1 + 3*(K:ℝ)*(1-y))*y^(3*K) ≤ 1 := by
    have E := one_add_mul_le_pow (by linarith : -2 ≤ 1-y) (3*K)
    push_cast at E
    refine (mul_le_mul_of_nonneg_right E (pow_nonneg hy.le _)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) hy.le) (by nlinarith [sq_nonneg (1-y)])
  have h : 1 < (1 + 3*(K:ℝ)*(1-y)) * (1-K*(1-y)) := by
    nlinarith [mul_pos hd (show 0 < 2-3*(K:ℝ)*(1-y) by linarith)]
  exact sub_pos.mpr ((mul_lt_mul_iff_right₀ (show 0 < 1+3*(K:ℝ)*(1-y) by linarith)).mp
    (e.trans_lt h))

theorem cos_gap {a : ℝ} (ha : 0 < a) (hb : a ≤ π/2) : a^2/4 < 1-cos a := by
  have e := sin_sq_eq_half_sub (a/2)
  rw [show 2*(a/2) = a by ring] at e
  have h : 0 < a/2 := by positivity
  have t : (a/2)^2 ≤ 1 := pow_le_one₀ h.le (by linarith [pi_lt_four])
  have l : 5/6*(a/2) ≤ sin (a/2) := by
    nlinarith [sin_ge_sub_cube h.le, mul_le_mul_of_nonneg_right t h.le]
  nlinarith [sq_pos_of_pos ha, pow_le_pow_left₀ (by positivity) l 2]

theorem scaled_square {K : ℕ} (hk : 0 < K) (s : ℝ) :
    K*(s/√(K:ℝ))^2 = s^2 := by
  rw [div_pow, sq_sqrt (by positivity)]
  field_simp

theorem pK_small {K : ℕ} (hk : 3 ≤ K) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    0 < pK K s := by
  have H : (3:ℝ) ≤ K := by exact_mod_cast hk
  have hw : (1:ℝ) ≤ √(K:ℝ) := by simpa using sqrt_le_sqrt (by linarith : (1:ℝ) ≤ K)
  have hA : s < cap K :=
    lt_of_le_of_lt hs' (one_lt_mul_of_lt_of_le (by linarith [pi_gt_three] : 1 < π/2) hw)
  have ha : 0 < s/√(K:ℝ) := by positivity
  have hb : s/√(K:ℝ) < π/2 := (div_lt_iff₀ (by positivity)).mpr hA
  have hy := cos_pos_of_mem_Ioo (show s/√(K:ℝ) ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],hb⟩)
  have hy' : cos (s/√(K:ℝ)) < 1 := by linarith [cos_gap ha hb.le, sq_nonneg (s/√(K:ℝ))]
  have Hs := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hm : 0 < 4*K-1 := by omega
  rw [pK, indicator_of_mem (show s ∈ Ioo 0 (cap K) from ⟨hs,hA⟩)]
  simp only [profile, sinc_of_ne_zero ha.ne']
  apply mul_pos (by positivity)
  apply g_small hy hy' (by omega)
  have ht := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := s/√(K:ℝ)))
    (Nat.cast_nonneg (α := ℝ) K)
  linarith [scaled_square (by omega : 0 < K) s, pow_le_one₀ hs.le hs' (n := 2)]

theorem pK_large {K : ℕ} (hk : 3 ≤ K) {s : ℝ} (hs : 2 ≤ s) : pK K s ≤ 0 := by
  by_cases h : s ∈ Ioo 0 (cap K)
  · have hs' := h.1
    have ha : 0 < s/√(K:ℝ) := by positivity
    have hb : s/√(K:ℝ) < π/2 := (div_lt_iff₀ (by positivity)).mpr h.2
    have hy := cos_pos_of_mem_Ioo (show s/√(K:ℝ) ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],hb⟩)
    have Hs := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
    rw [pK, indicator_of_mem h]
    simp only [profile, sinc_of_ne_zero ha.ne']
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    have ht := mul_le_mul_of_nonneg_left (cos_gap ha hb.le).le (Nat.cast_nonneg (α := ℝ) K)
    nlinarith [scaled_square (by omega : 0 < K) s, pow_nonneg hy.le (3*K)]
  simp [pK, h]

theorem dyadic_pK {K : ℕ} (hk : 3 ≤ K) {ρ Q : ℝ → ℝ} (hρ : Density ρ)
    {c : ℝ} (hm : Measurable Q) (ht : Function.Periodic Q 1) (hb : ∀ y, |Q y| ≤ c)
    (B : ∀ s ∈ Ico ((1.3:ℝ)/3) 1.3, 2*c < S (pK K) s)
    (C : ∀ s > 0, Q (logb 2 s + logb 2 3) - Q (logb 2 s) < period (pK K) s) :
    0 < ∫ s in ray, pK K s * ρ s := by
  apply dyadic_positive hρ (kernel_test K) (q := fun s => Q (logb 2 s)) (b := 1.3) (c := c)
  refine ⟨by norm_num, hm.comp (measurable_log.div_const _), ?_, fun _ _ => hb _,
    fun s hs => pK_small hk hs.1 (by linarith [hs.2]),
    fun s hs => pK_large hk (by linarith), B, ?_⟩
  · intro s hs
    rw [logb_mul (by norm_num) hs.ne', logb_self_eq_one (by norm_num : (1:ℝ) < 2), add_comm]
    exact ht _
  · intro s hs
    rw [logb_mul (by norm_num) hs.ne', add_comm]
    exact C s hs

theorem profile_derivative {K : ℕ} (hk : 3 ≤ K) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => h K (4*K-1) (cos (t/√(K:ℝ)))) (profile K s * s) s := by
  let M := 4*K-1
  let y := fun t => cos (t/√(K:ℝ))
  have hy : HasDerivAt y (-sin (s/√(K:ℝ)) * (1/√(K:ℝ))) s :=
    (Real.hasDerivAt_cos _).comp s ((hasDerivAt_id' s).div_const _)
  have hd := (((hy.pow (K-1)).const_mul (M:ℝ)).mul (hy.const_sub 1)).sub
    ((hy.pow M).const_sub 1)
  convert hd using 1
  · rfl
  simp only [Pi.pow_apply]
  have h1 : y s ^ (K-1) = y s ^ (K-2) * y s := by rw [← pow_succ, show K-2+1 = K-1 by omega]
  have h2 : y s ^ (M-1) = y s ^ (K-2) * y s ^ (3*K) := by
    rw [← pow_add, show K-2+3*K = M-1 by unfold M; omega]
  rw [h1,h2, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  have hr : 0 < √(K:ℝ) := by positivity
  simp only [profile, y, M, sinc_of_ne_zero (div_pos hs hr).ne', Nat.sub_sub]
  field_simp
  ring_nf
  rw [sq_sqrt (by positivity)]
  ring

theorem kernel_integral {K : ℕ} (hk : 3 ≤ K) {u : ℝ} (hu : 0 ≤ u) (hA : u ≤ cap K) :
    (∫ s in Ioo 0 u, pK K s * s) = h K (4*K-1) (cos (u/√(K:ℝ))) := by
  have hc : Continuous (fun s => h K (4*K-1) (cos (s/√(K:ℝ)))) := by unfold h; fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hc.continuousOn
    (f' := fun s => profile K s * s) (fun s hs => profile_derivative hk hs.1)
    (((profile_continuous K).mul continuous_id).intervalIntegrable 0 u)
  rw [intervalIntegral.integral_of_le hu, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at e
  simp only [zero_div, cos_zero, show h K (4*K-1) 1 = 0 by simp [h], sub_zero] at e
  refine Eq.trans ?_ e
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  simp only [pK, indicator_of_mem (show s ∈ Ioo 0 (cap K) from ⟨hs.1,hs.2.trans_le hA⟩)]

end DuffieZhu

/-! ## Fourier representation of finite convolutions -/

namespace DuffieZhu
open Real MeasureTheory Set

def unitCost (t : ℝ) := (1-cos t)/t^2
def scale := ∫ t in ray, unitCost t

theorem unit_integrable : IntegrableOn unitCost ray := by
  have hm : Measurable unitCost := by unfold unitCost; fun_prop
  have h0 (t : ℝ) : 0 ≤ unitCost t := div_nonneg (sub_nonneg.mpr (cos_le_one t)) (sq_nonneg _)
  rw [ray, ← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · apply Integrable.mono' (integrableOn_const (C := (1:ℝ))) hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := ht.1
    rw [norm_eq_abs, abs_of_nonneg (h0 t), unitCost, div_le_iff₀ (by positivity)]
    linarith [one_sub_sq_div_two_le_cos (x := t), sq_nonneg t]
  · have i := integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) (by norm_num : (0:ℝ) < 1)
    apply Integrable.mono' (i.const_mul (2:ℝ)) hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h : 0 < t := lt_trans one_pos ht
    rw [norm_eq_abs, abs_of_nonneg (h0 t)]
    simp only [unitCost, Real.rpow_neg h.le,
      rpow_two, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith [neg_one_le_cos t]) (by positivity)

theorem scale_pos : 0 < scale := by
  apply (integral_pos_iff_support_of_nonneg_ae _ unit_integrable).mpr
  · have H : Ioo (0:ℝ) (π/2) ⊆ Function.support unitCost := by
      intro t ht
      have h := ht.1
      have hl := cos_le_one_sub_mul_cos_sq (show |t| ≤ π by
        rw [abs_of_pos h]; linarith [ht.2,pi_pos])
      exact (div_pos (show 0 < 1-cos t by
        linarith [show 0 < 2/π^2*t^2 by positivity]) (sq_pos_of_pos h)).ne'
    apply lt_of_lt_of_le _ (measure_mono H)
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (0:ℝ) (π/2) ⊆ ray from fun _ hx => hx.1),
      Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith [pi_pos]
  · exact Filter.Eventually.of_forall fun t =>
      div_nonneg (sub_nonneg.mpr (cos_le_one t)) (sq_nonneg _)

/-- Positive normalization is enough for all threshold comparisons. -/
structure Represents (f : ℝ → ℝ) (v : ℝ) : Prop where
  integrable : IntegrableOn f ray
  eq : (∫ t in ray, f t) = v * scale

theorem scalar_cost (x : ℝ) : Represents (fun t => (1-cos (t*x))/t^2) |x| := by
  by_cases hx : x = 0
  · subst x
    constructor <;> simp
  have hp := abs_pos.mpr hx
  have e : (fun t => (1-cos (t*x))/t^2) = fun t => |x|^2 * unitCost (|x| * t) := by
    funext t
    have hc : cos (|x| * t) = cos (t*x) := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h, mul_comm]
      rw [abs_of_nonpos h, neg_mul, cos_neg, mul_comm]
    rw [unitCost, hc, mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hp.ne')]
  rw [e]
  refine ⟨(scale_integrable unit_integrable hp).const_mul _, ?_⟩
  rw [integral_const_mul, integral_comp_mul_left_Ioi unitCost 0 hp, mul_zero, smul_eq_mul, scale]
  field_simp

theorem expected_cost (X : SymLaw) (f : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (hf : ∀ x, Represents (f x) (v x)) :
    Represents (fun t => X.E fun x => f x t) (X.E v) := by
  obtain ⟨n,x,w,_,_,he⟩ := X.finite
  have H (i : Fin n) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun t => w i * f (x i) t) ray := (hf _).integrable.const_mul _
  simp only [he]
  refine ⟨integrable_finsetSum _ H, ?_⟩
  rw [integral_finsetSum _ H, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, (hf _).eq, mul_assoc]

theorem sin_mean (X : SymLaw) (t : ℝ) : (X.E fun x => sin (t*x)) = 0 := by
  have H := X.symm (fun x => sin (t*x))
  have E := X.mul (fun x => sin (t*x)) (-1)
  simp only [mul_neg, sin_neg] at H
  simp only [neg_one_mul] at E
  linarith

theorem iid_cost (X : SymLaw) (n : ℕ) (r : ℝ) :
    Represents (fun t => (1-phi X t ^ n * cos (t*r))/t^2)
      (X.iid n fun s => |r+s|) := by
  induction n generalizing r with
  | zero => simpa [SymLaw.iid] using scalar_cost r
  | succ n ih =>
    have H := expected_cost X (fun x t => (1-phi X t ^ n * cos (t*(r+x)))/t^2)
      (fun x => X.iid n fun s => |(r+x)+s|) (fun x => ih (r+x))
    rw [SymLaw.iid]
    simp only [add_assoc] at H
    convert H using 1
    funext t
    simp only [div_eq_inv_mul, mul_add t r, cos_add]
    rw [X.mul, X.sub, X.const, X.mul, X.sub, X.mul, X.mul, sin_mean]
    unfold phi
    ring

theorem moment_cost (X : SymLaw) (n : ℕ) :
    Represents (fun t => (1-phi X t ^ n)/t^2) (a X n) := by
  simpa [a] using iid_cost X n 0

theorem gain_cost (X : SymLaw) {K : ℕ} (hk : 1 ≤ K) (M : ℕ) :
    Represents (fun t => h K M (phi X t)/t^2) (G K M X) := by
  have H := moment_cost X K
  have J := moment_cost X (K-1)
  have L := moment_cost X M
  have e : (fun t => h K M (phi X t)/t^2) =
      fun t => M*((1-phi X t ^ K)/t^2 - (1-phi X t ^ (K-1))/t^2) - (1-phi X t ^ M)/t^2 := by
    funext t
    rw [h, show phi X t ^ K = phi X t ^ (K-1) * phi X t by
      rw [← pow_succ, Nat.sub_add_cancel hk]]
    ring
  rw [e]
  have i := (H.integrable.sub J.integrable).const_mul (M:ℝ)
  refine ⟨i.sub L.integrable, ?_⟩
  simp only [Pi.sub_apply] at i
  rw [integral_sub i L.integrable, integral_const_mul, integral_sub H.integrable J.integrable,
    H.eq, J.eq, L.eq, G]
  ring

end DuffieZhu

/-! ## Superlevel sets, Fubini and the clearing threshold -/

namespace DuffieZhu
open Real Set MeasureTheory

theorem even_gain_nonpos (X : SymLaw) {K M : ℕ} (hk : 2 ≤ K) (he : Even K)
    (hm : 1 ≤ M) (hM : M ≤ 2*K-1) : G K M X ≤ 0 := by
  apply (mul_le_mul_iff_left₀ scale_pos).mp
  rw [zero_mul]
  rw [← (gain_cost X (by omega : 1 ≤ K) M).eq]
  exact integral_nonpos fun t => div_nonpos_of_nonpos_of_nonneg
    (even_kernel hk he hm hM (phi_range X t).1 (phi_range X t).2) (sq_nonneg _)

abbrev rayMeasure := volume.restrict ray
def layer (R : ℝ → ℝ) (t s : ℝ) := (Ioo 0 (R t)).indicator (fun u => u/t^2) s
def density (R : ℝ → ℝ) (s : ℝ) := ∫ t in ray, layer R t s

structure Radius (R : ℝ → ℝ) : Prop where
  meas : Measurable R
  nonneg : ∀ t, 0 ≤ R t
  finite : IntegrableOn (fun t => R t ^ 2 / t^2) ray
  pos : 0 < ∫ t in ray, R t ^ 2 / t^2
  angle : ∀ k : ℝ, k = 2 ∨ k = 3 → ∀ t, R (k*t) ≤ k*R t

theorem layer_nn (R : ℝ → ℝ) (t s : ℝ) : 0 ≤ layer R t s := by
  by_cases h : s ∈ Ioo 0 (R t)
  · rw [layer, indicator_of_mem h]; exact div_nonneg h.1.le (sq_nonneg _)
  simp [layer,h]

theorem layer_meas {R : ℝ → ℝ} (hr : Measurable R) :
    Measurable (Function.uncurry (layer R)) := by
  exact (measurable_snd.div (measurable_fst.pow_const 2)).indicator
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hr.comp measurable_fst)))

theorem layer_integral (R p : ℝ → ℝ) (t : ℝ) :
    (∫ s in ray, p s * layer R t s) = (∫ s in Ioo 0 (R t), p s * s) / t^2 := by
  have e : (fun s => p s * layer R t s) =
      (Ioo 0 (R t)).indicator (fun s => p s*s/t^2) := by
    funext s
    by_cases h : s ∈ Ioo 0 (R t) <;> simp [layer,h,mul_div_assoc]
  rw [e, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo 0 (R t) ⊆ ray from fun _ h => h.1), integral_div]

theorem layer_mass {R : ℝ → ℝ} (H : Radius R) (t : ℝ) :
    (∫ s in ray, layer R t s) = (R t ^ 2 / t^2) / 2 := by
  have E := layer_integral R (fun _ => 1) t
  simp only [one_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (H.nonneg t), integral_id] at E
  rw [E]
  ring

theorem layer_integrable {R : ℝ → ℝ} (H : Radius R) :
    Integrable (Function.uncurry (layer R)) (rayMeasure.prod rayMeasure) := by
  apply (integrable_prod_iff (layer_meas H.meas).aestronglyMeasurable).mpr
  constructor
  · refine Filter.Eventually.of_forall fun t => ?_
    have i : IntegrableOn (fun s : ℝ => s/t^2) (Ioo 0 (R t)) rayMeasure := by
      apply IntegrableOn.mono_set _ Ioo_subset_Icc_self
      exact (continuous_id.div_const (t^2)).continuousOn.integrableOn_compact isCompact_Icc
    exact i.integrable_indicator measurableSet_Ioo
  · simp only [Function.uncurry_apply_pair, norm_eq_abs, abs_of_nonneg (layer_nn _ _ _),
      layer_mass H]
    exact H.finite.div_const _

theorem section_integrable {R : ℝ → ℝ} (H : Radius R) (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t => layer R t s) ray := by
  have hm : Measurable (fun t => layer R t s) :=
    (layer_meas H.meas).comp (measurable_id.prodMk measurable_const)
  apply Integrable.mono' (H.finite.div_const s) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_eq_abs, abs_of_nonneg (layer_nn _ _ _)]
  by_cases h : s ∈ Ioo 0 (R t)
  · rw [layer, indicator_of_mem h, le_div_iff₀ hs, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [h.2]) (sq_nonneg _)
  rw [layer, indicator_of_notMem h]
  exact div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) hs.le

theorem density_decay {R : ℝ → ℝ} (H : Radius R) (k : ℝ) (hk : k = 2 ∨ k = 3)
    (s : ℝ) (hs : 0 < s) : density R (k*s) ≤ density R s := by
  have hp : 0 < k := by rcases hk with rfl|rfl <;> norm_num
  have h : (∫ t in ray, layer R (k*t) (k*s)) ≤ ∫ t in ray, k⁻¹ * layer R t s := by
    apply setIntegral_mono_on (scale_integrable (section_integrable H _ (mul_pos hp hs)) hp)
      ((section_integrable H s hs).const_mul _) measurableSet_Ioi
    intro t ht
    by_cases e : k*s ∈ Ioo 0 (R (k*t))
    · have e' : s ∈ Ioo 0 (R t) :=
        ⟨hs,(mul_lt_mul_iff_right₀ hp).mp (e.2.trans_le (H.angle k hk t))⟩
      simp only [layer,indicator_of_mem e,indicator_of_mem e']
      have : 0 < t := ht
      field_simp
      exact le_rfl
    · change layer R (k*t) (k*s) ≤ k⁻¹ * layer R t s
      rw [layer, indicator_of_notMem e]
      exact mul_nonneg (by positivity) (layer_nn _ _ _)
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun t => layer R t (k*s)) 0 hp,
    mul_zero, smul_eq_mul] at h
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hp)).mp h

theorem density_valid {R : ℝ → ℝ} (H : Radius R) : Density (density R) := by
  have I := layer_integrable H
  refine ⟨I.integral_prod_right, fun s _ => integral_nonneg fun t => layer_nn R t s, ?_,
    density_decay H 2 (.inl rfl), density_decay H 3 (.inr rfl)⟩
  unfold density
  rw [← integral_integral_swap I]
  simp_rw [layer_mass H]
  rw [integral_div]
  exact half_pos H.pos

theorem layer_fubini {R p : ℝ → ℝ} (H : Radius R) (hp : Test p) :
    IntegrableOn (fun t => (∫ s in Ioo 0 (R t), p s * s) / t^2) ray ∧
    (∫ s in ray, p s * density R s) = ∫ t in ray, (∫ s in Ioo 0 (R t), p s * s) / t^2 := by
  have I : Integrable (Function.uncurry fun t s => p s * layer R t s) (rayMeasure.prod rayMeasure) := by
    obtain ⟨C,hC⟩ := hp.bound
    apply (layer_integrable H).bdd_mul (f := fun z => p z.2) (c := C)
      (hp.meas.comp measurable_snd).aestronglyMeasurable
    exact (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)).mono
      (fun z hz => hC _ hz)
  simp_rw [← layer_integral R p]
  refine ⟨I.integral_prod_left, ?_⟩
  rw [integral_integral_swap I]
  simp only [density, integral_const_mul]

def radius (K : ℕ) (X : SymLaw) (t : ℝ) := theta X t * √(K:ℝ)

theorem theta_range (X : SymLaw) (t : ℝ) : theta X t ∈ Icc 0 (π/2) :=
  ⟨le_min (arccos_nonneg _) pi_div_two_pos.le, min_le_right _ _⟩

theorem cos_theta (X : SymLaw) (t : ℝ) : cos (theta X t) = max (phi X t) 0 := by
  rcases le_total (phi X t) 0 with h|h
  · have H := arccos_le_arccos h
    rw [arccos_zero] at H
    rw [theta, min_eq_right H, cos_pi_div_two, max_eq_right h]
  have H := arccos_le_arccos h
  rw [arccos_zero] at H
  rw [theta, min_eq_left H, cos_arccos (phi_range X t).1 (phi_range X t).2, max_eq_left h]

theorem radius_meas (K : ℕ) (X : SymLaw) : Measurable (radius K X) := by
  have hc : Continuous (phi X) := by
    obtain ⟨n,x,w,_,_,he⟩ := X.finite
    unfold phi
    simp_rw [he]
    fun_prop
  exact (((continuous_arccos.comp hc).min continuous_const).mul continuous_const).measurable

theorem radius_valid {K : ℕ} (hk : 3 ≤ K) {X : SymLaw} (hx : 0 < a X 1) :
    Radius (radius K X) := by
  have h := moment_cost X 1
  simp only [pow_one] at h
  have hr := radius_meas K X
  have hn (t : ℝ) : 0 ≤ radius K X t := mul_nonneg (theta_range X t).1 (sqrt_nonneg _)
  have hi : IntegrableOn (fun t => radius K X t ^ 2 / t^2) ray := by
    apply Integrable.mono' (h.integrable.const_mul (K*(π^2/2)))
      ((hr.pow_const 2).div (measurable_id.pow_const 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖radius K X t ^ 2 / t^2‖ ≤ _ * ((1-phi X t)/t^2)
    rw [norm_eq_abs, abs_of_nonneg (by positivity), ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have H := cos_le_one_sub_mul_cos_sq (show |theta X t| ≤ π by
      rw [abs_of_nonneg (theta_range X t).1]; linarith [(theta_range X t).2,pi_pos])
    rw [cos_theta] at H
    have E : theta X t ^ 2 ≤ π^2/2*(1-phi X t) := by
      have L := (le_max_left (phi X t) 0).trans H
      field_simp at L
      linarith
    rw [radius, mul_pow, sq_sqrt (by positivity), mul_comm _ (K:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left E (Nat.cast_nonneg _)
  refine ⟨hr, hn, hi, ?_, ?_⟩
  · have hp := h.eq.symm ▸ mul_pos hx scale_pos
    apply transfer_positive (ρ := fun t => (1-phi X t)/t^2)
      (fun t _ => div_nonneg (sub_nonneg.mpr (phi_range X t).2) (sq_nonneg _)) hp hi
    intro t ht
    refine ⟨by positivity, fun H => ?_⟩
    have ht' : 0 < theta X t := by
      refine lt_of_le_of_ne (theta_range X t).1 ?_
      intro e
      have L := cos_theta X t
      rw [← e, cos_zero] at L
      have : 0 < 1-phi X t := pos_of_mul_pos_left (by rwa [← div_eq_mul_inv] : 0 < (1-phi X t)*(t^2)⁻¹) (by positivity)
      exact (max_lt (by linarith : phi X t < 1) zero_lt_one).ne L.symm
    unfold radius
    positivity
  · intro k hk t
    unfold radius
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (angle X t k hk) (sqrt_nonneg _)

theorem density_cap {K : ℕ} (X : SymLaw) (s : ℝ) (hs : cap K ≤ s) :
    density (radius K X) s = 0 := by
  have e (t : ℝ) : layer (radius K X) t s = 0 := by
    have H : radius K X t ≤ s :=
      (mul_le_mul_of_nonneg_right (theta_range X t).2 (sqrt_nonneg _)).trans hs
    exact indicator_of_notMem (fun h : s ∈ Ioo 0 (radius K X t) => h.2.not_ge H) _
  simp [density,e]

theorem gain_reduction {K : ℕ} (hk : 3 ≤ K) {X : SymLaw} (hx : 0 < a X 1)
    (ho : Odd K ∨ ∀ t, 0 ≤ phi X t) :
    (∫ s in ray, pK K s * density (radius K X) s) ≤ G K (4*K-1) X * scale := by
  obtain ⟨i,e⟩ := layer_fubini (radius_valid hk hx) (kernel_test K)
  have H := gain_cost X (by omega : 1 ≤ K) (4*K-1)
  rw [e, ← H.eq]
  apply setIntegral_mono_on i H.integrable measurableSet_Ioi
  intro t _
  have hn := (radius_valid hk hx).nonneg t
  have hA : radius K X t ≤ cap K := mul_le_mul_of_nonneg_right (theta_range X t).2 (sqrt_nonneg _)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [kernel_integral hk hn hA, radius, mul_div_cancel_right₀ _ (by positivity), cos_theta]
  rcases le_total 0 (phi X t) with hφ|hφ
  · rw [max_eq_left hφ]
  rcases ho with ho|ho
  · rw [max_eq_right hφ]
    obtain ⟨L,E⟩ := negative_removal hk ho (phi_range X t).1 hφ
    rwa [E]
  rw [max_eq_left (ho t)]

/-- The analytic certificate interface for both parities. -/
theorem clearing_of_certificate {K M : ℕ} (hk : 3 ≤ K) (hm : 4*K-1 ≤ M)
    {X : SymLaw} (hx : 0 < a X 1) (ho : Odd K ∨ ∀ t, 0 ≤ phi X t)
    (cert : ∀ ρ, Density ρ → (∀ s ≥ cap K, ρ s = 0) → 0 < ∫ s in ray, pK K s * ρ s) :
    0 < G K M X := by
  have H := (cert _ (density_valid (radius_valid hk hx)) (density_cap X)).trans_le
    (gain_reduction hk hx ho)
  have H' := pos_of_mul_pos_left H scale_pos.le
  have h1 : 1 ≤ 4*K-1 := by omega
  have L := (div_pos H' (by positivity : (0:ℝ) < ↑(4*K-1))).trans_le
    (gain_monotone X K h1 hm)
  rw [div_eq_mul_inv] at L
  exact pos_of_mul_pos_left L (by positivity)

theorem clearing_pl {K M : ℕ} (hk : 3 ≤ K) (hm : 4*K-1 ≤ M)
    {X : SymLaw} (hx : 0 < a X 1) (ho : Odd K ∨ ∀ t, 0 ≤ phi X t)
    {g₂ g₃ : ℝ → ℝ} (h₂ : Test g₂) (h₃ : Test g₃)
    (n₂ : ∀ s > 0, 0 ≤ g₂ s) (n₃ : ∀ s > 0, 0 ≤ g₃ s)
    (res : ∀ s ∈ Ioo (0:ℝ) (cap K), 0 < pK K s - cob 2 g₂ s - cob 3 g₃ s) :
    0 < G K M X :=
  clearing_of_certificate hk hm hx ho fun _ hρ hA =>
    pl_positive hρ hA ((kernel_test K).weight hρ) h₂.meas h₃.meas
      (h₂.weight hρ) (h₃.weight hρ) n₂ n₃ res

theorem clearing_dyadic {K M : ℕ} (hk : 3 ≤ K) (hm : 4*K-1 ≤ M)
    {X : SymLaw} (hx : 0 < a X 1) (ho : Odd K ∨ ∀ t, 0 ≤ phi X t)
    {Q : ℝ → ℝ} {c : ℝ} (hq : Measurable Q) (ht : Function.Periodic Q 1)
    (hb : ∀ y, |Q y| ≤ c) (B : ∀ s ∈ Ico ((1.3:ℝ)/3) 1.3, 2*c < S (pK K) s)
    (C : ∀ s > 0, Q (logb 2 s + logb 2 3) - Q (logb 2 s) < period (pK K) s) :
    0 < G K M X :=
  clearing_of_certificate hk hm hx ho fun _ hρ _ => dyadic_pK hk hρ hq ht hb B C

end DuffieZhu

/-! ## Triangular obstruction at 4K − 2 -/

namespace DuffieZhu.Triangular
open Real Set MeasureTheory Finset

def v (u : ℝ) := exp (-(u^2))

def H (K : ℕ) (u : ℝ) := h K (4*K-2) (v u)

def D (K : ℕ) (u : ℝ) :=
  2 * ↑(4*K-2) * u * v u ^ (K-1) * (1-K*(1-v u) - v u ^ (3*K-1))

theorem derivative {K : ℕ} (hk : 3 ≤ K) (u : ℝ) : HasDerivAt (H K) (D K u) u := by
  let M := 4*K-2
  have hv : HasDerivAt v (v u * (-(2*u))) u := by
    unfold v; simpa using (((hasDerivAt_id' u).pow 2).neg.exp)
  have hd := (((hv.pow (K-1)).const_mul (M:ℝ)).mul (hv.const_sub 1)).sub
    ((hv.pow M).const_sub 1)
  convert hd using 1
  · rfl
  simp only [Pi.pow_apply, D]
  have e : v u ^ (K-1) = v u ^ (K-1-1) * v u := by
    rw [← pow_succ, show K-1-1+1 = K-1 by omega]
  have f : v u ^ (M-1) * v u = v u ^ (K-1) * v u ^ (3*K-1) := by
    rw [← pow_succ, ← pow_add, show M-1+1 = K-1+(3*K-1) by unfold M; omega]
  rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, mul_assoc (↑M : ℝ) (v u ^ (M-1)), ← mul_assoc (v u ^ (M-1)), f, e]
  unfold M
  ring

/-- Dividing the sign bracket by 1-v turns it into a strictly decreasing sum. -/
def series (K : ℕ) (u : ℝ) := ∑ i ∈ range (3*K-1), v u ^ i

theorem factor (K : ℕ) (u : ℝ) :
    D K u = 2 * ↑(4*K-2) * u * v u ^ (K-1) * (1-v u) * (series K u - K) := by
  have e : series K u * (1-v u) = 1-v u^(3*K-1) := geom_sum_mul_neg _ _
  unfold D
  rw [show 1-(K:ℝ)*(1-v u)-v u^(3*K-1) = (1-v u)*(series K u-K) by linarith]
  ring

theorem crossing {K : ℕ} (hk : 3 ≤ K) :
    ∃ z ∈ Ioo (0:ℝ) 2, D K z = 0 ∧ (∀ u ∈ Ioo (0:ℝ) z, 0 < D K u) ∧
      ∀ u > z, D K u < 0 := by
  have hk' : (3:ℝ) ≤ K := by exact_mod_cast hk
  have h0 : (K:ℝ) < series K 0 := by
    simp [series, v]
    exact_mod_cast (show K < 3*K-1 by omega)
  have hv : v 2 ≤ 1/5 := by
    rw [v, exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    have L := add_one_le_exp (4:ℝ)
    norm_num at L ⊢
    linarith
  have h2 : series K 2 < K := by
    have e : series K 2 * (1-v 2) = 1-v 2^(3*K-1) := geom_sum_mul_neg _ _
    have h : 0 < v 2 := exp_pos _
    by_contra! hh
    nlinarith [pow_pos h (3*K-1)]
  have hc : Continuous (series K) := by unfold series v; fun_prop
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 2)
    hc.continuousOn (show (K:ℝ) ∈ Icc (series K 2) (series K 0) from ⟨h2.le,h0.le⟩)
  have hz' : 0 < z := hz.1.lt_of_ne (by rintro rfl; linarith)
  have ha (u w : ℝ) (hu : 0 < u) (hw : u < w) : series K w < series K u := by
    have hv' : v w < v u := exp_lt_exp.mpr (by nlinarith)
    apply sum_lt_sum (fun _ _ => pow_le_pow_left₀ (exp_pos _).le hv'.le _)
    exact ⟨1,mem_range.mpr (by omega),by simpa [v] using hv'⟩
  have mul (u : ℝ) (hu : 0 < u) : 0 < 2 * (↑(4*K-2):ℝ) * u * v u ^ (K-1) * (1-v u) := by
    have hm : 0 < 4*K-2 := by omega
    have h : 0 < v u := exp_pos _
    exact mul_pos (by positivity) (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith)))
  refine ⟨z,⟨hz',hz.2.lt_of_ne (by rintro rfl; linarith)⟩,?_,?_,?_⟩
  · rw [factor, he, sub_self, mul_zero]
  · intro u hu
    rw [factor]
    exact mul_pos (mul u hu.1) (sub_pos.mpr (he ▸ ha u z hu.1 hu.2))
  · intro u hu
    rw [factor]
    exact mul_neg_of_pos_of_neg (mul u (hz'.trans hu)) (sub_neg.mpr (he ▸ ha z u hz' hu))

theorem middle_bound {K : ℕ} (hk : 3 ≤ K) {ω : ℝ → ℝ} {β : ℝ}
    (hb : 0 < β) (ht : ∀ u > 2, 0 ≤ ω u)
    (hmono : MonotoneOn (fun u => ω u / u) (Ioc (0:ℝ) 2))
    (hmin : ∀ u ∈ Ioc (0:ℝ) 2, β ≤ ω u / u)
    (hw : IntegrableOn (fun u => D K u * ω u) ray)
    (hIT : firstIntegral (D K) + tailIntegral (D K) < 0) :
    (∫ u in ray, D K u * ω u) ≤ β*(firstIntegral (D K) + tailIntegral (D K)) ∧
    β*(firstIntegral (D K) + tailIntegral (D K)) < 0 := by
  obtain ⟨z,hz,_,h₁,h₂⟩ := crossing hk
  exact sign_change hz hb (fun u hu => (h₁ u hu).le) (fun u hu => (h₂ u hu).le)
    ht hmono (hmin _ ⟨hz.1,hz.2.le⟩) hw hIT

/-- Combine the four scaled uniform estimates, keeping the sign of I explicit. -/
theorem uniform_negative {K : ℕ} (hk : 3 ≤ K) {ω : ℝ → ℝ} {G₀ A E : ℝ}
    (ht : ∀ u > 2, 0 ≤ ω u)
    (hmono : MonotoneOn (fun u => ω u / u) (Ioc (0:ℝ) 2))
    (hmin : ∀ u ∈ Ioc (0:ℝ) 2, √3/60 ≤ ω u / u)
    (hw : IntegrableOn (fun u => D K u * ω u) ray)
    (identity : π/2 * G₀ = A + (∫ u in ray, D K u * ω u) + E)
    (hA : √(K:ℝ)*A ≤ 0.0315) (hE : √(K:ℝ)*E ≤ 0.0114)
    (hI : √(K:ℝ)*firstIntegral (D K) ≤ -1.920)
    (hT : √(K:ℝ)*(√3/60)*tailIntegral (D K) ≤ 0.0006) : G₀ < 0 := by
  have hβ : 0 < √3/60 := by positivity
  have hl : 1.920*(√3/60) > 0.0554 := by
    linarith [lt_sqrt_of_sq_lt (by norm_num : (1.732:ℝ)^2 < 3)]
  have hI' := mul_le_mul_of_nonneg_right hI hβ.le
  have hIT : firstIntegral (D K) + tailIntegral (D K) < 0 := by
    by_contra! hn
    linarith [mul_nonneg (show 0 ≤ √(K:ℝ)*(√3/60) by positivity) hn]
  have L := (middle_bound hk hβ ht hmono hmin hw hIT).1
  by_contra! hn
  linarith [mul_le_mul_of_nonneg_left L (sqrt_nonneg (K:ℝ)),
    mul_nonneg (sqrt_nonneg (K:ℝ)) (show 0 ≤ A + (∫ u in ray, D K u * ω u) + E by
      rw [← identity]; positivity)]

end DuffieZhu.Triangular
