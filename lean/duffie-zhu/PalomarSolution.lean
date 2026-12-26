module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import DuffieZhu

/-!
# Central Clearing Without Normality: Palomar solution

Author: James Kurz, independent researcher (ORCID 0009-0005-1784-7675).

Discharges the 20 statements of `PalomarChallenge` from the `DuffieZhu` library with explicit
terms. The definitions repeat those of the challenge.
-/

@[expose] public noncomputable section

namespace PalomarDuffieZhu

open Real MeasureTheory Set

/-! ### Self-contained definitions -/

/-- `E|X₁ + ⋯ + X_m|` for independent copies of a variable with law `μ`. -/
def mom (μ : Measure ℝ) (m : ℕ) : ℝ :=
  ∫ x : Fin m → ℝ, |∑ i, x i| ∂(Measure.pi fun _i => μ)

/-- Twice the expected exposure saved when one of `K` equally weighted classes is cleared in a
complete network with `M` other dealers. -/
def gain (μ : Measure ℝ) (K M : ℕ) : ℝ := (M : ℝ) * (mom μ K - mom μ (K-1)) - mom μ M

/-- The characteristic function of a symmetric law. -/
def cf (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x, cos (t*x) ∂μ

/-- The uniform probability law on `[-1,1]`. -/
def uniformLaw : Measure ℝ := (2 : ENNReal)⁻¹ • volume.restrict (Icc (-1) 1)

/-- The law of `U * Y` for `U` uniform on `[-1,1]` and an independent `Y` with law `ν`. -/
def unimodalLaw (ν : Measure ℝ) : Measure ℝ := (uniformLaw.prod ν).map fun p => p.1 * p.2

/-- A probability law on `[0,∞)` with mean in `(0,∞)`. -/
def IsMixing (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, 0 ≤ y) ∧ Integrable (fun y : ℝ => y) ν ∧ 0 < ∫ y, y ∂ν

/-- Nondegenerate symmetric unimodal laws with finite mean, in Khintchine form. -/
def IsUnimodalLaw (μ : Measure ℝ) : Prop := ∃ ν, IsMixing ν ∧ μ = unimodalLaw ν

/-- Nondegenerate symmetric laws with finite mean. -/
def IsSymmetricLaw (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ.map (fun x => -x) = μ ∧ Integrable (fun x : ℝ => |x|) μ ∧
    0 < ∫ x, |x| ∂μ

/-- Twice the exposure saved when the cleared class has weight `w₀` and the others weights `w`. -/
def weightedGain (μ : Measure ℝ) {n : ℕ} (w₀ : ℝ) (w : Fin n → ℝ) (M : ℕ) : ℝ :=
  (M:ℝ)*((∫ x : Fin (n+1) → ℝ, |w₀*x 0 + ∑ j, w j*x j.succ| ∂(Measure.pi fun _i => μ))
    - ∫ x : Fin n → ℝ, |∑ j, w j*x j| ∂(Measure.pi fun _i => μ))
    - ∫ x : Fin M → ℝ, |∑ j, w₀*x j| ∂(Measure.pi fun _i => μ)

/-- The law of one bilateral position `γ (F_i - F_j) + η Z_ij`. -/
def pairLaw (γ η : ℝ) (μF μZ : Measure ℝ) : Measure ℝ :=
  (μF.prod (μF.prod μZ)).map fun p => γ*(p.1 - p.2.1) + η*p.2.2

/-- `E|∑_j (γ (F_i - F_j) + η Z_ij)|`: the cleared position of dealer `i` against `M` others. -/
def clearedFactor (γ η : ℝ) (μF μZ : Measure ℝ) (M : ℕ) : ℝ :=
  ∫ p : ℝ × (Fin M → ℝ × ℝ), |∑ j, (γ*(p.1 - (p.2 j).1) + η*(p.2 j).2)|
    ∂(μF.prod (Measure.pi fun _i => μF.prod μZ))

/-- Twice the exposure saved in the model with a common factor across dealers. -/
def factorGain (γ η : ℝ) (μF μZ : Measure ℝ) (K M : ℕ) : ℝ :=
  (M:ℝ)*(mom (pairLaw γ η μF μZ) K - mom (pairLaw γ η μF μZ) (K-1)) - clearedFactor γ η μF μZ M

/-! ### Translation to the library's bundled hypotheses -/

theorem mixing_iff {ν : Measure ℝ} : IsMixing ν ↔ DuffieZhu.IsMixing ν :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem unimodal_iff {μ : Measure ℝ} : IsUnimodalLaw μ ↔ DuffieZhu.IsUnimodalLaw μ :=
  ⟨fun ⟨ν, a, b⟩ => ⟨ν, mixing_iff.mp a, b⟩, fun ⟨ν, a, b⟩ => ⟨ν, mixing_iff.mpr a, b⟩⟩

/-! ### The model and its Fourier form -/

/-- `mom` is the absolute moment of any independent family with common law `μ`. -/
theorem mom_of_iid {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [hP : IsProbabilityMeasure P]
    {μ : Measure ℝ} {m : ℕ} {X : Fin m → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : ProbabilityTheory.iIndepFun X P) (hlaw : ∀ i, P.map (X i) = μ) :
    ∫ ω, |∑ i, X i ω| ∂P = mom μ m :=
  DuffieZhu.mom_of_iid hX hind hlaw

/-- The Fourier comparison, for every symmetric law with finite mean. -/
theorem gain_fourier {μ : Measure ℝ} (h : IsSymmetricLaw μ) {K : ℕ} (hk : 1 ≤ K) (M : ℕ) :
    IntegrableOn (fun t => ((M:ℝ)*cf μ t^(K-1)*(1 - cf μ t) - (1 - cf μ t^M))/t^2) (Ioi 0) ∧
      ∫ t in Ioi (0:ℝ), ((M:ℝ)*cf μ t^(K-1)*(1 - cf μ t) - (1 - cf μ t^M))/t^2 =
        π/2*gain μ K M :=
  letI := h.1
  DuffieZhu.gain_fourier h.2.1 h.2.2.1 hk M

/-- The saving per dealer is nondecreasing in the number of dealers. -/
theorem gain_mono {μ : Measure ℝ} (h : IsSymmetricLaw μ) (K : ℕ) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) : gain μ K m / m ≤ gain μ K n / n :=
  letI := h.1
  DuffieZhu.gain_mono h.2.1 h.2.2.1 K hm hmn

/-- For even `K` no symmetric law gains when `M ≤ 2K-1`. -/
theorem even_gain_nonpos {μ : Measure ℝ} (h : IsSymmetricLaw μ) {K M : ℕ} (hk : 2 ≤ K)
    (he : Even K) (hm : 1 ≤ M) (hM : M ≤ 2*K-1) : gain μ K M ≤ 0 :=
  letI := h.1
  DuffieZhu.general_even_gain_nonpos h.2.1 h.2.2.1 hk he hm hM

/-! ### The unimodal class -/

/-- Every law in the class is a nondegenerate symmetric law with finite mean. -/
theorem unimodal_isSymmetric {μ : Measure ℝ} (h : IsUnimodalLaw μ) : IsSymmetricLaw μ :=
  let s := (unimodal_iff.mp h).isSymLaw
  ⟨s.prob, s.symm, s.integrable, s.nondeg⟩

/-- Khintchine: an even density, nonincreasing on `(0,∞)`, with finite mean is in the class. -/
theorem density_isUnimodal {f : ℝ → ℝ} (hfm : Measurable f) (hfe : ∀ x, f (-x) = f x)
    (hfa : AntitoneOn f (Ioi 0))
    (hp : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)))
    (hm : Integrable (fun x : ℝ => |x|) (volume.withDensity fun x => ENNReal.ofReal (f x))) :
    IsUnimodalLaw (volume.withDensity fun x => ENNReal.ofReal (f x)) :=
  unimodal_iff.mpr (DuffieZhu.density_isUnimodal hfm hfe hfa hp hm)

/-- Centered nondegenerate Gaussian laws are in the class. -/
theorem gaussian_isUnimodal {v : NNReal} (hv : v ≠ 0) :
    IsUnimodalLaw (ProbabilityTheory.gaussianReal 0 v) :=
  unimodal_iff.mpr (DuffieZhu.gaussian_isUnimodal hv)

/-- The characteristic function of `U * Y` is `E sinc(tY)`. -/
theorem unimodal_cf {ν : Measure ℝ} (h : IsMixing ν) (t : ℝ) :
    cf (unimodalLaw ν) t = ∫ y, sinc (t*y) ∂ν :=
  DuffieZhu.unimodal_cf (mixing_iff.mp h) t

/-- A global floor for sinc, sharp to four digits. -/
theorem sinc_floor (z : ℝ) : -(1087/5000) ≤ sinc z :=
  DuffieZhu.sinc_floor z

/-- The floor passes to every symmetric unimodal law. -/
theorem unimodal_cf_floor {ν : Measure ℝ} (h : IsMixing ν) (t : ℝ) :
    -0.2174 ≤ cf (unimodalLaw ν) t :=
  DuffieZhu.unimodal_cf_floor (mixing_iff.mp h) t

/-! ### Exact dealer thresholds, equal weights -/

/-- Sufficiency for three or more classes, with no certificate hypotheses. -/
theorem unimodal_clearing {μ : Measure ℝ} (h : IsUnimodalLaw μ) {K M : ℕ} (hk : 3 ≤ K)
    (hm : 4*K-1 ≤ M) : 0 < gain μ K M :=
  DuffieZhu.unimodal_clearing (unimodal_iff.mp h) hk hm

/-- Sufficiency for two classes. -/
theorem unimodal_clearing_two {μ : Measure ℝ} (h : IsUnimodalLaw μ) {M : ℕ} (hm : 8 ≤ M) :
    0 < gain μ 2 M :=
  DuffieZhu.unimodal_clearing_two (unimodal_iff.mp h) hm

/-- The uniform law fails at the Gaussian count `4K-2` for every `K ≥ 3`. -/
theorem uniform_fails {K : ℕ} (hk : 3 ≤ K) : gain uniformLaw K (4*K-2) < 0 :=
  DuffieZhu.uniform_fails hk

/-- The uniform law fails at `(K, M) = (2, 7)`. -/
theorem uniform_two_seven : gain uniformLaw 2 7 < 0 :=
  DuffieZhu.uniform_two_seven

/-- **The exact threshold for `K ≥ 3` is `4K-1` other dealers.** -/
theorem unimodal_threshold {K : ℕ} (hk : 3 ≤ K) (M : ℕ) :
    (∀ μ, IsUnimodalLaw μ → 0 < gain μ K M) ↔ 4*K-1 ≤ M :=
  ⟨fun h => (DuffieZhu.unimodal_threshold hk M).mp fun μ hμ => h μ (unimodal_iff.mpr hμ),
    fun h μ hμ => (DuffieZhu.unimodal_threshold hk M).mpr h μ (unimodal_iff.mp hμ)⟩

/-- **The exact threshold for `K = 2` is eight other dealers.** -/
theorem unimodal_threshold_two (M : ℕ) :
    (∀ μ, IsUnimodalLaw μ → 0 < gain μ 2 M) ↔ 8 ≤ M :=
  ⟨fun h => (DuffieZhu.unimodal_threshold_two M).mp fun μ hμ => h μ (unimodal_iff.mpr hμ),
    fun h μ hμ => (DuffieZhu.unimodal_threshold_two M).mpr h μ (unimodal_iff.mp hμ)⟩

/-! ### Unequal weights and common factors -/

/-- With two counterparties, `∑ √|w j / w₀| ≤ 1/2` suffices for every symmetric law. -/
theorem two_counterparty_clearing {μ : Measure ℝ} (h : IsSymmetricLaw μ) {n : ℕ} {w₀ : ℝ}
    (h0 : w₀ ≠ 0) (w : Fin n → ℝ) (hw : ∑ j, √|w j/w₀| ≤ 1/2) : 0 < weightedGain μ w₀ w 2 :=
  letI := h.1
  DuffieZhu.two_counterparty_clearing h.2.1 h.2.2.1 h.2.2.2 h0 w hw

/-- Every count below `1 + 2 ∑ √|w j / w₀|` fails for a bounded symmetric unimodal law. -/
theorem rare_scales_failure {n : ℕ} {w₀ : ℝ} (h0 : w₀ ≠ 0) (w : Fin n → ℝ) {M : ℕ}
    (hM : 1 ≤ M) (hL : (M:ℝ) < 1 + 2*∑ j, √|w j/w₀|) :
    ∃ μ, IsUnimodalLaw μ ∧ (∃ C, ∀ᵐ x ∂μ, |x| ≤ C) ∧ weightedGain μ w₀ w M < 0 :=
  let ⟨μ, a, b, c⟩ := DuffieZhu.rare_scales_failure h0 w hM hL
  ⟨μ, unimodal_iff.mpr a, b, c⟩

/-- **The exact criterion for two counterparties with arbitrary weights.** -/
theorem two_counterparty_threshold {n : ℕ} {w₀ : ℝ} (h0 : w₀ ≠ 0) (w : Fin n → ℝ) :
    (∀ μ, IsUnimodalLaw μ → 0 < weightedGain μ w₀ w 2) ↔ ∑ j, √|w j/w₀| ≤ 1/2 :=
  ⟨fun h => (DuffieZhu.two_counterparty_threshold h0 w).mp fun μ hμ => h μ (unimodal_iff.mpr hμ),
    fun h μ hμ => (DuffieZhu.two_counterparty_threshold h0 w).mpr h μ (unimodal_iff.mp hμ)⟩

/-- **A common factor across dealers removes every finite guarantee.** One pair of bounded
unit-variance unimodal laws fails at every dealer count. -/
theorem common_factor_impossibility {γ : ℝ} (hγ : γ ≠ 0) (η : ℝ) {K : ℕ} (hk : 2 ≤ K) :
    ∃ μF μZ : Measure ℝ, IsUnimodalLaw μF ∧ IsUnimodalLaw μZ ∧
      (∃ C, (∀ᵐ x ∂μF, |x| ≤ C) ∧ ∀ᵐ x ∂μZ, |x| ≤ C) ∧
      ∫ x, x^2 ∂μF = 1 ∧ ∫ x, x^2 ∂μZ = 1 ∧
      ∀ M : ℕ, 1 ≤ M → factorGain γ η μF μZ K M < 0 :=
  let ⟨μF, μZ, a, b, c⟩ := DuffieZhu.common_factor_impossibility hγ η hk
  ⟨μF, μZ, unimodal_iff.mpr a, unimodal_iff.mpr b, c⟩

end PalomarDuffieZhu
