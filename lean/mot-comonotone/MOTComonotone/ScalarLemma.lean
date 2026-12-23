module

public import MOTComonotone.Defs

/-!
# The scalar inequality (Section 7)

For three pairs `(P i, Q i)` of finitely supported laws on `[0, 1]` with equal means,
`∑ i, (E[min(P i, Q (i+1))] - E[min(Q i, P (i+1))]) ≤ 1/4`.
-/

@[expose] public section

namespace MOTComonotone

noncomputable section

/-- `E[min(p, q)]` for independent `p ∼ P`, `q ∼ Q`. -/
def minMoment (P Q : ℝ →₀ ℝ) : ℝ := E P fun a => E Q fun b => min a b

theorem minMoment_comm (P Q : ℝ →₀ ℝ) : minMoment P Q = minMoment Q P := by
  unfold minMoment; rw [E_comm]; simp only [min_comm]

/-- The cyclic functional of the scalar lemma, with its six arguments displayed. -/
def cyc (P₀ Q₀ P₁ Q₁ P₂ Q₂ : ℝ →₀ ℝ) : ℝ :=
  (minMoment P₀ Q₁ - minMoment Q₀ P₁) + (minMoment P₁ Q₂ - minMoment Q₁ P₂)
    + (minMoment P₂ Q₀ - minMoment Q₂ P₀)

theorem cyc_rotate (P₀ Q₀ P₁ Q₁ P₂ Q₂ : ℝ →₀ ℝ) :
    cyc P₁ Q₁ P₂ Q₂ P₀ Q₀ = cyc P₀ Q₀ P₁ Q₁ P₂ Q₂ := by
  unfold cyc; ring

/-- Reversing the cycle and exchanging the two sides. -/
theorem cyc_reverse (P₀ Q₀ P₁ Q₁ P₂ Q₂ : ℝ →₀ ℝ) :
    cyc Q₂ P₂ Q₁ P₁ Q₀ P₀ = cyc P₀ Q₀ P₁ Q₁ P₂ Q₂ := by
  unfold cyc
  rw [minMoment_comm Q₂ P₁, minMoment_comm P₂ Q₁, minMoment_comm Q₁ P₀, minMoment_comm P₁ Q₀,
    minMoment_comm Q₀ P₂, minMoment_comm P₀ Q₂]
  ring

/-! ### Extreme-point reduction -/

theorem isUnitLaw_single {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsUnitLaw (Finsupp.single p 1) := by
  classical
  refine ⟨fun x => ?_, by simp, fun x hx => ?_⟩
  · rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · have := Finsupp.support_single_subset hx
    rw [Finset.mem_singleton] at this
    rwa [this]

theorem IsUnitLaw.mean_mem {P : ℝ →₀ ℝ} (hP : IsUnitLaw P) : mean P ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨E_nonneg hP.nonneg fun a ha => (hP.unit a ha).1, ?_⟩
  rw [← hP.total]
  exact E_mono hP.nonneg fun a ha => (hP.unit a ha).2

/-- A law with at most one support point is a Dirac mass at its mean. -/
theorem IsUnitLaw.eq_single {P : ℝ →₀ ℝ} (hP : IsUnitLaw P) (h : P.support.card ≤ 1) :
    P = Finsupp.single (mean P) 1 := by
  obtain ⟨a, p, hap⟩ := (Finsupp.card_support_le_one' (f := P)).mp h
  have h1 := hP.total
  rw [hap, E_single, mul_one] at h1
  have h2 : mean P = a := by rw [hap, mean, E_single, h1, one_mul]
  rw [h2, hap, h1]

/-- Move mass `s ≤ P a₁` from `a₁` to `a₂`. -/
theorem isUnitLaw_shift {P : ℝ →₀ ℝ} (hP : IsUnitLaw P) {a₁ a₂ s : ℝ} (h₁ : a₁ ∈ P.support)
    (h₂ : a₂ ∈ P.support) (hne : a₁ ≠ a₂) (hs : 0 ≤ s) (hsP : s ≤ P a₁) :
    IsUnitLaw (P + Finsupp.single a₂ s - Finsupp.single a₁ s) ∧
      (P + Finsupp.single a₂ s - Finsupp.single a₁ s).support ⊆ P.support ∧
      (s = P a₁ → (P + Finsupp.single a₂ s - Finsupp.single a₁ s).support ⊂ P.support) := by
  classical
  have hsub : (P + Finsupp.single a₂ s - Finsupp.single a₁ s).support ⊆ P.support := by
    intro x hx
    by_contra hxP
    have hx1 : a₁ ≠ x := fun h => hxP (h ▸ h₁)
    have hx2 : a₂ ≠ x := fun h => hxP (h ▸ h₂)
    rw [Finsupp.notMem_support_iff] at hxP
    simp [hx1.symm, hx2.symm, hxP] at hx
  refine ⟨⟨fun x => ?_, by simp [hP.total], fun x hx => hP.unit x (hsub hx)⟩, hsub, fun hEq => ?_⟩
  · have := hP.nonneg x
    simp only [sub_apply, add_apply, Finsupp.single_apply]
    by_cases h : a₁ = x
    · subst h; rw [ite_eq_right hne, ite_eq_left rfl]; linarith
    · rw [ite_eq_right (Ne.symm h)]; split_ifs <;> linarith
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => ?_⟩
    rw [← h] at h₁
    simp [hne, hEq] at h₁

/-- One step of the reduction, in a direction which does not decrease the functional. -/
theorem perturb {P Q : ℝ →₀ ℝ} (hP : IsUnitLaw P) (hQ : IsUnitLaw Q) (hm : mean P = mean Q)
    (f g : ℝ → ℝ) {a₁ a₂ b₁ b₂ u v : ℝ} (ha₁ : a₁ ∈ P.support) (ha₂ : a₂ ∈ P.support)
    (hb₁ : b₁ ∈ Q.support) (hb₂ : b₂ ∈ Q.support) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hu : 0 < u) (hv : 0 < v) (huv : u * (a₂ - a₁) = v * (b₂ - b₁))
    (hgain : 0 ≤ u * (f a₂ - f a₁) + v * (g b₂ - g b₁)) :
    ∃ P' Q', IsUnitLaw P' ∧ IsUnitLaw Q' ∧ mean P' = mean Q' ∧
      P'.support.card + Q'.support.card < P.support.card + Q.support.card ∧
      E P f + E Q g ≤ E P' f + E Q' g := by
  have hPa := pos_of_mem_support hP.nonneg ha₁
  have hQb := pos_of_mem_support hQ.nonneg hb₁
  -- the largest admissible step
  obtain ⟨ε, hε, hεP, hεQ, hex⟩ : ∃ ε : ℝ, 0 ≤ ε ∧ ε * u ≤ P a₁ ∧ ε * v ≤ Q b₁ ∧
      (ε * u = P a₁ ∨ ε * v = Q b₁) := by
    rcases le_total (P a₁ / u) (Q b₁ / v) with h | h
    · exact ⟨P a₁ / u, by positivity, by rw [div_mul_cancel₀ _ hu.ne'],
        by rwa [← le_div_iff₀ hv], Or.inl (div_mul_cancel₀ _ hu.ne')⟩
    · exact ⟨Q b₁ / v, by positivity, by rwa [← le_div_iff₀ hu],
        by rw [div_mul_cancel₀ _ hv.ne'], Or.inr (div_mul_cancel₀ _ hv.ne')⟩
  obtain ⟨lP, sP, tP⟩ := isUnitLaw_shift hP ha₁ ha₂ ha (by positivity : 0 ≤ ε * u) hεP
  obtain ⟨lQ, sQ, tQ⟩ := isUnitLaw_shift hQ hb₁ hb₂ hb (by positivity : 0 ≤ ε * v) hεQ
  refine ⟨_, _, lP, lQ, ?_, ?_, ?_⟩
  · unfold mean at hm ⊢
    simp only [E_sub, E_add, E_single]
    linear_combination hm + ε * huv
  · rcases hex with h | h
    · have := Finset.card_lt_card (tP h)
      have := Finset.card_le_card sQ
      omega
    · have := Finset.card_le_card sP
      have := Finset.card_lt_card (tQ h)
      omega
  · simp only [E_sub, E_add, E_single]
    nlinarith [mul_nonneg hε hgain]

/-- **Extreme-point reduction.** A functional `E_P f + E_Q g` of two laws of equal mean does not
decrease when passing to a suitable pair, one of which is a Dirac mass. -/
theorem extreme_reduction (f g : ℝ → ℝ) (P Q : ℝ →₀ ℝ) (hP : IsUnitLaw P) (hQ : IsUnitLaw Q)
    (hm : mean P = mean Q) :
    ∃ P' Q', IsUnitLaw P' ∧ IsUnitLaw Q' ∧ mean P' = mean Q' ∧
      (P' = Finsupp.single (mean P') 1 ∨ Q' = Finsupp.single (mean P') 1) ∧
      E P f + E Q g ≤ E P' f + E Q' g := by
  induction hN : P.support.card + Q.support.card using Nat.strong_induction_on
    generalizing P Q with
  | _ N ih =>
    by_cases h1 : P.support.card ≤ 1
    · exact ⟨P, Q, hP, hQ, hm, Or.inl (hP.eq_single h1), le_rfl⟩
    by_cases h2 : Q.support.card ≤ 1
    · exact ⟨P, Q, hP, hQ, hm, Or.inr (hm ▸ hQ.eq_single h2), le_rfl⟩
    obtain ⟨a₁, ha₁, a₂, ha₂, ha⟩ := Finset.one_lt_card.mp (not_le.mp h1)
    obtain ⟨b₁, hb₁, b₂, hb₂, hb⟩ := Finset.one_lt_card.mp (not_le.mp h2)
    wlog hal : a₁ < a₂ generalizing a₁ a₂
    · exact this a₂ ha₂ a₁ ha₁ ha.symm (lt_of_le_of_ne (not_lt.mp hal) ha.symm)
    wlog hbl : b₁ < b₂ generalizing b₁ b₂
    · exact this b₂ hb₂ b₁ hb₁ hb.symm (lt_of_le_of_ne (not_lt.mp hbl) hb.symm)
    have step : ∃ P' Q', IsUnitLaw P' ∧ IsUnitLaw Q' ∧ mean P' = mean Q' ∧
        P'.support.card + Q'.support.card < P.support.card + Q.support.card ∧
        E P f + E Q g ≤ E P' f + E Q' g := by
      rcases le_total 0 ((b₂ - b₁) * (f a₂ - f a₁) + (a₂ - a₁) * (g b₂ - g b₁)) with h | h
      · exact perturb hP hQ hm f g ha₁ ha₂ hb₁ hb₂ ha hb (sub_pos.mpr hbl) (sub_pos.mpr hal)
          (by ring) h
      · exact perturb hP hQ hm f g ha₂ ha₁ hb₂ hb₁ ha.symm hb.symm (sub_pos.mpr hbl)
          (sub_pos.mpr hal) (by ring) (by linarith)
    obtain ⟨P', Q', hP', hQ', hm', hlt, hle⟩ := step
    obtain ⟨P'', Q'', h1, h2, h3, h4, h5⟩ := ih _ (hN ▸ hlt) P' Q' hP' hQ' hm' rfl
    exact ⟨P'', Q'', h1, h2, h3, h4, hle.trans h5⟩

/-- The reduction applied at the first vertex of the cycle. -/
theorem cyc_reduce (P₀ Q₀ P₁ Q₁ P₂ Q₂ : ℝ →₀ ℝ) (hP : IsUnitLaw P₀) (hQ : IsUnitLaw Q₀)
    (hm : mean P₀ = mean Q₀) :
    ∃ P Q, IsUnitLaw P ∧ IsUnitLaw Q ∧ mean P = mean Q ∧
      (P = Finsupp.single (mean P) 1 ∨ Q = Finsupp.single (mean P) 1) ∧
      cyc P₀ Q₀ P₁ Q₁ P₂ Q₂ ≤ cyc P Q P₁ Q₁ P₂ Q₂ := by
  obtain ⟨P, Q, h1, h2, h3, h4, h5⟩ := extreme_reduction
    (fun a => E Q₁ (fun b => min a b) - E Q₂ (fun b => min a b))
    (fun a => E P₂ (fun b => min a b) - E P₁ (fun b => min a b)) P₀ Q₀ hP hQ hm
  refine ⟨P, Q, h1, h2, h3, h4, ?_⟩
  simp only [E_fsub] at h5
  have e : ∀ P Q, cyc P Q P₁ Q₁ P₂ Q₂ = (minMoment P Q₁ - minMoment P Q₂)
      + (minMoment Q P₂ - minMoment Q P₁) + (minMoment P₁ Q₂ - minMoment Q₁ P₂) := by
    intro P Q
    unfold cyc
    rw [minMoment_comm P₂ Q, minMoment_comm Q₂ P]; ring
  rw [e, e]
  unfold minMoment at *
  linarith

/-! ### Complementation -/

/-- The law of `1 - p`. -/
def compl (P : ℝ →₀ ℝ) : ℝ →₀ ℝ := P.mapDomain fun x => 1 - x

theorem IsUnitLaw.compl {P : ℝ →₀ ℝ} (hP : IsUnitLaw P) : IsUnitLaw (compl P) := by
  refine ⟨mapDomain_nonneg hP.nonneg, by simp [MOTComonotone.compl, hP.total], fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := exists_of_mem_mapDomain hx
  have := hP.unit a ha
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

theorem mean_compl {P : ℝ →₀ ℝ} (hP : IsUnitLaw P) : mean (compl P) = 1 - mean P := by
  unfold mean compl
  rw [E_mapDomain, E_fsub, hP.total]

theorem compl_single (p : ℝ) : compl (Finsupp.single p 1) = Finsupp.single (1 - p) 1 := by
  simp [compl]

theorem minMoment_compl {P Q : ℝ →₀ ℝ} (hP : IsUnitLaw P) (hQ : IsUnitLaw Q) :
    minMoment (compl P) (compl Q) = 1 - mean P - mean Q + minMoment P Q := by
  have key : ∀ a b : ℝ, min (1 - a) (1 - b) = 1 - a - b + min a b := by
    intro a b
    rcases le_total a b with h | h
    · rw [min_eq_right (by linarith), min_eq_left h]; ring
    · rw [min_eq_left (by linarith), min_eq_right h]; ring
  have inner : ∀ a : ℝ, E Q (fun b => 1 - a - b + min a b)
      = 1 - a - mean Q + E Q (fun b => min a b) := by
    intro a
    rw [E_fadd, E_fsub Q (fun _ => 1 - a), E_const_of_total hQ.total, mean]
  unfold minMoment compl
  simp only [E_mapDomain, key, inner]
  rw [E_fadd, E_fsub P (fun a => 1 - a), E_fsub P (fun _ => 1), hP.total,
    E_const_of_total hP.total]
  rfl

/-- The cyclic functional is invariant under complementation. -/
theorem cyc_compl {P₀ Q₀ P₁ Q₁ P₂ Q₂ : ℝ →₀ ℝ} (hP₀ : IsUnitLaw P₀) (hQ₀ : IsUnitLaw Q₀)
    (hP₁ : IsUnitLaw P₁) (hQ₁ : IsUnitLaw Q₁) (hP₂ : IsUnitLaw P₂) (hQ₂ : IsUnitLaw Q₂) :
    cyc (compl P₀) (compl Q₀) (compl P₁) (compl Q₁) (compl P₂) (compl Q₂)
      = cyc P₀ Q₀ P₁ Q₁ P₂ Q₂ := by
  unfold cyc
  rw [minMoment_compl hP₀ hQ₁, minMoment_compl hQ₀ hP₁, minMoment_compl hP₁ hQ₂,
    minMoment_compl hQ₁ hP₂, minMoment_compl hP₂ hQ₀, minMoment_compl hQ₂ hP₀]
  ring

/-! ### Pointwise affine bounds for differences of minima -/

/-- `min(t,c) - min(t,b) ≤ t (c-b)/c`. -/
theorem min_sub_le {b c t : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : 0 < c) (ht : 0 ≤ t) :
    min t c - min t b ≤ t * ((c - b) / c) := by
  rw [← mul_div_assoc, le_div_iff₀ hc]
  rcases le_total t b with h | h
  · rw [min_eq_left (h.trans hbc), min_eq_left h]; nlinarith
  rcases le_total t c with h' | h'
  · rw [min_eq_left h', min_eq_right h]; nlinarith
  · rw [min_eq_right h', min_eq_right h]; nlinarith

/-- `min(t,c) - min(t,a) ≥ (t-a)(c-a)/(1-a)`. -/
theorem le_min_sub {a c t : ℝ} (hac : a ≤ c) (hc : c ≤ 1) (ha : a < 1) (ht : t ≤ 1) :
    (t - a) * ((c - a) / (1 - a)) ≤ min t c - min t a := by
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  rcases le_total t a with h | h
  · rw [min_eq_left (h.trans hac), min_eq_left h]; nlinarith
  rcases le_total t c with h' | h'
  · rw [min_eq_left h', min_eq_right h]; nlinarith
  · rw [min_eq_right h', min_eq_right h]; nlinarith

theorem min_sub_le_sub {a b t : ℝ} (hab : a ≤ b) : min t b - min t a ≤ b - a := by
  rcases le_total t a with h | h
  · rw [min_eq_left (h.trans hab), min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith [min_le_right t b]

/-- Expectation of `min(·, c) - min(·, b)`. -/
def minDiff (P : ℝ →₀ ℝ) (c b : ℝ) : ℝ := E P fun t => min t c - min t b

theorem minDiff_le {P : ℝ →₀ ℝ} (hP : IsUnitLaw P) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c)
    (hc : 0 < c) : minDiff P c b ≤ mean P * ((c - b) / c) := by
  rw [mean, ← E_fmul_right]
  exact E_mono hP.nonneg fun t ht => min_sub_le hb hbc hc (hP.unit t ht).1

theorem le_minDiff {P : ℝ →₀ ℝ} (hP : IsUnitLaw P) {a c : ℝ} (hac : a ≤ c) (hc : c ≤ 1)
    (ha : a < 1) : (mean P - a) * ((c - a) / (1 - a)) ≤ minDiff P c a := by
  have : E P (fun t => (t - a) * ((c - a) / (1 - a))) = (mean P - a) * ((c - a) / (1 - a)) := by
    rw [E_fmul_right, E_fsub, E_const_of_total hP.total, mean]
  rw [← this]
  exact E_mono hP.nonneg fun t ht => le_min_sub hac hc ha (hP.unit t ht).2

theorem minDiff_le_sub {P : ℝ →₀ ℝ} (hP : IsUnitLaw P) {a b : ℝ} (hab : a ≤ b) :
    minDiff P b a ≤ b - a := by
  have : E P (fun _ => b - a) = b - a := by exact E_const_of_total hP.total _
  rw [← this]
  exact E_mono hP.nonneg fun t _ => min_sub_le_sub hab

theorem minDiff_nonneg {P : ℝ →₀ ℝ} (hP : IsUnitLaw P) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ minDiff P b a :=
  E_nonneg hP.nonneg fun _ _ => sub_nonneg.mpr (min_le_min_left _ hab)

theorem minDiff_swap (P : ℝ →₀ ℝ) (b c : ℝ) : minDiff P b c = -minDiff P c b := by
  simp only [minDiff, E_fsub]; ring

theorem minMoment_single_right (P : ℝ →₀ ℝ) (c : ℝ) :
    minMoment P (Finsupp.single c 1) = E P fun t => min t c := by
  simp [minMoment]

theorem minMoment_single_left (P : ℝ →₀ ℝ) (c : ℝ) :
    minMoment (Finsupp.single c 1) P = E P fun t => min t c := by
  rw [minMoment_comm, minMoment_single_right]

/-! ### Case I: the three Dirac masses are on the same side -/

/-- The algebraic core of Case I: the bound is affine in `b`, and the two endpoint slacks are the
squares `(c-2a)²/(4c)` and `(1+a-2c)²/(4(1-a))`. -/
theorem caseI_algebra {a b c : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 1)
    (hc : 0 < c) (ha : a < 1) :
    a * ((c - b) / c) - (b - a) * ((c - a) / (1 - a)) + (b - a) ≤ 1 / 4 := by
  have h1a : 0 < 1 - a := by linarith
  have hsq₁ : c / 4 - a * (c - a) / c = (c - 2 * a) ^ 2 / (4 * c) := by field_simp; ring
  have hsq₂ : (1 - a) / 4 - (c - a) * (1 - c) / (1 - a)
      = (1 + a - 2 * c) ^ 2 / (4 * (1 - a)) := by field_simp; ring
  have e₁ : a * (c - a) / c ≤ 1 / 4 := by
    have : 0 ≤ (c - 2 * a) ^ 2 / (4 * c) := by positivity
    linarith
  have e₂ : (c - a) * (1 - c) / (1 - a) ≤ 1 / 4 := by
    have : 0 ≤ (1 + a - 2 * c) ^ 2 / (4 * (1 - a)) := by positivity
    linarith
  rcases (hab.trans hbc).eq_or_lt with hac | hac
  · subst hac
    have : b = a := le_antisymm hbc hab
    subst this; norm_num
  · have hca : 0 < c - a := by linarith
    have key : a * ((c - b) / c) - (b - a) * ((c - a) / (1 - a)) + (b - a)
        = (c - b) / (c - a) * (a * (c - a) / c)
          + (b - a) / (c - a) * ((c - a) * (1 - c) / (1 - a)) := by
      field_simp; ring
    have w : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by field_simp; ring
    have w₁ : 0 ≤ (c - b) / (c - a) := div_nonneg (by linarith) hca.le
    have w₂ : 0 ≤ (b - a) / (c - a) := div_nonneg (by linarith) hca.le
    rw [key]
    nlinarith [mul_le_mul_of_nonneg_left e₁ w₁, mul_le_mul_of_nonneg_left e₂ w₂]

/-- Case I with the deterministic values in increasing order. -/
theorem caseI_sorted {A B C : ℝ →₀ ℝ} (hA : IsUnitLaw A) (hB : IsUnitLaw B) (hC : IsUnitLaw C)
    (hab : mean A ≤ mean B) (hbc : mean B ≤ mean C) :
    minDiff A (mean C) (mean B) + minDiff B (mean A) (mean C) + minDiff C (mean B) (mean A)
      ≤ 1 / 4 := by
  have ha := hA.mean_mem
  have hb := hB.mean_mem
  have hc := hC.mean_mem
  rw [minDiff_swap B]
  by_cases hdeg : 0 < mean C ∧ mean A < 1
  · obtain ⟨hc0, ha1⟩ := hdeg
    have h1 := minDiff_le hA hb.1 hbc hc0
    have h2 := le_minDiff hB (hab.trans hbc) hc.2 ha1
    have h3 := minDiff_le_sub hC hab
    have h4 := caseI_algebra ha.1 hab hbc hc.2 hc0 ha1
    linarith
  · have hEq : mean A = mean B ∧ mean B = mean C := by
      by_cases h : 0 < mean C
      · have h' : 1 ≤ mean A := by by_contra h'; exact hdeg ⟨h, not_le.mp h'⟩
        constructor <;> linarith [hb.2, hc.2]
      · constructor <;> linarith [ha.1, hb.1, hc.1]
    rw [hEq.1, hEq.2]
    simp [minDiff]

/-- `Dirac` at the mean of a law. -/
def dir (P : ℝ →₀ ℝ) : ℝ →₀ ℝ := Finsupp.single (mean P) 1

theorem isUnitLaw_dir {P : ℝ →₀ ℝ} (hP : IsUnitLaw P) : IsUnitLaw (dir P) :=
  isUnitLaw_single hP.mean_mem

theorem dir_compl {P : ℝ →₀ ℝ} (hP : IsUnitLaw P) : dir (compl P) = compl (dir P) := by
  rw [dir, dir, compl_single, mean_compl hP]

theorem cyc_dir_eq (A B C : ℝ →₀ ℝ) :
    cyc (dir A) A (dir B) B (dir C) C =
      minDiff A (mean C) (mean B) + minDiff B (mean A) (mean C) + minDiff C (mean B) (mean A) := by
  unfold cyc dir minDiff
  simp only [minMoment_single_left, minMoment_single_right, E_fsub]
  ring

/-- **Case I.** -/
theorem caseI {A B C : ℝ →₀ ℝ} (hA : IsUnitLaw A) (hB : IsUnitLaw B) (hC : IsUnitLaw C) :
    cyc (dir A) A (dir B) B (dir C) C ≤ 1 / 4 := by
  -- the increasing cyclic order
  have inc : ∀ {A B C : ℝ →₀ ℝ}, IsUnitLaw A → IsUnitLaw B → IsUnitLaw C →
      mean A ≤ mean B → mean B ≤ mean C → cyc (dir A) A (dir B) B (dir C) C ≤ 1 / 4 :=
    fun hA hB hC h1 h2 => by rw [cyc_dir_eq]; exact caseI_sorted hA hB hC h1 h2
  -- the decreasing cyclic order, by complementation
  have dec : ∀ {A B C : ℝ →₀ ℝ}, IsUnitLaw A → IsUnitLaw B → IsUnitLaw C →
      mean B ≤ mean A → mean C ≤ mean B → cyc (dir A) A (dir B) B (dir C) C ≤ 1 / 4 := by
    intro A B C hA hB hC h1 h2
    rw [← cyc_compl (isUnitLaw_dir hA) hA (isUnitLaw_dir hB) hB (isUnitLaw_dir hC) hC,
      ← dir_compl hA, ← dir_compl hB, ← dir_compl hC]
    exact inc hA.compl hB.compl hC.compl (by rw [mean_compl hA, mean_compl hB]; linarith)
      (by rw [mean_compl hC, mean_compl hB]; linarith)
  rcases le_total (mean A) (mean B) with h1 | h1 <;>
    rcases le_total (mean B) (mean C) with h2 | h2 <;>
    rcases le_total (mean A) (mean C) with h3 | h3
  · exact inc hA hB hC h1 h2
  · exact inc hA hB hC h1 h2
  · rw [← cyc_rotate]; exact dec hB hC hA h2 h3
  · rw [← cyc_rotate, ← cyc_rotate]; exact inc hC hA hB h3 h1
  · rw [← cyc_rotate, ← cyc_rotate]; exact dec hC hA hB h3 h1
  · rw [← cyc_rotate]; exact inc hB hC hA h2 h3
  · exact dec hA hB hC h1 h2
  · exact dec hA hB hC h1 h2

/-! ### Case II: Dirac masses on both sides -/

/-- The boxed affine bound `H(z) - d (z - b) ≤ 1/4` on the whole unit interval. -/
theorem boxed_bound {B C : ℝ →₀ ℝ} (hB : IsUnitLaw B) (hC : IsUnitLaw C)
    (hbc : mean B ≤ mean C) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    minDiff B (mean C) z + minDiff C z (mean B) - (mean C - mean B) * (z - mean B) ≤ 1 / 4 := by
  have hb := hB.mean_mem
  have hc := hC.mean_mem
  obtain ⟨hz0, hz1⟩ := hz
  rcases hc.1.eq_or_lt with hc0 | hc0
  · -- `c = 0`, so `b = 0`
    have hb0 : mean B = 0 := le_antisymm (hc0 ▸ hbc) hb.1
    have h1 : minDiff B (mean C) z ≤ 0 := by
      rw [minDiff_swap]; linarith [minDiff_nonneg hB (hc0 ▸ hz0 : mean C ≤ z)]
    have h2 : minDiff C z (mean B) ≤ 0 := by
      rcases hz0.eq_or_lt with h | h
      · rw [hb0, ← h]; simp [minDiff]
      · have := minDiff_le hC hb.1 (hb0 ▸ hz0) h
        rwa [← hc0, zero_mul] at this
    have h3 : (mean C - mean B) * (z - mean B) = 0 := by
      rw [show mean C = 0 from hc0.symm, hb0]; ring
    linarith
  set b := mean B
  set c := mean C
  rcases le_total z b with hzb | hzb
  · -- `0 ≤ z ≤ b`
    have h1 := minDiff_le hB hz0 (hzb.trans hbc) hc0
    rcases hz1.eq_or_lt with h | h
    · have hb1 : b = 1 := by linarith [hb.2]
      have hc1 : c = 1 := by linarith [hc.2]
      rw [hb1, hc1, h]; simp [minDiff]
    have h2 := le_minDiff hC hzb hb.2 h
    rw [minDiff_swap C]
    have h1z : 0 < 1 - z := by linarith
    have key : b * (1 - c) + (c - b) * z
        - (b * ((c - z) / c) - (c - z) * ((b - z) / (1 - z)))
        = b * (1 - c) ^ 2 * z / c + (1 - b) * (1 - c) * z ^ 2 / (1 - z) := by
      field_simp; ring
    have pos : 0 ≤ b * (1 - c) ^ 2 * z / c + (1 - b) * (1 - c) * z ^ 2 / (1 - z) := by
      have := hb.1
      have : 0 ≤ 1 - b := by linarith [hb.2]
      have : 0 ≤ 1 - c := by linarith [hc.2]
      positivity
    nlinarith [sq_nonneg (b - 1 / 2)]
  rcases le_total z c with hzc | hzc
  · -- `b ≤ z ≤ c`
    have h1 := minDiff_le hB hz0 hzc hc0
    have h2 := minDiff_le_sub hC hzb
    have key : b * ((c - z) / c) + (z - b) = (c - b) * (z / c) := by field_simp; ring
    have hr : z / c ≤ 1 := (div_le_one hc0).mpr hzc
    have hzr : z / c * c = z := div_mul_cancel₀ _ hc0.ne'
    have hd : 0 ≤ c - b := by linarith
    have hc1 := hc.2
    -- the slope of the affine upper bound in `z` is nonnegative
    have h3 : (c - b) * (z / c) - (c - b) * (z - b) ≤ (c - b) * (1 - (c - b)) := by
      have : 0 ≤ (c - b) * ((1 - z / c) * (1 - c)) :=
        mul_nonneg hd (mul_nonneg (by linarith) (by linarith))
      nlinarith
    nlinarith [sq_nonneg (c - b - 1 / 2)]
  · -- `c ≤ z ≤ 1`
    have hz' : 0 < z := lt_of_lt_of_le hc0 hzc
    have h1 := minDiff_nonneg hB hzc
    have h2 := minDiff_le hC hb.1 hzb hz'
    rw [minDiff_swap B]
    have key : (z - b) * (1 - z + b) - (c * ((z - b) / z) - (c - b) * (z - b))
        = (z - b) * (1 - z) * (z - c) / z := by field_simp; ring
    have pos : 0 ≤ (z - b) * (1 - z) * (z - c) / z :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hz'.le
    nlinarith [sq_nonneg (z - b - 1 / 2)]

/-- **Case II**, in the labelling of the paper: positive pairs `(a,b), (B,c), (C,A)`, negative
pairs `(A,B), (b,C), (c,a)`, first when `b ≤ c`. -/
theorem caseII_le {A B C : ℝ →₀ ℝ} (hA : IsUnitLaw A) (hB : IsUnitLaw B) (hC : IsUnitLaw C)
    (hbc : mean B ≤ mean C) :
    cyc (dir A) A B (dir B) C (dir C) ≤ 1 / 4 := by
  have e : cyc (dir A) A B (dir B) C (dir C) =
      (min (mean B) (mean A) - min (mean C) (mean A))
        + E A (fun z => minDiff B (mean C) z + minDiff C z (mean B)) := by
    have h1 : minMoment A B = E A (fun z => E B fun t => min t z) := by
      unfold minMoment; simp only [min_comm]
    have h2 : minMoment C A = E A (fun z => E C fun t => min t z) := by
      rw [minMoment_comm]; unfold minMoment; simp only [min_comm]
    unfold cyc
    rw [h1, h2]
    unfold dir minDiff
    simp only [minMoment_single_left, minMoment_single_right, E_fsub, E_fadd, E_single, one_mul,
      E_const_of_total hA.total]
    rw [min_comm (mean B) (mean A)]
    ring
  have hbox : E A (fun z => minDiff B (mean C) z + minDiff C z (mean B))
      ≤ 1 / 4 + (mean C - mean B) * (mean A - mean B) := by
    have : E A (fun z => 1 / 4 + (mean C - mean B) * (z - mean B))
        = 1 / 4 + (mean C - mean B) * (mean A - mean B) := by
      rw [E_fadd, E_fmul, E_fsub, E_const_of_total hA.total, E_const_of_total hA.total]
      rfl
    rw [← this]
    exact E_mono hA.nonneg fun z hz => by linarith [boxed_bound hB hC hbc (hA.unit z hz)]
  rw [e]
  have ha := hA.mean_mem
  have hb := hB.mean_mem
  have hc := hC.mean_mem
  rcases le_total (mean A) (mean B) with h | h
  · rw [min_eq_right h, min_eq_right (h.trans hbc)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr h)]
  rcases le_total (mean A) (mean C) with h' | h'
  · rw [min_eq_left h, min_eq_right h']
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith [hb.1, hc.2] :
      0 ≤ 1 - (mean C - mean B))]
  · rw [min_eq_left h, min_eq_left h']
    nlinarith [mul_nonneg (sub_nonneg.mpr hbc) (by linarith [ha.2, hb.1] :
      0 ≤ 1 - (mean A - mean B))]

theorem caseII {A B C : ℝ →₀ ℝ} (hA : IsUnitLaw A) (hB : IsUnitLaw B) (hC : IsUnitLaw C) :
    cyc (dir A) A B (dir B) C (dir C) ≤ 1 / 4 := by
  rcases le_total (mean B) (mean C) with h | h
  · exact caseII_le hA hB hC h
  · rw [← cyc_compl (isUnitLaw_dir hA) hA hB (isUnitLaw_dir hB) hC (isUnitLaw_dir hC),
      ← dir_compl hA, ← dir_compl hB, ← dir_compl hC]
    exact caseII_le hA.compl hB.compl hC.compl (by rw [mean_compl hC, mean_compl hB]; linarith)

/-! ### The scalar lemma -/

/-- The scalar lemma for six displayed laws. -/
theorem cyc_le_quarter {P₀ Q₀ P₁ Q₁ P₂ Q₂ : ℝ →₀ ℝ} (hP₀ : IsUnitLaw P₀) (hQ₀ : IsUnitLaw Q₀)
    (hP₁ : IsUnitLaw P₁) (hQ₁ : IsUnitLaw Q₁) (hP₂ : IsUnitLaw P₂) (hQ₂ : IsUnitLaw Q₂)
    (h₀ : mean P₀ = mean Q₀) (h₁ : mean P₁ = mean Q₁) (h₂ : mean P₂ = mean Q₂) :
    cyc P₀ Q₀ P₁ Q₁ P₂ Q₂ ≤ 1 / 4 := by
  obtain ⟨A, A', hA, hA', mA, dA, lA⟩ := cyc_reduce P₀ Q₀ P₁ Q₁ P₂ Q₂ hP₀ hQ₀ h₀
  obtain ⟨B, B', hB, hB', mB, dB, lB⟩ := cyc_reduce P₁ Q₁ P₂ Q₂ A A' hP₁ hQ₁ h₁
  obtain ⟨C, C', hC, hC', mC, dC, lC⟩ := cyc_reduce P₂ Q₂ A A' B B' hP₂ hQ₂ h₂
  rw [cyc_rotate A A' P₁ Q₁ P₂ Q₂] at lB
  rw [cyc_rotate B B' P₂ Q₂ A A'] at lC
  refine (lA.trans lB).trans (lC.trans ?_)
  rw [cyc_rotate B B' C C' A A', cyc_rotate A A' B B' C C']
  have dA : A = dir A' ∨ A' = dir A := by rwa [dir, dir, ← mA]
  have dB : B = dir B' ∨ B' = dir B := by rwa [dir, dir, ← mB]
  have dC : C = dir C' ∨ C' = dir C := by rwa [dir, dir, ← mC]
  rcases dA with dA | dA <;> rcases dB with dB | dB <;> rcases dC with dC | dC <;>
    rw [dA, dB, dC]
  · exact caseI hA' hB' hC'
  · rw [← cyc_reverse]; exact caseII hC hB' hA'
  · rw [← cyc_rotate, ← cyc_rotate, ← cyc_reverse]; exact caseII hB hA' hC'
  · exact caseII hA' hB hC
  · rw [← cyc_rotate, ← cyc_reverse]; exact caseII hA hC' hB'
  · rw [← cyc_rotate]; exact caseII hB' hC hA
  · rw [← cyc_rotate, ← cyc_rotate]; exact caseII hC' hA hB
  · rw [← cyc_reverse]; exact caseI hC hB hA

/-- **The scalar lemma.** Indices are cyclic in `Fin 3`. -/
theorem scalar_lemma (P Q : Fin 3 → ℝ →₀ ℝ) (hP : ∀ i, IsUnitLaw (P i))
    (hQ : ∀ i, IsUnitLaw (Q i)) (hm : ∀ i, mean (P i) = mean (Q i)) :
    ∑ i, (minMoment (P i) (Q (i + 1)) - minMoment (Q i) (P (i + 1))) ≤ 1 / 4 := by
  have := cyc_le_quarter (hP 0) (hQ 0) (hP 1) (hQ 1) (hP 2) (hQ 2) (hm 0) (hm 1) (hm 2)
  rw [Fin.sum_univ_three]
  exact this

end

end MOTComonotone
