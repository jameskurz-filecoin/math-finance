module

public import MOTComonotone.Kernel
public import MOTComonotone.Coupling
public import MOTComonotone.ScalarLemma
public import MOTComonotone.TwoAssetReduction

/-!
# Gluing three pair laws into one three-asset law (Sections 4 and 6)

Pairs are indexed cyclically by `i : Fin 3`, the `i`-th pair being `(i, i + 1)`.
-/

@[expose] public section

namespace MOTComonotone

noncomputable section

/-! ### Layer moments -/

theorem tail_mem {P : ℝ →₀ ℝ} (hP : IsUnitLaw P) (t : ℝ) : tail P t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨E_nonneg hP.nonneg fun _ _ => by split_ifs <;> norm_num, ?_⟩
  rw [← hP.total]
  exact E_mono hP.nonneg fun _ _ => by split_ifs <;> norm_num

/-- The law of `P((T, ∞))` when the threshold `T` has law `D`. -/
def tailLaw (D P : ℝ →₀ ℝ) : ℝ →₀ ℝ := D.mapDomain (tail P)

theorem layerMoment_eq_minMoment (D P Q : ℝ →₀ ℝ) :
    layerMoment D P Q = minMoment (tailLaw D P) (tailLaw D Q) := by
  simp only [layerMoment, minMoment, tailLaw, E_mapDomain]

theorem isUnitLaw_tailLaw {S : Finset ℝ} {D P : ℝ →₀ ℝ} (hD : IsLayer S D) (hP : IsUnitLaw P) :
    IsUnitLaw (tailLaw D P) := by
  refine ⟨mapDomain_nonneg hD.nonneg, by rw [tailLaw, E_mapDomain, hD.total], fun x hx => ?_⟩
  obtain ⟨t, -, rfl⟩ := exists_of_mem_mapDomain hx
  exact tail_mem hP t

/-- Layer integration: the mean of the random tail is the mean of the law. -/
theorem mean_tailLaw {S : Finset ℝ} {D P : ℝ →₀ ℝ} (hD : IsLayer S D) (hPS : P.support ⊆ S) :
    mean (tailLaw D P) = mean P := by
  rw [mean, tailLaw, E_mapDomain]
  unfold tail
  rw [E_comm]
  exact E_congr fun y hy => hD.layer y (hPS hy)

theorem tail_half (P Q : ℝ →₀ ℝ) (t : ℝ) :
    tail ((1 / 2 : ℝ) • (P + Q)) t = (tail P t + tail Q t) / 2 := by
  unfold tail; rw [E_smul, E_add]; ring

/-- Joint concavity of the layer moment, for equal-weight mixtures. -/
theorem layerMoment_half {S : Finset ℝ} {D : ℝ →₀ ℝ} (hD : IsLayer S D) (P Q P' Q' : ℝ →₀ ℝ) :
    (layerMoment D P Q' + layerMoment D Q P') / 2 ≤
      layerMoment D ((1 / 2 : ℝ) • (P + Q)) ((1 / 2 : ℝ) • (P' + Q')) := by
  have e : (layerMoment D P Q' + layerMoment D Q P') / 2 =
      E D fun t => E D fun v =>
        1 / 2 * (min (tail P t) (tail Q' v) + min (tail Q t) (tail P' v)) := by
    unfold layerMoment
    simp only [E_fmul, E_fadd]; ring
  rw [e]
  refine E_mono hD.nonneg fun t _ => E_mono hD.nonneg fun v _ => ?_
  rw [tail_half, tail_half]
  refine le_min ?_ ?_
  · linarith [min_le_left (tail P t) (tail Q' v), min_le_left (tail Q t) (tail P' v)]
  · linarith [min_le_right (tail P t) (tail Q' v), min_le_right (tail Q t) (tail P' v)]

/-! ### Mixing at one rank -/

/-- At one common quantile interval: from the three terminal pair laws `κ i` of mean
`(x i, x (i+1))` build a three-asset terminal law whose `i`-th marginal is the equal mixture of the
two available laws of asset `i`, losing at most `1/8`. -/
theorem mix_at_rank (κ : Fin 3 → (Fin 2 → ℝ) →₀ ℝ) (hκ : ∀ i, IsPairLaw (κ i)) (x : Fin 3 → ℝ)
    (h0 : ∀ i, E (κ i) (fun y => y 0) = x i) (h1 : ∀ i, E (κ i) (fun y => y 1) = x (i + 1)) :
    ∃ R : (Fin 3 → ℝ) →₀ ℝ, (∀ y, 0 ≤ R y) ∧
      (∀ i (f : ℝ → ℝ), E R (fun y => f (y i)) =
        (E (κ i) (fun y => f (y 0)) + E (κ (i + 2)) fun y => f (y 1)) / 2) ∧
      ∑ i, E (κ i) (fun y => y 0 * y 1) - 1 / 8 ≤ E R payoff := by
  classical
  have hi : ∀ i : Fin 3, i + 1 + 2 = i := by decide
  have hi' : ∀ i : Fin 3, i + 2 + 1 = i := by decide
  let P : Fin 3 → ℝ →₀ ℝ := fun i => (κ i).mapDomain fun y => y 0
  let Q : Fin 3 → ℝ →₀ ℝ := fun i => (κ (i + 2)).mapDomain fun y => y 1
  have uni : ∀ i (j : Fin 2), IsUnitLaw ((κ i).mapDomain fun y => y j) := fun i j => by
    refine ⟨mapDomain_nonneg (hκ i).nonneg, by rw [E_mapDomain, (hκ i).total], fun a ha => ?_⟩
    obtain ⟨y, hy, rfl⟩ := exists_of_mem_mapDomain ha
    exact (hκ i).unit y hy j
  have hP : ∀ i, IsUnitLaw (P i) := fun i => uni i 0
  have hQ : ∀ i, IsUnitLaw (Q i) := fun i => uni (i + 2) 1
  have mP : ∀ i, mean (P i) = x i := fun i => by rw [mean, E_mapDomain, h0]
  have mQ : ∀ i, mean (Q i) = x i := fun i => by rw [mean, E_mapDomain, h1, hi']
  let R' : Fin 3 → ℝ →₀ ℝ := fun i => (1 / 2 : ℝ) • (P i + Q i)
  -- a common layer law
  let S : Finset ℝ := Finset.univ.biUnion fun i => (P i).support ∪ (Q i).support
  have hPS : ∀ i, (P i).support ⊆ S := fun i a ha =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ ha⟩
  have hQS : ∀ i, (Q i).support ⊆ S := fun i a ha =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ ha⟩
  obtain ⟨D, hD⟩ := exists_isLayer S fun a ha => by
    obtain ⟨i, -, h⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_union.mp h).elim ((hP i).unit a) ((hQ i).unit a)
  -- common quantile coupling of the mixed laws
  obtain ⟨R, hR, hchain, hmarg⟩ := exists_chain_coupling R'
    (fun i a => by
      simp only [R', smul_apply, add_apply, smul_eq_mul]
      have := (hP i).nonneg a; have := (hQ i).nonneg a
      positivity) 1
    (fun i => by simp only [R', E_smul, E_add, (hP i).total, (hQ i).total]; norm_num)
  have hRS : ∀ i, ∀ y ∈ R.support, y i ∈ S := fun i y hy => by
    have := mem_support_mapDomain (g := fun y : Fin 3 → ℝ => y i) hR hy
    rw [hmarg i] at this
    exact (Finset.mem_union.mp (Finsupp.support_add (Finsupp.support_smul this))).elim
      (fun h => hPS i h) (fun h => hQS i h)
  refine ⟨R, hR, fun i f => ?_, ?_⟩
  · rw [← E_mapDomain (fun y : Fin 3 → ℝ => y i) R f, hmarg i]
    simp only [R', P, Q, E_smul, E_add, E_mapDomain]
    ring
  -- each pair moment is at most the layer moment
  have hup : ∀ i, E (κ i) (fun y => y 0 * y 1) ≤ layerMoment D (P i) (Q (i + 1)) := fun i => by
    have hQi : Q (i + 1) = (κ i).mapDomain fun y => y 1 := by simp only [Q, hi]
    rw [hQi]
    refine E_mul_le_layerMoment hD (hκ i).nonneg (fun y => y 0) (fun y => y 1)
      (fun y hy => hPS i ?_) (fun y hy => hQS (i + 1) ?_)
    · exact mem_support_mapDomain (g := fun y : Fin 2 → ℝ => y 0) (hκ i).nonneg hy
    · rw [hQi]
      exact mem_support_mapDomain (g := fun y : Fin 2 → ℝ => y 1) (hκ i).nonneg hy
  -- the mixed law attains the layer moments of the mixtures
  have hlow : ∀ i, (layerMoment D (P i) (Q (i + 1)) + layerMoment D (Q i) (P (i + 1))) / 2 ≤
      E R fun y => y i * y (i + 1) := fun i => by
    rw [E_mul_eq_layerMoment hD hR (hchain.comono i (i + 1)) (hRS i) (hRS (i + 1)), hmarg i,
      hmarg (i + 1)]
    exact layerMoment_half hD _ _ _ _
  have hscal := scalar_lemma (fun i => tailLaw D (P i)) (fun i => tailLaw D (Q i))
    (fun i => isUnitLaw_tailLaw hD (hP i)) (fun i => isUnitLaw_tailLaw hD (hQ i))
    (fun i => by rw [mean_tailLaw hD (hPS i), mean_tailLaw hD (hQS i), mP, mQ])
  simp only [← layerMoment_eq_minMoment] at hscal
  have hpay : E R payoff = ∑ i, E R fun y => y i * y (i + 1) := by
    rw [Fin.sum_univ_three, ← E_fadd, ← E_fadd]
    refine E_congr fun y _ => ?_
    change y 0 * y 1 + y 0 * y 2 + y 1 * y 2 = y 0 * y 1 + y 1 * y 2 + y 2 * y 0
    ring
  rw [hpay]
  rw [Fin.sum_univ_three] at hscal ⊢
  rw [Fin.sum_univ_three]
  linarith [hup 0, hup 1, hup 2, hlow 0, hlow 1, hlow 2]

/-! ### The common martingale -/

/-- The pair of coordinates `(i, i+1)`. -/
def pairProj (i : Fin 3) (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![x i, x (i + 1)]

/-- The date-one law of a comonotone pair law is the pair projection of the chain coupling. -/
theorem dateOne_eq_proj {μ ν : Fin 3 → ℝ →₀ ℝ} {ρ : (Fin 3 → ℝ) →₀ ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hc : IsChainLaw ρ) (hm : ∀ i, ρ.mapDomain (fun x => x i) = μ i) (i : Fin 3) {π : PathLaw 2}
    (h : IsMartingaleLaw ![μ i, μ (i + 1)] ![ν i, ν (i + 1)] π) (hπ : IsComonotone π) :
    dateOne π = ρ.mapDomain (pairProj i) := by
  refine chain_unique (dateOne_nonneg h.nonneg) (mapDomain_nonneg hρ) ?_ ?_ fun j => ?_
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := exists_of_mem_mapDomain hx
    obtain ⟨w, hw, rfl⟩ := exists_of_mem_mapDomain hy
    exact hπ z hz w hw
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := exists_of_mem_mapDomain hx
    obtain ⟨w, hw, rfl⟩ := exists_of_mem_mapDomain hy
    have mono : ∀ a b : Fin 3 → ℝ, a ≤ b → pairProj i a ≤ pairProj i b := fun a b hab j => by
      fin_cases j
      exacts [hab i, hab (i + 1)]
    exact (hc z hz w hw).imp (mono z w) (mono w z)
  · refine ext_E fun f => ?_
    rw [dateOne, E_mapDomain, E_mapDomain, E_mapDomain, E_mapDomain, h.E_initial j f]
    fin_cases j
    · change E (μ i) f = E ρ fun x => f (x i)
      rw [← hm i, E_mapDomain]
    · change E (μ (i + 1)) f = E ρ fun x => f (x (i + 1))
      rw [← hm (i + 1), E_mapDomain]

/-- **Mixture bound.** Three comonotone date-one pair laws with compatible marginals glue to one
comonotone date-one three-asset martingale law with the same six marginals, losing at most
`1/8`. -/
theorem mixture_bound {μ ν : Fin 3 → ℝ →₀ ℝ} (π : Fin 3 → PathLaw 2)
    (h : ∀ i, IsMartingaleLaw ![μ i, μ (i + 1)] ![ν i, ν (i + 1)] (π i))
    (hc : ∀ i, IsComonotone (π i)) :
    ∃ ρ : PathLaw 3, IsMartingaleLaw μ ν ρ ∧ IsComonotone ρ ∧
      ∑ i, pairValue (π i) - 1 / 8 ≤ value ρ := by
  have hi' : ∀ i : Fin 3, i + 2 + 1 = i := by decide
  have hμ : ∀ i, IsUnitLaw (μ i) := fun i => (h i).isUnitLaw_initial 0
  have hν : ∀ i, IsUnitLaw (ν i) := fun i => (h i).isUnitLaw_terminal 0
  -- the common quantile coupling of the date-one marginals
  obtain ⟨r, hr, hrc, hrm⟩ := exists_chain_coupling μ (fun i => (hμ i).nonneg) 1
    fun i => (hμ i).total
  have hproj : ∀ i, dateOne (π i) = r.mapDomain (pairProj i) := fun i =>
    dateOne_eq_proj hr hrc hrm i (h i) (hc i)
  have hrow : ∀ x ∈ r.support, ∀ i, pairProj i x ∈ (dateOne (π i)).support := fun x hx i => by
    rw [hproj i]; exact mem_support_mapDomain hr hx
  -- mix the conditional terminal laws on every row
  have hR : ∀ x ∈ r.support, ∃ R : (Fin 3 → ℝ) →₀ ℝ, (∀ y, 0 ≤ R y) ∧
      (∀ i (f : ℝ → ℝ), E R (fun y => f (y i)) =
        (E (kernel (π i) (pairProj i x)) (fun y => f (y 0))
          + E (kernel (π (i + 2)) (pairProj (i + 2) x)) fun y => f (y 1)) / 2) ∧
      ∑ i, E (kernel (π i) (pairProj i x)) (fun y => y 0 * y 1) - 1 / 8 ≤ E R payoff :=
    fun x hx => mix_at_rank (fun i => kernel (π i) (pairProj i x))
      (fun i => (h i).isPairLaw_kernel (hrow x hx i)) x
      (fun i => (h i).kernel_mean (hrow x hx i) 0) (fun i => (h i).kernel_mean (hrow x hx i) 1)
  choose! R hR0 hRm hRv using hR
  let ρ : PathLaw 3 := ∑ x ∈ r.support, r x • push x (R x)
  have Eρ : ∀ f, E ρ f = E r fun x => E (R x) fun y => f (x, y) := fun f => by
    simp only [ρ, E_finset_sum, E_smul, E_push]; rfl
  -- integrating a kernel over the rows gives back the pair law
  have hback : ∀ i (g : (Fin 2 → ℝ) → ℝ),
      E r (fun x => E (kernel (π i) (pairProj i x)) g) = E (π i) fun z => g z.2 := fun i g => by
    rw [disintegration (h i).nonneg, hproj i, E_mapDomain]
  have hRtot : ∀ x ∈ r.support, E (R x) (fun _ => 1) = 1 := fun x hx => by
    rw [hRm x hx 0 fun _ => 1, kernel_total (hrow x hx 0), kernel_total (hrow x hx (0 + 2))]
    norm_num
  have hRmean : ∀ x ∈ r.support, ∀ i, E (R x) (fun y => y i) = x i := fun x hx i => by
    rw [hRm x hx i fun t => t, (h i).kernel_mean (hrow x hx i) 0,
      (h (i + 2)).kernel_mean (hrow x hx (i + 2)) 1]
    change (x i + x (i + 2 + 1)) / 2 = x i
    rw [hi']; ring
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => by
    rw [← E_indicator, Eρ]
    exact E_nonneg hr fun x hx => E_nonneg (hR0 x hx) fun y _ => by split_ifs <;> norm_num
  refine ⟨ρ, .of_test hμ hν hρ0 (fun i f => ?_) (fun i f => ?_) (fun g i => ?_), ?_, ?_⟩
  · rw [Eρ, ← hrm i, E_mapDomain]
    exact E_congr fun x hx => E_const_of_total (hRtot x hx) (f (x i))
  · have e : E ρ (fun z => f (z.2 i)) =
        E r fun x => 1 / 2 * (E (kernel (π i) (pairProj i x)) (fun y => f (y 0))
          + E (kernel (π (i + 2)) (pairProj (i + 2) x)) fun y => f (y 1)) := by
      rw [Eρ]
      exact E_congr fun x hx => by rw [hRm x hx i f]; ring
    rw [e, E_fmul, E_fadd, hback i fun y => f (y 0), hback (i + 2) fun y => f (y 1),
      (h i).E_terminal 0 f, (h (i + 2)).E_terminal 1 f]
    change 1 / 2 * (E (ν i) f + E (ν (i + 2 + 1)) f) = E (ν i) f
    rw [hi']; ring
  · rw [Eρ, ← E_zero_fun r]
    refine E_congr fun x hx => ?_
    dsimp only
    rw [E_fmul, E_fsub, E_const_of_total (hRtot x hx), hRmean x hx i, sub_self, mul_zero]
  · have hsupp : ∀ z ∈ ρ.support, z.1 ∈ r.support := fun z hz => by
      by_contra hzr
      refine (Finsupp.mem_support_iff.mp hz) ?_
      rw [← E_indicator, Eρ, ← E_zero_fun r]
      refine E_congr fun x hx => ?_
      have : ∀ y, (x, y) ≠ z := fun y e => hzr (by rw [← e]; exact hx)
      simp [this]
    exact fun z hz z' hz' => hrc z.1 (hsupp z hz) z'.1 (hsupp z' hz')
  · have hr1 : E r (fun _ => 1) = 1 :=
      (E_mapDomain (fun x : Fin 3 → ℝ => x 0) r fun _ => 1).symm.trans (hrm 0 ▸ (hμ 0).total)
    have e : ∑ i, pairValue (π i) - 1 / 8 = E r fun x =>
        ∑ i, E (kernel (π i) (pairProj i x)) (fun y => y 0 * y 1) - 1 / 8 := by
      rw [E_fsub, E_const_of_total hr1]
      simp only [Fin.sum_univ_three, E_fadd, hback, pairValue]
    rw [e, value, Eρ]
    exact E_mono hr fun x hx => hRv x hx

end

end MOTComonotone
