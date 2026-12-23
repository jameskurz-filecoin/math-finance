module

public import MOTComonotone.Kernel
public import MOTComonotone.Coupling
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Reduction of the two-asset problem to comonotone date-one laws (Section 3)

For every two-asset martingale law there is one with the same four scalar marginals, a comonotone
date-one law and at least the same `E[Y₁Y₂]`.

The proof is a primal exchange argument.  Take incomparable rows `x, x'` with terminal laws
`κ, κ'`.  Let `α, α'` be the lower and upper halves of the monotone rearrangement of `κ + κ'`.
Then the target mean `x ⊓ x'` lies in the triangle spanned by `x`, `x'` and the mean of `α`, and
the corresponding mixtures of `(α, α')`, `(κ, κ')`, `(κ', κ)` give terminal laws for the rows
`x ⊓ x'` and `x ⊔ x'` without loss.  Compactness finishes the proof.
-/

@[expose] public section

namespace MOTComonotone

noncomputable section

/-! ### Splitting a pair of terminal laws into lower and upper halves -/

/-- The lower half of a mass-two measure has the smallest mean among all halves. -/
theorem lower_half_mean {A A' K K' : ℝ →₀ ℝ} (hK : ∀ x, 0 ≤ K x) (hK' : ∀ x, 0 ≤ K' x)
    (hA1 : E A (fun _ => 1) = 1) (hK1 : E K (fun _ => 1) = 1) (hsum : A + A' = K + K')
    (hle : ∀ a ∈ A.support, ∀ a' ∈ A'.support, a ≤ a') : mean A ≤ mean K := by
  have hne : A.support.Nonempty := exists_mem_support (by rw [hA1]; exact one_ne_zero)
  set c := A.support.max' hne
  have hc : ∀ a ∈ A.support, a ≤ c := fun a ha => Finset.le_max' _ a ha
  have hc' : ∀ a ∈ A'.support, c ≤ a := fun a ha => hle c (Finset.max'_mem _ _) a ha
  have s := congrArg (fun P => E P fun x => max (c - x) 0) hsum
  simp only [E_add] at s
  have h1 : E A (fun x => max (c - x) 0) = c - mean A := by
    rw [E_congr (g := fun x => c - x) fun x hx => max_eq_left (by linarith [hc x hx]), E_fsub,
      E_const_of_total hA1]
    rfl
  have h2 : E A' (fun x => max (c - x) 0) = 0 := by
    rw [E_congr (g := fun _ => 0) fun x hx => max_eq_right (by linarith [hc' x hx]), E_zero_fun]
  have h3 : c - mean K ≤ E K (fun x => max (c - x) 0) := by
    have : E K (fun x => c - x) = c - mean K := by
      rw [E_fsub, E_const_of_total hK1]; rfl
    rw [← this]
    exact E_mono hK fun x _ => le_max_left _ _
  have h4 : 0 ≤ E K' (fun x => max (c - x) 0) := E_nonneg hK' fun x _ => le_max_right _ _
  linarith

/-- A terminal law on the unit square. -/
structure IsPairLaw (κ : (Fin 2 → ℝ) →₀ ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ κ y
  total : E κ (fun _ => 1) = 1
  unit : ∀ y ∈ κ.support, ∀ i, y i ∈ Set.Icc (0 : ℝ) 1

/-- Lower and upper halves of the monotone rearrangement of `κ + κ'`. -/
theorem exists_halves {κ κ' : (Fin 2 → ℝ) →₀ ℝ} (h : IsPairLaw κ) (h' : IsPairLaw κ') :
    ∃ α α' : (Fin 2 → ℝ) →₀ ℝ, (∀ y, 0 ≤ α y) ∧ (∀ y, 0 ≤ α' y) ∧ E α (fun _ => 1) = 1 ∧
      E α' (fun _ => 1) = 1 ∧
      (∀ i (f : ℝ → ℝ), E α (fun y => f (y i)) + E α' (fun y => f (y i)) =
        E κ (fun y => f (y i)) + E κ' fun y => f (y i)) ∧
      (∀ i, E α (fun y => y i) ≤ E κ fun y => y i) ∧
      (∀ i, E α (fun y => y i) ≤ E κ' fun y => y i) ∧
      E κ (fun y => y 0 * y 1) + E κ' (fun y => y 0 * y 1) ≤
        E α (fun y => y 0 * y 1) + E α' fun y => y 0 * y 1 := by
  classical
  set σ := κ + κ' with hσ
  have hσ0 : ∀ y, 0 ≤ σ y := fun y => by
    rw [hσ, add_apply]; exact add_nonneg (h.nonneg y) (h'.nonneg y)
  have hσ1 : E σ (fun _ => 1) = 2 := by rw [hσ, E_add, h.total, h'.total]; norm_num
  let P : Fin 3 → ℝ →₀ ℝ := ![σ.mapDomain fun y => y 0, σ.mapDomain fun y => y 1,
    Finsupp.single 0 1 + Finsupp.single 1 1]
  obtain ⟨γ, hγ, hchain, hmarg⟩ := exists_chain_coupling P
    (by
      intro i x
      fin_cases i
      · exact mapDomain_nonneg hσ0 x
      · exact mapDomain_nonneg hσ0 x
      · change 0 ≤ (Finsupp.single (0 : ℝ) (1 : ℝ) + Finsupp.single 1 1 : ℝ →₀ ℝ) x
        rw [add_apply, Finsupp.single_apply, Finsupp.single_apply]
        split_ifs <;> norm_num) 2
    (by
      intro i
      fin_cases i
      · exact (E_mapDomain _ _ _).trans hσ1
      · exact (E_mapDomain _ _ _).trans hσ1
      · change E (Finsupp.single (0 : ℝ) (1 : ℝ) + Finsupp.single 1 1) _ = 2
        rw [E_add, E_single, E_single]; norm_num)
  have m0 : γ.mapDomain (fun y => y 0) = σ.mapDomain fun y => y 0 := hmarg 0
  have m1 : γ.mapDomain (fun y => y 1) = σ.mapDomain fun y => y 1 := hmarg 1
  have m2 : γ.mapDomain (fun y => y 2) = Finsupp.single 0 1 + Finsupp.single 1 1 := hmarg 2
  have hbit : ∀ y ∈ γ.support, y 2 = 0 ∨ y 2 = 1 := fun y hy => by
    have := mem_support_mapDomain (g := fun y : Fin 3 → ℝ => y 2) hγ hy
    rw [m2] at this
    rcases Finset.mem_union.mp (Finsupp.support_add this) with h | h
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
    · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
  let pr : (Fin 3 → ℝ) → Fin 2 → ℝ := fun y => ![y 0, y 1]
  let α := (γ.filter fun y => y 2 = 0).mapDomain pr
  let α' := (γ.filter fun y => ¬ y 2 = 0).mapDomain pr
  have Eα : ∀ g, E α g = E γ fun y => if y 2 = 0 then g (pr y) else 0 := fun g => by
    rw [E_mapDomain, E_filter]
  have Eα' : ∀ g, E α' g = E γ fun y => if ¬ y 2 = 0 then g (pr y) else 0 := fun g => by
    rw [E_mapDomain, E_filter]
  have Esum : ∀ g, E α g + E α' g = E γ fun y => g (pr y) := fun g => by
    rw [Eα, Eα', ← E_fadd]
    exact E_congr fun y _ => by split_ifs <;> simp_all
  have hα0 : ∀ y, 0 ≤ α y := mapDomain_nonneg fun y => by
    rw [Finsupp.filter_apply]; split_ifs; exacts [hγ y, le_rfl]
  have hα'0 : ∀ y, 0 ≤ α' y := mapDomain_nonneg fun y => by
    rw [Finsupp.filter_apply]; split_ifs; exacts [le_rfl, hγ y]
  have hα1 : E α (fun _ => 1) = 1 := by
    rw [Eα, ← E_mapDomain (fun y : Fin 3 → ℝ => y 2) γ fun b => if b = 0 then (1 : ℝ) else 0, m2]
    simp
  have hα'1 : E α' (fun _ => 1) = 1 := by
    rw [Eα', ← E_mapDomain (fun y : Fin 3 → ℝ => y 2) γ
      fun b => if ¬ b = 0 then (1 : ℝ) else 0, m2]
    simp
  have hms : ∀ i (f : ℝ → ℝ), E α (fun y => f (y i)) + E α' (fun y => f (y i)) =
      E κ (fun y => f (y i)) + E κ' fun y => f (y i) := by
    intro i f
    rw [Esum, ← E_add, ← hσ]
    fin_cases i
    · change E γ (fun y => f (y 0)) = E σ fun y => f (y 0)
      rw [← E_mapDomain (fun y : Fin 3 → ℝ => y 0) γ f, m0, E_mapDomain]
    · change E γ (fun y => f (y 1)) = E σ fun y => f (y 1)
      rw [← E_mapDomain (fun y : Fin 3 → ℝ => y 1) γ f, m1, E_mapDomain]
  -- lower half lies below upper half
  have hlow : ∀ i, ∀ a ∈ (α.mapDomain fun y => y i).support,
      ∀ a' ∈ (α'.mapDomain fun y => y i).support, a ≤ a' := by
    intro i a ha a' ha'
    obtain ⟨y, hy, rfl⟩ := exists_of_mem_mapDomain ha
    obtain ⟨y', hy', rfl⟩ := exists_of_mem_mapDomain ha'
    obtain ⟨w, hw, rfl⟩ := exists_of_mem_mapDomain hy
    obtain ⟨w', hw', rfl⟩ := exists_of_mem_mapDomain hy'
    rw [Finsupp.support_filter, Finset.mem_filter] at hw hw'
    have hww : w ≤ w' := by
      rcases hchain w hw.1 w' hw'.1 with hle | hle
      · exact hle
      · have h2 := hle 2
        rcases hbit w' hw'.1 with hb | hb
        · exact absurd hb hw'.2
        · rw [hb, hw.2] at h2; norm_num at h2
    fin_cases i
    · exact hww 0
    · exact hww 1
  have hsum : ∀ i, α.mapDomain (fun y => y i) + α'.mapDomain (fun y => y i) =
      κ.mapDomain (fun y => y i) + κ'.mapDomain fun y => y i := fun i =>
    ext_E fun f => by simpa using hms i f
  have hmean : ∀ i, E α (fun y => y i) ≤ E κ fun y => y i := fun i => by
    have := lower_half_mean (mapDomain_nonneg h.nonneg) (mapDomain_nonneg h'.nonneg)
      (by rw [E_mapDomain]; exact hα1) (by rw [E_mapDomain]; exact h.total) (hsum i) (hlow i)
    simpa [mean] using this
  have hmean' : ∀ i, E α (fun y => y i) ≤ E κ' fun y => y i := fun i => by
    have := lower_half_mean (mapDomain_nonneg h'.nonneg) (mapDomain_nonneg h.nonneg)
      (by rw [E_mapDomain]; exact hα1) (by rw [E_mapDomain]; exact h'.total)
      ((hsum i).trans (add_comm _ _)) (hlow i)
    simpa [mean] using this
  refine ⟨α, α', hα0, hα'0, hα1, hα'1, hms, hmean, hmean', ?_⟩
  -- the rearranged product moment is maximal
  rw [Esum, ← E_add, ← hσ]
  change E σ (fun y => y 0 * y 1) ≤ E γ fun y => y 0 * y 1
  let S := (σ.mapDomain fun y => y 0).support ∪ (σ.mapDomain fun y => y 1).support
  have hunit : ∀ y ∈ σ.support, ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun y hy =>
    (Finset.mem_union.mp (Finsupp.support_add hy)).elim (h.unit y) (h'.unit y)
  obtain ⟨D, hD⟩ := exists_isLayer S fun a ha => by
    rcases Finset.mem_union.mp ha with ha | ha <;>
      obtain ⟨y, hy, rfl⟩ := exists_of_mem_mapDomain ha
    exacts [hunit y hy 0, hunit y hy 1]
  rw [E_mul_eq_layerMoment hD hγ (hchain.comono 0 1), m0, m1]
  · refine E_mul_le_layerMoment hD hσ0 (fun y => y 0) (fun y => y 1) (fun y hy => ?_)
      (fun y hy => ?_)
    · exact Finset.mem_union_left _ (mem_support_mapDomain (g := fun y : Fin 2 → ℝ => y 0) hσ0 hy)
    · exact Finset.mem_union_right _ (mem_support_mapDomain (g := fun y : Fin 2 → ℝ => y 1) hσ0 hy)
  · intro y hy
    refine Finset.mem_union_left _ ?_
    rw [← m0]; exact mem_support_mapDomain (g := fun y : Fin 3 → ℝ => y 0) hγ hy
  · intro y hy
    refine Finset.mem_union_right _ ?_
    rw [← m1]; exact mem_support_mapDomain (g := fun y : Fin 3 → ℝ => y 1) hγ hy

/-- **Exchange lemma.** Terminal laws with incomparable means `(p, q)`, `(p', q')`, where `p < p'`
and `q' < q`, can be replaced by terminal laws with means `(p, q')`, `(p', q)`, with the same total
marginals and no loss in the product moment. -/
theorem exchange {κ κ' : (Fin 2 → ℝ) →₀ ℝ} (h : IsPairLaw κ) (h' : IsPairLaw κ')
    (h0 : E κ (fun y => y 0) < E κ' fun y => y 0) (h1 : E κ' (fun y => y 1) < E κ fun y => y 1) :
    ∃ l l' : (Fin 2 → ℝ) →₀ ℝ, (∀ y, 0 ≤ l y) ∧ (∀ y, 0 ≤ l' y) ∧
      E l (fun _ => 1) = 1 ∧ E l' (fun _ => 1) = 1 ∧
      E l (fun y => y 0) = E κ (fun y => y 0) ∧ E l (fun y => y 1) = E κ' (fun y => y 1) ∧
      E l' (fun y => y 0) = E κ' (fun y => y 0) ∧ E l' (fun y => y 1) = E κ (fun y => y 1) ∧
      (∀ i (f : ℝ → ℝ), E l (fun y => f (y i)) + E l' (fun y => f (y i)) =
        E κ (fun y => f (y i)) + E κ' fun y => f (y i)) ∧
      E κ (fun y => y 0 * y 1) + E κ' (fun y => y 0 * y 1) ≤
        E l (fun y => y 0 * y 1) + E l' fun y => y 0 * y 1 := by
  obtain ⟨α, α', a0, a0', a1, a1', hms, hm, hm', hprod⟩ := exists_halves h h'
  -- barycentric coordinates of the target mean
  obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw, e0, e1⟩ : ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
      w₀ + w₁ + w₂ = 1 ∧
      w₀ * E α (fun y => y 0) + w₁ * E κ (fun y => y 0) + w₂ * E κ' (fun y => y 0)
        = E κ (fun y => y 0) ∧
      w₀ * E α (fun y => y 1) + w₁ * E κ (fun y => y 1) + w₂ * E κ' (fun y => y 1)
        = E κ' (fun y => y 1) := by
    have d0 := hm 0
    have d1 := hm' 1
    generalize E α (fun y => y 0) = a at *
    generalize E α (fun y => y 1) = b at *
    generalize E κ (fun y => y 0) = p at *
    generalize E κ' (fun y => y 0) = p' at *
    generalize E κ (fun y => y 1) = q at *
    generalize E κ' (fun y => y 1) = q' at *
    have hp : 0 < p' - p := by linarith
    have hq : 0 < q - q' := by linarith
    have hs : 0 < 1 + (q' - b) / (q - q') + (p - a) / (p' - p) := by
      have : 0 ≤ (q' - b) / (q - q') := div_nonneg (by linarith) hq.le
      have : 0 ≤ (p - a) / (p' - p) := div_nonneg (by linarith) hp.le
      linarith
    set s := 1 + (q' - b) / (q - q') + (p - a) / (p' - p) with hsdef
    refine ⟨1 / s, (q' - b) / (q - q') / s, (p - a) / (p' - p) / s, by positivity,
      div_nonneg (div_nonneg (by linarith) hq.le) hs.le,
      div_nonneg (div_nonneg (by linarith) hp.le) hs.le, ?_, ?_, ?_⟩
    · rw [← add_div, ← add_div, ← hsdef, div_self hs.ne']
    · have e : (p - a) / (p' - p) * (p' - p) = p - a := div_mul_cancel₀ _ hp.ne'
      have : 1 / s * a + (q' - b) / (q - q') / s * p + (p - a) / (p' - p) / s * p'
          = (a + (q' - b) / (q - q') * p + (p - a) / (p' - p) * p') / s := by ring
      rw [this, div_eq_iff hs.ne', hsdef]
      linear_combination e
    · have e : (q' - b) / (q - q') * (q - q') = q' - b := div_mul_cancel₀ _ hq.ne'
      have : 1 / s * b + (q' - b) / (q - q') / s * q + (p - a) / (p' - p) / s * q'
          = (b + (q' - b) / (q - q') * q + (p - a) / (p' - p) * q') / s := by ring
      rw [this, div_eq_iff hs.ne', hsdef]
      linear_combination e
  have hsum : ∀ i (f : ℝ → ℝ),
      E (w₀ • α + w₁ • κ + w₂ • κ') (fun y => f (y i))
        + E (w₀ • α' + w₁ • κ' + w₂ • κ) (fun y => f (y i))
      = E κ (fun y => f (y i)) + E κ' fun y => f (y i) := by
    intro i f
    simp only [E_add, E_smul]
    linear_combination w₀ * hms i f + (E κ (fun y => f (y i)) + E κ' fun y => f (y i)) * hw
  have l0 : E (w₀ • α + w₁ • κ + w₂ • κ') (fun y => y 0) = E κ fun y => y 0 := by
    simpa only [E_add, E_smul] using e0
  have l1 : E (w₀ • α + w₁ • κ + w₂ • κ') (fun y => y 1) = E κ' fun y => y 1 := by
    simpa only [E_add, E_smul] using e1
  refine ⟨w₀ • α + w₁ • κ + w₂ • κ', w₀ • α' + w₁ • κ' + w₂ • κ, fun y => ?_, fun y => ?_, ?_, ?_,
    l0, l1, ?_, ?_, hsum, ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul]
    have := a0 y; have := h.nonneg y; have := h'.nonneg y
    positivity
  · simp only [add_apply, smul_apply, smul_eq_mul]
    have := a0' y; have := h.nonneg y; have := h'.nonneg y
    positivity
  · simp only [E_add, E_smul, a1, h.total, h'.total]; linarith
  · simp only [E_add, E_smul, a1', h.total, h'.total]; linarith
  · have := hsum 0 fun x => x
    linarith
  · have := hsum 1 fun x => x
    linarith
  · simp only [E_add, E_smul]
    have := mul_le_mul_of_nonneg_left hprod hw₀
    have e : w₁ + w₂ = 1 - w₀ := by linarith
    nlinarith [congrArg (fun t => t * (E κ (fun y => y 0 * y 1) + E κ' fun y => y 0 * y 1)) e]

/-! ### The exchange step on path laws -/

theorem IsMartingaleLaw.isPairLaw_kernel {μ ν : Fin 2 → ℝ →₀ ℝ} {π : PathLaw 2}
    (h : IsMartingaleLaw μ ν π) {x : Fin 2 → ℝ} (hx : x ∈ (dateOne π).support) :
    IsPairLaw (kernel π x) :=
  ⟨kernel_nonneg h.nonneg x, kernel_total hx,
    fun _ hy i => (h.unit _ (mem_support_kernel hy) i).2⟩

/-- Two incomparable rows can be uncrossed: the marginals are preserved, `E[Y₁Y₂]` does not
decrease and `E[X₁X₂]` increases strictly. -/
theorem uncross {μ ν : Fin 2 → ℝ →₀ ℝ} {π : PathLaw 2} (h : IsMartingaleLaw μ ν π)
    {x x' : Fin 2 → ℝ} (hx : x ∈ (dateOne π).support) (hx' : x' ∈ (dateOne π).support)
    (h0 : x 0 < x' 0) (h1 : x' 1 < x 1) :
    ∃ π', IsMartingaleLaw μ ν π' ∧ pairValue π ≤ pairValue π' ∧
      E π (fun z => z.1 0 * z.1 1) < E π' fun z => z.1 0 * z.1 1 := by
  have K := h.isPairLaw_kernel hx
  have K' := h.isPairLaw_kernel hx'
  have k := h.kernel_mean hx
  have k' := h.kernel_mean hx'
  obtain ⟨l, l', l0, l0', l1, l1', m0, m1, m0', m1', hms, hprod⟩ := exchange K K'
    (by rw [k, k']; exact h0) (by rw [k, k']; exact h1)
  rw [k] at m0 m1'
  rw [k'] at m0' m1
  have mpos := pos_of_mem_support (dateOne_nonneg h.nonneg) hx
  have mpos' := pos_of_mem_support (dateOne_nonneg h.nonneg) hx'
  set m := dateOne π x with hm
  set m' := dateOne π x' with hm'
  obtain ⟨ε, hε, hεm, hεm'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ m ∧ ε ≤ m' :=
    ⟨min m m', lt_min mpos mpos', min_le_left _ _, min_le_right _ _⟩
  let u : Fin 2 → ℝ := ![x 0, x' 1]
  let w : Fin 2 → ℝ := ![x' 0, x 1]
  let π' : PathLaw 2 := π - ε • (push x (kernel π x) + push x' (kernel π x'))
    + ε • (push u l + push w l')
  have Eπ' : ∀ f, E π' f = E π f
      - ε * (E (kernel π x) (fun y => f (x, y)) + E (kernel π x') fun y => f (x', y))
      + ε * (E l (fun y => f (u, y)) + E l' fun y => f (w, y)) := fun f => by
    simp only [π', E_add, E_sub, E_smul, E_push]
  have hne : x ≠ x' := fun e => by rw [e] at h0; exact lt_irrefl _ h0
  refine ⟨π', .of_test h.isUnitLaw_initial h.isUnitLaw_terminal (fun z => ?_) (fun i f => ?_)
    (fun i f => ?_) (fun g i => ?_), ?_, ?_⟩
  · have hrow : 0 ≤ π z - ε * (push x (kernel π x) z + push x' (kernel π x') z) := by
      have hz := h.nonneg z
      have key : ∀ c : ℝ, 0 < c → ε ≤ c → ε * (c⁻¹ * π z) ≤ π z := fun c hc hεc => by
        rw [← mul_assoc, ← div_eq_mul_inv]
        exact mul_le_of_le_one_left hz ((div_le_one hc).mpr hεc)
      rw [push_kernel_apply, push_kernel_apply, ← hm, ← hm']
      by_cases e : z.1 = x
      · have e' : z.1 ≠ x' := fun e' => hne (e.symm.trans e')
        rw [ite_eq_left e, ite_eq_right e', add_zero]
        linarith [key m mpos hεm]
      · rw [ite_eq_right e, zero_add]
        split_ifs
        · linarith [key m' mpos' hεm']
        · simpa using hz
    have hnew : 0 ≤ ε * (push u l z + push w l' z) :=
      mul_nonneg hε.le (add_nonneg (push_nonneg l0 z) (push_nonneg l0' z))
    simp only [π', add_apply, sub_apply, smul_apply, smul_eq_mul]
    linarith
  · rw [Eπ', h.E_initial i f]
    dsimp only
    rw [E_const_of_total K.total, E_const_of_total K'.total,
      E_const_of_total l1, E_const_of_total l1']
    fin_cases i <;> simp [u, w]
    ring
  · rw [Eπ', h.E_terminal i f]
    linear_combination ε * hms i f
  · rw [Eπ', h.test g i]
    have t : ∀ (ρ : (Fin 2 → ℝ) →₀ ℝ) (v : Fin 2 → ℝ), E ρ (fun _ => 1) = 1 →
        E ρ (fun y => y i) = v i → E ρ (fun y => g v * (y i - v i)) = 0 := fun ρ v h1 h2 => by
      rw [E_fmul, E_fsub, E_const_of_total h1, h2, sub_self, mul_zero]
    dsimp only
    rw [t _ x K.total (k i), t _ x' K'.total (k' i), t l u l1 (by fin_cases i; exacts [m0, m1]),
      t l' w l1' (by fin_cases i; exacts [m0', m1'])]
    ring
  · rw [pairValue, pairValue, Eπ']
    nlinarith [mul_le_mul_of_nonneg_left hprod hε.le]
  · rw [Eπ']
    dsimp only
    rw [E_const_of_total K.total, E_const_of_total K'.total,
      E_const_of_total l1, E_const_of_total l1']
    have : 0 < ε * ((x' 0 - x 0) * (x 1 - x' 1)) :=
      mul_pos hε (mul_pos (sub_pos.mpr h0) (sub_pos.mpr h1))
    simp only [u, w, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-! ### Compactness -/

/-- Among the martingale laws with given marginals and at least a given `E[Y₁Y₂]`, some law
maximizes `E[X₁X₂]`. -/
theorem exists_max_initial {μ ν : Fin 2 → ℝ →₀ ℝ} {π : PathLaw 2} (h : IsMartingaleLaw μ ν π) :
    ∃ ρ, IsMartingaleLaw μ ν ρ ∧ pairValue π ≤ pairValue ρ ∧
      ∀ ρ', IsMartingaleLaw μ ν ρ' → pairValue π ≤ pairValue ρ' →
        E ρ' (fun z => z.1 0 * z.1 1) ≤ E ρ fun z => z.1 0 * z.1 1 := by
  classical
  let S : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    Fintype.piFinset (fun i => (μ i).support) ×ˢ Fintype.piFinset fun i => (ν i).support
  have hS : ∀ ρ, IsMartingaleLaw μ ν ρ → ρ.support ⊆ S := fun ρ hρ z hz =>
    Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => (hρ.mem_supports hz i).1,
      Fintype.mem_piFinset.mpr fun i => (hρ.mem_supports hz i).2⟩
  -- laws on the grid as vectors
  let e : (S → ℝ) → PathLaw 2 := fun g => ∑ s : S, Finsupp.single s.1 (g s)
  have Ee : ∀ g f, E (e g) f = ∑ s : S, g s * f s.1 := fun g f => by
    simp only [e, E_finset_sum, E_single]
  have hcont : ∀ f, Continuous fun g => E (e g) f := fun f => by
    simp only [Ee]
    exact continuous_finsetSum _ fun s _ => (continuous_apply s).mul continuous_const
  have hret : ∀ ρ, IsMartingaleLaw μ ν ρ → e (fun s => ρ s.1) = ρ := fun ρ hρ =>
    ext_E fun f => by
      rw [Ee, E_eq_sum (hS ρ hρ), ← Finset.sum_coe_sort S fun a => ρ a * f a]
  let K : Set (S → ℝ) := {g | (∀ s, 0 ≤ g s) ∧
    (∀ i (f : ℝ → ℝ), E (e g) (fun z => f (z.1 i)) = E (μ i) f) ∧
    (∀ i (f : ℝ → ℝ), E (e g) (fun z => f (z.2 i)) = E (ν i) f) ∧
    (∀ (t : (Fin 2 → ℝ) → ℝ) i, E (e g) (fun z => t z.1 * (z.2 i - z.1 i)) = 0) ∧
    pairValue π ≤ E (e g) fun z => z.2 0 * z.2 1}
  have hKlaw : ∀ g ∈ K, IsMartingaleLaw μ ν (e g) := fun g hg => by
    refine .of_test h.isUnitLaw_initial h.isUnitLaw_terminal (fun z => ?_) hg.2.1 hg.2.2.1
      hg.2.2.2.1
    rw [← E_indicator, Ee]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (hg.1 s) (by split_ifs <;> norm_num)
  have hlawK : ∀ ρ, IsMartingaleLaw μ ν ρ → pairValue π ≤ pairValue ρ →
      (fun s : S => ρ s.1) ∈ K := fun ρ hρ hle => by
    refine ⟨fun s => hρ.nonneg _, ?_⟩
    rw [hret ρ hρ]
    exact ⟨hρ.E_initial, hρ.E_terminal, hρ.test, hle⟩
  have hclosed : IsClosed K := by
    simp only [K, Set.ofPred_and]
    refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun f =>
        isClosed_eq (hcont _) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun f =>
        isClosed_eq (hcont _) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun i =>
        isClosed_eq (hcont _) continuous_const
    · exact isClosed_le continuous_const (hcont _)
  have hsub : K ⊆ Set.Icc 0 1 := fun g hg => by
    refine ⟨fun s => hg.1 s, fun s => ?_⟩
    have h1 := (hKlaw g hg).total
    rw [Ee] at h1
    simp only [mul_one] at h1
    change g s ≤ 1
    rw [← h1]
    exact Finset.single_le_sum (fun s _ => hg.1 s) (Finset.mem_univ s)
  obtain ⟨g, hg, hmax⟩ := (isCompact_Icc.of_isClosed_subset hclosed hsub).exists_isMaxOn
    ⟨_, hlawK π h le_rfl⟩ (hcont fun z => z.1 0 * z.1 1).continuousOn
  refine ⟨e g, hKlaw g hg, hg.2.2.2.2, fun ρ' hρ' hle => ?_⟩
  have := hmax (hlawK ρ' hρ' hle)
  simp only [Set.mem_ofPred_eq, hret ρ' hρ'] at this
  exact this

/-- **Two-asset reduction.** Every two-asset martingale law on `[0,1]² × [0,1]²` is dominated by a
comonotone date-one martingale law with the same four scalar marginals. -/
theorem two_asset_reduction {μ ν : Fin 2 → ℝ →₀ ℝ} {π : PathLaw 2} (h : IsMartingaleLaw μ ν π) :
    ∃ π', IsMartingaleLaw μ ν π' ∧ IsComonotone π' ∧ pairValue π ≤ pairValue π' := by
  obtain ⟨ρ, hρ, hle, hmax⟩ := exists_max_initial h
  refine ⟨ρ, hρ, ?_, hle⟩
  -- an incomparable pair would contradict maximality
  have key : ∀ z ∈ ρ.support, ∀ z' ∈ ρ.support, z.1 0 < z'.1 0 → z'.1 1 < z.1 1 → False := by
    intro z hz z' hz' h0 h1
    obtain ⟨ρ', hρ', hv, hlt⟩ := uncross hρ (mem_support_mapDomain hρ.nonneg hz)
      (mem_support_mapDomain hρ.nonneg hz') h0 h1
    exact absurd (hmax ρ' hρ' (hle.trans hv)) (not_le.mpr hlt)
  intro z hz z' hz'
  simp only [Pi.le_def, Fin.forall_fin_two]
  by_contra hcon
  push Not at hcon
  obtain ⟨a, b⟩ := hcon
  rcases lt_trichotomy (z.1 0) (z'.1 0) with h0 | h0 | h0
  · exact key z hz z' hz' h0 (a h0.le)
  · exact absurd (a h0.le) (not_lt.mpr (b h0.ge).le)
  · exact key z' hz' z hz h0 (b h0.le)

end

end MOTComonotone
