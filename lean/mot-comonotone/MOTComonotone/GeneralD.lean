module

public import MOTComonotone.Kernel
public import MOTComonotone.Coupling
public import MOTComonotone.TwoAssetReduction
public import MOTComonotone.MainTheorem
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Any number of assets on the real line

Everything here holds for `d ≥ 2` assets and finitely supported laws on `ℝ`.  No bound on the
supports is assumed.

* `Mreal P Q`, the maximal product moment on `ℝ`, its concavity and `0 ≤ excess P Q`;
* `averaged_excess`, the averaging inequality at one rank;
* `averaged_mixture`, the averaged comonotone `d`-asset law and its loss;
* `general_gap_bounds`, the chain `0 ≤ G ≤ H ≤ a (W - B)`, `W - B ≤ S_τ ≤ S_σ`, `a = (d-2)/(d-1)`;
* `star_market`, `star_Stau`, `general_sharpness`, `isLUB_gap_ratio`, the sharpness of `a`.
-/

@[expose] public section

namespace MOTComonotone

noncomputable section

/-! ### Laws on the line -/

/-- A finitely supported probability law on `ℝ`. -/
structure IsRealLaw (P : ℝ →₀ ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ P x
  total : E P (fun _ => 1) = 1

theorem IsUnitLaw.isRealLaw {P : ℝ →₀ ℝ} (h : IsUnitLaw P) : IsRealLaw P := ⟨h.nonneg, h.total⟩

theorem IsRealLaw.map {α : Type*} {γ : α →₀ ℝ} (h0 : ∀ y, 0 ≤ γ y) (h1 : E γ (fun _ => 1) = 1)
    (f : α → ℝ) : IsRealLaw (γ.mapDomain f) :=
  ⟨mapDomain_nonneg h0, by rw [E_mapDomain, h1]⟩

/-- A finite set of reals lies in the image of `[0, 1]` under some `u ↦ a + R u`, `R > 0`. -/
theorem exists_affine_box (S : Finset ℝ) :
    ∃ a R : ℝ, 0 < R ∧ ∀ y ∈ S, (y - a) / R ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨b, hb⟩ := S.bddBelow
  obtain ⟨t, ht⟩ := S.bddAbove
  refine ⟨b, max (t - b) 0 + 1, by positivity, fun y hy => ?_⟩
  have h1 : b ≤ y := hb hy
  have h2 : y ≤ t := ht hy
  have h3 := le_max_left (t - b) 0
  have h4 : 0 < max (t - b) 0 + 1 := by positivity
  exact ⟨div_nonneg (by linarith) h4.le, (div_le_one h4).mpr (by linarith)⟩

theorem E_affine_mul {δ : Type*} {a R : ℝ} (hR : R ≠ 0) (ρ : δ →₀ ℝ) (u v : δ → ℝ) :
    E ρ (fun y => (u y - a) / R * ((v y - a) / R)) =
      (R ^ 2)⁻¹ * (E ρ (fun y => u y * v y) - a * E ρ u - a * E ρ v + a ^ 2 * E ρ fun _ => 1) := by
  rw [← E_fmul, ← E_fmul, ← E_fmul, ← E_fsub, ← E_fsub, ← E_fadd, ← E_fmul]
  refine E_congr fun y _ => ?_
  field_simp
  ring

/-- **Rearrangement on the line.** A comonotone coupling has the largest product moment among all
couplings with the same two marginals. -/
theorem rearrangement {α β : Type*} {γ : α →₀ ℝ} {γ' : β →₀ ℝ} (hγ : ∀ y, 0 ≤ γ y)
    (hγ' : ∀ y, 0 ≤ γ' y) {f g : α → ℝ} {f' g' : β → ℝ} (hc : Comono γ' f' g')
    (hf : γ.mapDomain f = γ'.mapDomain f') (hg : γ.mapDomain g = γ'.mapDomain g') :
    E γ (fun y => f y * g y) ≤ E γ' fun y => f' y * g' y := by
  classical
  obtain ⟨a, R, hR, hbox⟩ :=
    exists_affine_box ((γ'.mapDomain f').support ∪ (γ'.mapDomain g').support)
  let φ : ℝ → ℝ := fun y => (y - a) / R
  let T := ((γ'.mapDomain f').support ∪ (γ'.mapDomain g').support).image φ
  obtain ⟨D, hD⟩ := exists_isLayer T fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hbox x hx
  have key : E γ (fun y => φ (f y) * φ (g y)) ≤ E γ' fun y => φ (f' y) * φ (g' y) := by
    have e1 : (γ.mapDomain fun y => φ (f y)) = γ'.mapDomain fun y => φ (f' y) := by
      have := congrArg (Finsupp.mapDomain φ) hf
      rwa [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp] at this
    have e2 : (γ.mapDomain fun y => φ (g y)) = γ'.mapDomain fun y => φ (g' y) := by
      have := congrArg (Finsupp.mapDomain φ) hg
      rwa [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp] at this
    have mono : ∀ x y : ℝ, x ≤ y → φ x ≤ φ y := fun x y h =>
      div_le_div_of_nonneg_right (by linarith) hR.le
    have hcφ : Comono γ' (fun y => φ (f' y)) fun y => φ (g' y) := fun y hy z hz =>
      (hc y hy z hz).imp (fun h => ⟨mono _ _ h.1, mono _ _ h.2⟩)
        fun h => ⟨mono _ _ h.1, mono _ _ h.2⟩
    refine (E_mul_le_layerMoment hD hγ (fun y => φ (f y)) (fun y => φ (g y))
      (fun y hy => ?_) fun y hy => ?_).trans ?_
    · have := mem_support_mapDomain (g := f) hγ hy
      rw [hf] at this
      exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ this)
    · have := mem_support_mapDomain (g := g) hγ hy
      rw [hg] at this
      exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ this)
    · rw [e1, e2, E_mul_eq_layerMoment hD hγ' hcφ (fun y hy => ?_) fun y hy => ?_]
      · exact Finset.mem_image_of_mem _
          (Finset.mem_union_left _ (mem_support_mapDomain (g := f') hγ' hy))
      · exact Finset.mem_image_of_mem _
          (Finset.mem_union_right _ (mem_support_mapDomain (g := g') hγ' hy))
  have m1 : E γ f = E γ' f' := by
    have := congrArg (fun P => E P fun x => x) hf
    simpa only [E_mapDomain] using this
  have m2 : E γ g = E γ' g' := by
    have := congrArg (fun P => E P fun x => x) hg
    simpa only [E_mapDomain] using this
  have m0 : E γ (fun _ => 1) = E γ' fun _ => 1 := by
    have := congrArg (fun P => E P fun _ => (1 : ℝ)) hf
    simpa only [E_mapDomain] using this
  simp only [φ] at key
  rw [E_affine_mul hR.ne', E_affine_mul hR.ne', m0, m1, m2] at key
  have := le_of_mul_le_mul_left key (by positivity)
  linarith

/-! ### The maximal product moment on the line -/

/-- `γ` is a coupling of `P` and `Q`. -/
structure IsCoupling (γ : (Fin 2 → ℝ) →₀ ℝ) (P Q : ℝ →₀ ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ γ y
  fst : γ.mapDomain (fun y => y 0) = P
  snd : γ.mapDomain (fun y => y 1) = Q

/-- The largest value of `∫ a b dγ` over all couplings `γ` of `P` and `Q`. -/
def Mreal (P Q : ℝ →₀ ℝ) : ℝ := sSup {r | ∃ γ, IsCoupling γ P Q ∧ r = E γ fun y => y 0 * y 1}

/-- The supremum defining `Mreal` is attained. -/
theorem isGreatest_Mreal {P Q : ℝ →₀ ℝ} (hP : IsRealLaw P) (hQ : IsRealLaw Q) :
    IsGreatest {r | ∃ γ, IsCoupling γ P Q ∧ r = E γ fun y => y 0 * y 1} (Mreal P Q) := by
  obtain ⟨γ, hγ, hc, hm⟩ := exists_chain_coupling ![P, Q]
    (by intro i; fin_cases i; exacts [hP.nonneg, hQ.nonneg]) 1
    (by intro i; fin_cases i; exacts [hP.total, hQ.total])
  have h0 : γ.mapDomain (fun y => y 0) = P := hm 0
  have h1 : γ.mapDomain (fun y => y 1) = Q := hm 1
  have hg : IsGreatest {r | ∃ γ, IsCoupling γ P Q ∧ r = E γ fun y => y 0 * y 1}
      (E γ fun y => y 0 * y 1) := by
    refine ⟨⟨γ, ⟨hγ, h0, h1⟩, rfl⟩, ?_⟩
    rintro r ⟨δ, hδ, rfl⟩
    exact rearrangement hδ.nonneg hγ (hc.comono 0 1) (hδ.fst.trans h0.symm) (hδ.snd.trans h1.symm)
  rw [Mreal, hg.csSup_eq]
  exact hg

/-- On `[0, 1]` the definition agrees with the layer formula `M`. -/
theorem Mreal_eq_M {P Q : ℝ →₀ ℝ} (hP : IsUnitLaw P) (hQ : IsUnitLaw Q) : Mreal P Q = M P Q := by
  refine (isGreatest_Mreal hP.isRealLaw hQ.isRealLaw).unique ?_
  have h := isGreatest_M hP hQ
  refine ⟨?_, ?_⟩
  · obtain ⟨γ, h0, h1, h2, h3⟩ := h.1
    exact ⟨γ, ⟨h0, h1, h2⟩, h3⟩
  · rintro r ⟨γ, hγ, rfl⟩
    exact h.2 ⟨γ, hγ.nonneg, hγ.fst, hγ.snd, rfl⟩

variable {α : Type*}

/-- Any joint law has product moment at most `Mreal` of its marginals. -/
theorem E_mul_le_Mreal {γ : α →₀ ℝ} (hγ : ∀ y, 0 ≤ γ y) (h1 : E γ (fun _ => 1) = 1) (f g : α → ℝ) :
    E γ (fun y => f y * g y) ≤ Mreal (γ.mapDomain f) (γ.mapDomain g) := by
  refine (isGreatest_Mreal (.map hγ h1 f) (.map hγ h1 g)).2
    ⟨γ.mapDomain fun y => ![f y, g y], ⟨mapDomain_nonneg hγ, ?_, ?_⟩, ?_⟩
  · rw [← Finsupp.mapDomain_comp]; rfl
  · rw [← Finsupp.mapDomain_comp]; rfl
  · rw [E_mapDomain]; rfl

/-- A comonotone joint law attains `Mreal` of its marginals. -/
theorem E_mul_eq_Mreal {γ : α →₀ ℝ} (hγ : ∀ y, 0 ≤ γ y) (h1 : E γ (fun _ => 1) = 1) {f g : α → ℝ}
    (hc : Comono γ f g) : E γ (fun y => f y * g y) = Mreal (γ.mapDomain f) (γ.mapDomain g) := by
  refine le_antisymm (E_mul_le_Mreal hγ h1 f g) ?_
  obtain ⟨δ, hδ, h⟩ := (isGreatest_Mreal (.map hγ h1 f) (.map hγ h1 g)).1
  rw [h]
  exact rearrangement hδ.nonneg hγ hc hδ.fst hδ.snd

/-- **Joint concavity** of `Mreal`, for finite convex combinations. -/
theorem Mreal_concave {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k)
    (hw1 : ∑ k ∈ s, w k = 1) (P Q : ι → ℝ →₀ ℝ) (hP : ∀ k ∈ s, IsRealLaw (P k))
    (hQ : ∀ k ∈ s, IsRealLaw (Q k)) :
    ∑ k ∈ s, w k * Mreal (P k) (Q k) ≤ Mreal (∑ k ∈ s, w k • P k) (∑ k ∈ s, w k • Q k) := by
  have hex : ∀ k ∈ s, ∃ γ, IsCoupling γ (P k) (Q k) ∧ Mreal (P k) (Q k) = E γ fun y => y 0 * y 1 :=
    fun k hk => (isGreatest_Mreal (hP k hk) (hQ k hk)).1
  choose! γ hγ hv using hex
  have h0 : ∀ y, 0 ≤ (∑ k ∈ s, w k • γ k) y := fun y => by
    rw [sum_apply]
    exact Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) ((hγ k hk).nonneg y)
  have m0 : (∑ k ∈ s, w k • γ k).mapDomain (fun y => y 0) = ∑ k ∈ s, w k • P k := ext_E fun f => by
    simp only [E_mapDomain, E_finset_sum, E_smul]
    exact Finset.sum_congr rfl fun k hk => by rw [← (hγ k hk).fst, E_mapDomain]
  have m1 : (∑ k ∈ s, w k • γ k).mapDomain (fun y => y 1) = ∑ k ∈ s, w k • Q k := ext_E fun f => by
    simp only [E_mapDomain, E_finset_sum, E_smul]
    exact Finset.sum_congr rfl fun k hk => by rw [← (hγ k hk).snd, E_mapDomain]
  have t : E (∑ k ∈ s, w k • γ k) (fun _ => 1) = 1 := by
    rw [E_finset_sum]
    refine (Finset.sum_congr rfl fun k hk => ?_).trans hw1
    have : E (γ k) (fun _ => 1) = 1 :=
      (E_mapDomain (fun y : Fin 2 → ℝ => y 0) (γ k) fun _ => 1).symm.trans
        ((hγ k hk).fst ▸ (hP k hk).total)
    rw [E_smul, this, mul_one]
  have h := E_mul_le_Mreal h0 t (fun y => y 0) fun y => y 1
  rw [m0, m1, E_finset_sum] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) h
  rw [E_smul, hv k hk]

/-- The excess `C(P, Q) = M(P, Q) - (∫ a dP) (∫ b dQ)`, the largest covariance of a coupling. -/
def excess (P Q : ℝ →₀ ℝ) : ℝ := Mreal P Q - mean P * mean Q

/-- **Nonnegativity**: the product coupling is admissible. -/
theorem excess_nonneg {P Q : ℝ →₀ ℝ} (hP : IsRealLaw P) (hQ : IsRealLaw Q) : 0 ≤ excess P Q := by
  let γ : (Fin 2 → ℝ) →₀ ℝ := ∑ a ∈ P.support, P a • Q.mapDomain fun b => ![a, b]
  have Eγ : ∀ f, E γ f = E P fun a => E Q fun b => f ![a, b] := fun f => by
    simp only [γ, E_finset_sum, E_smul, E_mapDomain]; rfl
  have h : E γ (fun y => y 0 * y 1) ≤ Mreal P Q := by
    refine (isGreatest_Mreal hP hQ).2 ⟨γ, ⟨fun y => ?_, ext_E fun f => ?_, ext_E fun f => ?_⟩, rfl⟩
    · classical
      rw [← E_indicator, Eγ]
      exact E_nonneg hP.nonneg fun a _ => E_nonneg hQ.nonneg fun b _ => by
        split_ifs <;> norm_num
    · rw [E_mapDomain, Eγ]
      exact E_congr fun a _ => E_const_of_total hQ.total (f a)
    · rw [E_mapDomain, Eγ]
      exact E_const_of_total hP.total (E Q f)
  have e : E γ (fun y => y 0 * y 1) = mean P * mean Q := by
    rw [Eγ, mean, ← E_fmul_right]
    exact E_congr fun a _ => E_fmul Q a fun b => b
  rw [excess]
  linarith

theorem mean_sum_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw1 : ∑ k ∈ s, w k = 1)
    (P : ι → ℝ →₀ ℝ) {a : ℝ} (hP : ∀ k ∈ s, mean (P k) = a) : mean (∑ k ∈ s, w k • P k) = a := by
  rw [mean, E_finset_sum, ← one_mul a, ← hw1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk => by rw [E_smul]; exact congrArg _ (hP k hk)

/-- Concavity of the excess over laws with fixed means. -/
theorem excess_concave {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k)
    (hw1 : ∑ k ∈ s, w k = 1) (P Q : ι → ℝ →₀ ℝ) (hP : ∀ k ∈ s, IsRealLaw (P k))
    (hQ : ∀ k ∈ s, IsRealLaw (Q k)) {a b : ℝ} (ha : ∀ k ∈ s, mean (P k) = a)
    (hb : ∀ k ∈ s, mean (Q k) = b) :
    ∑ k ∈ s, w k * excess (P k) (Q k) ≤ excess (∑ k ∈ s, w k • P k) (∑ k ∈ s, w k • Q k) := by
  have h := Mreal_concave s w hw hw1 P Q hP hQ
  have e : ∑ k ∈ s, w k * excess (P k) (Q k) = ∑ k ∈ s, w k * Mreal (P k) (Q k) - a * b := by
    rw [← one_mul (a * b), ← hw1, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk => by rw [excess, ha k hk, hb k hk]; ring
  rw [e, excess, mean_sum_smul s w hw1 P ha, mean_sum_smul s w hw1 Q hb]
  linarith

/-! ### Averaging at one rank -/

variable {d : ℕ}

/-- The average `(1/(d-1)) ∑_{k ≠ i} K i k` of the `d - 1` laws available to asset `i`. -/
def avgLaw (K : Fin d → Fin d → ℝ →₀ ℝ) (i : Fin d) : ℝ →₀ ℝ :=
  ∑ k ∈ Finset.univ.erase i, ((d : ℝ) - 1)⁻¹ • K i k

theorem sum_weights (hd : 2 ≤ d) (i : Fin d) :
    ∑ _k ∈ Finset.univ.erase i, ((d : ℝ) - 1)⁻¹ = 1 := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  exact mul_inv_cancel₀ (by linarith)

theorem weight_nonneg (hd : 2 ≤ d) : 0 ≤ ((d : ℝ) - 1)⁻¹ := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact inv_nonneg.mpr (by linarith)

theorem E_avgLaw (K : Fin d → Fin d → ℝ →₀ ℝ) (i : Fin d) (f : ℝ → ℝ) :
    E (avgLaw K i) f = ∑ k ∈ Finset.univ.erase i, ((d : ℝ) - 1)⁻¹ * E (K i k) f := by
  simp only [avgLaw, E_finset_sum, E_smul]

theorem isRealLaw_avgLaw (hd : 2 ≤ d) {K : Fin d → Fin d → ℝ →₀ ℝ} {i : Fin d}
    (hK : ∀ k, k ≠ i → IsRealLaw (K i k)) : IsRealLaw (avgLaw K i) := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [avgLaw, sum_apply]
    exact Finset.sum_nonneg fun k hk =>
      mul_nonneg (weight_nonneg hd) ((hK k (Finset.ne_of_mem_erase hk)).nonneg x)
  · rw [E_avgLaw]
    exact (Finset.sum_congr rfl fun k hk => by
      rw [(hK k (Finset.ne_of_mem_erase hk)).total, mul_one]).trans (sum_weights hd i)

/-- **The averaging inequality at one rank.** Pair the summand `j` of asset `i` with the summand
`i` of asset `j` and leave every other index fixed.  All other terms are nonnegative, so the averages
keep at least the fraction `1/(d-1)` of the excess of the pair `(i, j)`. -/
theorem averaged_excess (hd : 2 ≤ d) (K : Fin d → Fin d → ℝ →₀ ℝ) (x : Fin d → ℝ)
    (hK : ∀ i k, k ≠ i → IsRealLaw (K i k)) (hm : ∀ i k, k ≠ i → mean (K i k) = x i)
    {i j : Fin d} (hij : i ≠ j) :
    ((d : ℝ) - 1)⁻¹ * excess (K i j) (K j i) ≤ excess (avgLaw K i) (avgLaw K j) := by
  have hs : ∀ k, k ∈ Finset.univ.erase i ↔ Equiv.swap i j k ∈ Finset.univ.erase j := fun k => by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    rw [not_iff_not, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have ej : avgLaw K j =
      ∑ k ∈ Finset.univ.erase i, ((d : ℝ) - 1)⁻¹ • K j (Equiv.swap i j k) :=
    (Finset.sum_equiv (Equiv.swap i j) hs fun _ _ => rfl).symm
  have hne : ∀ k ∈ Finset.univ.erase i, Equiv.swap i j k ≠ j := fun k hk =>
    Finset.ne_of_mem_erase ((hs k).mp hk)
  have h := excess_concave (Finset.univ.erase i) (fun _ => ((d : ℝ) - 1)⁻¹)
    (fun _ _ => weight_nonneg hd) (sum_weights hd i) (fun k => K i k)
    (fun k => K j (Equiv.swap i j k)) (fun k hk => hK i k (Finset.ne_of_mem_erase hk))
    (fun k hk => hK j _ (hne k hk)) (fun k hk => hm i k (Finset.ne_of_mem_erase hk))
    fun k hk => hm j _ (hne k hk)
  rw [← ej] at h
  refine le_trans ?_ h
  have := Finset.single_le_sum
    (f := fun k => ((d : ℝ) - 1)⁻¹ * excess (K i k) (K j (Equiv.swap i j k)))
    (fun k hk => mul_nonneg (weight_nonneg hd)
      (excess_nonneg (hK i k (Finset.ne_of_mem_erase hk)) (hK j _ (hne k hk))))
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  simpa only [Equiv.swap_apply_right] using this

/-! ### Martingale laws on the line -/

/-- `π` is a finitely supported martingale law of `n` assets on `ℝ` with scalar date-one marginals
`μ i` and date-two marginals `ν i`. -/
structure IsRealMartingaleLaw {n : ℕ} (μ ν : Fin n → ℝ →₀ ℝ) (π : PathLaw n) : Prop where
  nonneg : ∀ z, 0 ≤ π z
  total : E π (fun _ => 1) = 1
  initial : ∀ i, π.mapDomain (fun z => z.1 i) = μ i
  terminal : ∀ i, π.mapDomain (fun z => z.2 i) = ν i
  martingale : ∀ (x : Fin n → ℝ) (i : Fin n),
    E π (fun z => if z.1 = x then z.2 i - x i else 0) = 0

theorem IsMartingaleLaw.real {n : ℕ} {μ ν : Fin n → ℝ →₀ ℝ} {π : PathLaw n}
    (h : IsMartingaleLaw μ ν π) : IsRealMartingaleLaw μ ν π :=
  ⟨h.nonneg, h.total, h.initial, h.terminal, h.martingale⟩

namespace IsRealMartingaleLaw

variable {n : ℕ} {μ ν : Fin n → ℝ →₀ ℝ} {π : PathLaw n}

theorem E_initial (h : IsRealMartingaleLaw μ ν π) (i : Fin n) (f : ℝ → ℝ) :
    E π (fun z => f (z.1 i)) = E (μ i) f := by rw [← h.initial i, E_mapDomain]

theorem E_terminal (h : IsRealMartingaleLaw μ ν π) (i : Fin n) (f : ℝ → ℝ) :
    E π (fun z => f (z.2 i)) = E (ν i) f := by rw [← h.terminal i, E_mapDomain]

theorem law_initial (h : IsRealMartingaleLaw μ ν π) (i : Fin n) : IsRealLaw (μ i) := by
  rw [← h.initial i]; exact .map h.nonneg h.total _

theorem law_terminal (h : IsRealMartingaleLaw μ ν π) (i : Fin n) : IsRealLaw (ν i) := by
  rw [← h.terminal i]; exact .map h.nonneg h.total _

/-- The martingale property tested against an arbitrary function of `X`. -/
theorem test (h : IsRealMartingaleLaw μ ν π) (g : (Fin n → ℝ) → ℝ) (i : Fin n) :
    E π (fun z => g z.1 * (z.2 i - z.1 i)) = 0 := by
  classical
  have key : E π (fun z => g z.1 * (z.2 i - z.1 i)) =
      ∑ x ∈ π.support.image Prod.fst,
        g x * E π (fun z => if z.1 = x then z.2 i - x i else 0) := by
    simp only [E, Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.sum_eq_single z.1]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · intro hb; exact absurd (Finset.mem_image_of_mem _ hz) hb
  rw [key]
  exact Finset.sum_eq_zero fun x _ => by rw [h.martingale]; ring

/-- Constructor from the marginals and the tested martingale property. -/
theorem of_test [NeZero n] (hμ : ∀ i, IsRealLaw (μ i)) (nonneg : ∀ z, 0 ≤ π z)
    (initial : ∀ i f, E π (fun z => f (z.1 i)) = E (μ i) f)
    (terminal : ∀ i f, E π (fun z => f (z.2 i)) = E (ν i) f)
    (test : ∀ (g : (Fin n → ℝ) → ℝ) i, E π (fun z => g z.1 * (z.2 i - z.1 i)) = 0) :
    IsRealMartingaleLaw μ ν π := by
  classical
  refine ⟨nonneg, ?_, fun i => ext_E fun f => by rw [E_mapDomain, initial],
    fun i => ext_E fun f => by rw [E_mapDomain, terminal], fun x i => ?_⟩
  · rw [initial 0 (fun _ => 1), (hμ 0).total]
  · refine Eq.trans (E_congr fun z _ => ?_) (test (fun y => if y = x then 1 else 0) i)
    by_cases h : z.1 = x <;> simp [h]

theorem mem_supports (h : IsRealMartingaleLaw μ ν π) {z} (hz : z ∈ π.support) (i : Fin n) :
    z.1 i ∈ (μ i).support ∧ z.2 i ∈ (ν i).support := by
  have h1 := mem_support_mapDomain (g := fun z => z.1 i) h.nonneg hz
  have h2 := mem_support_mapDomain (g := fun z => z.2 i) h.nonneg hz
  rw [h.initial i] at h1
  rw [h.terminal i] at h2
  exact ⟨h1, h2⟩

theorem kernel_mean (h : IsRealMartingaleLaw μ ν π) {x : Fin n → ℝ}
    (hx : x ∈ (dateOne π).support) (i : Fin n) : E (kernel π x) (fun y => y i) = x i := by
  have h0 : E (kernel π x) (fun y => y i - x i) = 0 := by
    rw [E_kernel, h.martingale x i, mul_zero]
  rw [E_fsub, E_const_of_total (kernel_total hx)] at h0
  linarith

/-- The projection of a martingale law onto assets `i, j` is a martingale law. -/
theorem project (h : IsRealMartingaleLaw μ ν π) (i j : Fin n) :
    IsRealMartingaleLaw ![μ i, μ j] ![ν i, ν j]
      (π.mapDomain fun z => (![z.1 i, z.1 j], ![z.2 i, z.2 j])) := by
  refine .of_test (fun k => ?_) (mapDomain_nonneg h.nonneg) (fun k f => ?_)
    (fun k f => ?_) (fun g k => ?_)
  · fin_cases k; exacts [h.law_initial i, h.law_initial j]
  · rw [E_mapDomain]; fin_cases k; exacts [h.E_initial i f, h.E_initial j f]
  · rw [E_mapDomain]; fin_cases k; exacts [h.E_terminal i f, h.E_terminal j f]
  · rw [E_mapDomain]; fin_cases k
    exacts [h.test (fun x => g ![x i, x j]) i, h.test (fun x => g ![x i, x j]) j]

theorem mean_eq (h : IsRealMartingaleLaw μ ν π) (i : Fin n) : mean (ν i) = mean (μ i) := by
  have := h.test (fun _ => 1) i
  simp only [one_mul] at this
  rw [E_fsub, h.E_terminal i fun y => y, h.E_initial i fun y => y] at this
  exact sub_eq_zero.mp this

/-- Applying one map `φ` with affine inverse to every coordinate at both dates. -/
theorem affine [NeZero n] (h : IsRealMartingaleLaw μ ν π) (a b : ℝ) :
    IsRealMartingaleLaw (fun i => (μ i).mapDomain fun y => a + b * y)
      (fun i => (ν i).mapDomain fun y => a + b * y)
      (π.mapDomain fun z => (fun i => a + b * z.1 i, fun i => a + b * z.2 i)) := by
  refine .of_test (fun i => .map (h.law_initial i).nonneg (h.law_initial i).total _)
    (mapDomain_nonneg h.nonneg) (fun i f => ?_) (fun i f => ?_) fun g i => ?_
  · rw [E_mapDomain, E_mapDomain]; exact h.E_initial i fun y => f (a + b * y)
  · rw [E_mapDomain, E_mapDomain]; exact h.E_terminal i fun y => f (a + b * y)
  · rw [E_mapDomain]
    refine Eq.trans (E_congr fun z _ => ?_) (h.test (fun x => g (fun i => a + b * x i) * b) i)
    dsimp only
    ring

end IsRealMartingaleLaw

/-- **Two-asset reduction on the line.** -/
theorem two_asset_reduction_real {μ ν : Fin 2 → ℝ →₀ ℝ} {π : PathLaw 2}
    (h : IsRealMartingaleLaw μ ν π) :
    ∃ π', IsRealMartingaleLaw μ ν π' ∧ IsComonotone π' ∧ pairValue π ≤ pairValue π' := by
  classical
  obtain ⟨a, R, hR, hbox⟩ := exists_affine_box
    (Finset.univ.biUnion fun i => (μ i).support ∪ (ν i).support)
  have hbox' : ∀ i y, y ∈ (μ i).support ∪ (ν i).support → (-a / R) + R⁻¹ * y ∈ Set.Icc (0:ℝ) 1 := by
    intro i y hy
    have := hbox y (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩)
    have e : (-a / R) + R⁻¹ * y = (y - a) / R := by field_simp; ring
    rwa [e]
  have h' := h.affine (-a / R) R⁻¹
  have hu : IsMartingaleLaw (fun i => (μ i).mapDomain fun y => -a / R + R⁻¹ * y)
      (fun i => (ν i).mapDomain fun y => -a / R + R⁻¹ * y)
      (π.mapDomain fun z => (fun i => -a / R + R⁻¹ * z.1 i, fun i => -a / R + R⁻¹ * z.2 i)) := by
    refine ⟨h'.nonneg, h'.total, fun z hz i => ?_, h'.initial, h'.terminal, h'.martingale⟩
    obtain ⟨w, hw, rfl⟩ := exists_of_mem_mapDomain hz
    exact ⟨hbox' i _ (Finset.mem_union_left _ (h.mem_supports hw i).1),
      hbox' i _ (Finset.mem_union_right _ (h.mem_supports hw i).2)⟩
  obtain ⟨ρ, hρ, hc, hv⟩ := two_asset_reduction hu
  have back : ∀ P : ℝ →₀ ℝ,
      (P.mapDomain fun y => -a / R + R⁻¹ * y).mapDomain (fun y => a + R * y) = P := fun P =>
    ext_E fun f => by
      rw [E_mapDomain, E_mapDomain]
      refine E_congr fun y _ => congrArg f ?_
      field_simp
      ring
  have hb := hρ.real.affine a R
  simp only [back] at hb
  have val : ∀ {μ' ν' : Fin 2 → ℝ →₀ ℝ} {τ : PathLaw 2}, IsRealMartingaleLaw μ' ν' τ →
      ∀ a b : ℝ, pairValue (τ.mapDomain fun z => (fun i => a + b * z.1 i, fun i => a + b * z.2 i)) =
        a ^ 2 + a * b * (mean (ν' 0) + mean (ν' 1)) + b ^ 2 * pairValue τ := by
    intro μ' ν' τ hτ a b
    have e0 : mean (ν' 0) = E τ fun z => z.2 0 := (hτ.E_terminal 0 fun y => y).symm
    have e1 : mean (ν' 1) = E τ fun z => z.2 1 := (hτ.E_terminal 1 fun y => y).symm
    rw [pairValue, E_mapDomain, e0, e1, pairValue, ← E_fadd, ← E_fmul, ← E_fmul,
      ← E_const_of_total hτ.total (a ^ 2), ← E_fadd, ← E_fadd]
    exact E_congr fun z _ => by ring
  refine ⟨_, hb, ?_, ?_⟩
  · intro z hz z' hz'
    obtain ⟨w, hw, rfl⟩ := exists_of_mem_mapDomain hz
    obtain ⟨w', hw', rfl⟩ := exists_of_mem_mapDomain hz'
    have mono : ∀ u v : Fin 2 → ℝ, u ≤ v → (fun i => a + R * u i) ≤ fun i => a + R * v i :=
      fun u v huv i => by
        have := mul_le_mul_of_nonneg_left (huv i) hR.le
        dsimp only
        linarith
    exact (hc w hw w' hw').imp (mono _ _) (mono _ _)
  · have hv' := mul_le_mul_of_nonneg_left hv (sq_nonneg R)
    rw [val hρ.real a R]
    have e := val h (-a / R) R⁻¹
    have t : ∀ i, mean ((ν i).mapDomain fun y => -a / R + R⁻¹ * y) = -a / R + R⁻¹ * mean (ν i) :=
      fun i => by
        rw [mean, E_mapDomain, E_fadd, E_fmul, E_const_of_total (h.law_terminal i).total]; rfl
    rw [e] at hv'
    rw [t, t]
    have l : R ^ 2 * ((-a / R) ^ 2 + -a / R * R⁻¹ * (mean (ν 0) + mean (ν 1))
        + R⁻¹ ^ 2 * pairValue π) = a ^ 2 - a * (mean (ν 0) + mean (ν 1)) + pairValue π := by
      field_simp
      ring
    have r : a * R * (-a / R + R⁻¹ * mean (ν 0) + (-a / R + R⁻¹ * mean (ν 1))) =
        -2 * a ^ 2 + a * (mean (ν 0) + mean (ν 1)) := by
      field_simp
      ring
    rw [l] at hv'
    rw [r]
    linarith

/-! ### Payoff, pair sums and volatilities -/

/-- Sum over the unordered pairs `i < j`. -/
def pairSum (f : Fin d → Fin d → ℝ) : ℝ := ∑ i, ∑ j, if i < j then f i j else 0

theorem pairSum_congr {f g : Fin d → Fin d → ℝ} (h : ∀ i j, i < j → f i j = g i j) :
    pairSum f = pairSum g :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split_ifs with hij
    exacts [h i j hij, rfl]

theorem pairSum_mono {f g : Fin d → Fin d → ℝ} (h : ∀ i j, i < j → f i j ≤ g i j) :
    pairSum f ≤ pairSum g :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    split_ifs with hij
    exacts [h i j hij, le_rfl]

theorem pairSum_add (f g : Fin d → Fin d → ℝ) :
    pairSum (fun i j => f i j + g i j) = pairSum f + pairSum g := by
  simp only [pairSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem pairSum_mul (c : ℝ) (f : Fin d → Fin d → ℝ) :
    pairSum (fun i j => c * f i j) = c * pairSum f := by
  simp only [pairSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem pairSum_sub (f g : Fin d → Fin d → ℝ) :
    pairSum (fun i j => f i j - g i j) = pairSum f - pairSum g := by
  have := pairSum_add f fun i j => (-1) * g i j
  rw [pairSum_mul] at this
  rw [sub_eq_add_neg, ← neg_one_mul, ← this]
  exact pairSum_congr fun i j _ => by ring

theorem E_pairSum {β : Type*} (π : β →₀ ℝ) (f : Fin d → Fin d → β → ℝ) :
    E π (fun z => pairSum fun i j => f i j z) = pairSum fun i j => E π (f i j) := by
  simp only [pairSum, E, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The last index splits off from a sum over pairs. -/
theorem pairSum_succ {m : ℕ} (f : Fin (m + 1) → Fin (m + 1) → ℝ) :
    pairSum f = pairSum (fun i j : Fin m => f i.castSucc j.castSucc)
      + ∑ i : Fin m, f i.castSucc (Fin.last m) := by
  simp only [pairSum]
  rw [Fin.sum_univ_castSucc]
  have h0 : ∑ j, (if Fin.last m < j then f (Fin.last m) j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right (not_lt.mpr (Fin.le_last j))
  rw [h0, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc, ite_eq_left (Fin.castSucc_lt_last i)]
  simp only [Fin.castSucc_lt_castSucc_iff]

/-- The payoff `c_d(y) = ∑_{i<j} yᵢ yⱼ`. -/
def payoffD (y : Fin d → ℝ) : ℝ := pairSum fun i j => y i * y j

theorem payoffD_three (y : Fin 3 → ℝ) : payoffD y = payoff y := by
  simp [payoffD, payoff, pairSum, Fin.sum_univ_three]

/-- Expected payoff of a `d`-asset law. -/
def valueD (π : PathLaw d) : ℝ := E π fun z => payoffD z.2

theorem valueD_three (π : PathLaw 3) : valueD π = value π :=
  E_congr fun z _ => payoffD_three z.2

theorem valueD_eq (π : PathLaw d) : valueD π = pairSum fun i j => E π fun z => z.2 i * z.2 j :=
  E_pairSum π fun i j z => z.2 i * z.2 j

/-- Increment variance `τ² = ∫ y² dν - ∫ x² dμ = E (Y - X)²`. -/
def tauSq (μ ν : ℝ →₀ ℝ) : ℝ := E ν (fun y => y ^ 2) - E μ fun x => x ^ 2

/-- Terminal variance `σ² = ∫ y² dν - (∫ y dν)²`. -/
def sigmaSq (ν : ℝ →₀ ℝ) : ℝ := E ν (fun y => y ^ 2) - mean ν ^ 2

/-- `S_τ = ∑_{i<j} τᵢ τⱼ`. -/
def Stau (μ ν : Fin d → ℝ →₀ ℝ) : ℝ :=
  pairSum fun i j => √(tauSq (μ i) (ν i)) * √(tauSq (μ j) (ν j))

/-- `S_σ = ∑_{i<j} σᵢ σⱼ`. -/
def Ssigma (ν : Fin d → ℝ →₀ ℝ) : ℝ := pairSum fun i j => √(sigmaSq (ν i)) * √(sigmaSq (ν j))

/-- `B = ∑_{i<j} ∫ xᵢ xⱼ du`, the comonotone product sum of the date-one marginals. -/
def Bsum (μ : Fin d → ℝ →₀ ℝ) : ℝ := pairSum fun i j => Mreal (μ i) (μ j)

theorem IsRealMartingaleLaw.tauSq_eq {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d}
    (h : IsRealMartingaleLaw μ ν π) (i : Fin d) :
    tauSq (μ i) (ν i) = E π fun z => (z.2 i - z.1 i) ^ 2 := by
  have t := h.test (fun x => x i) i
  rw [tauSq, ← h.E_terminal i fun y => y ^ 2, ← h.E_initial i fun y => y ^ 2]
  have e : E π (fun z => (z.2 i - z.1 i) ^ 2) = E π (fun z => z.2 i ^ 2) - E π (fun z => z.1 i ^ 2)
      - 2 * E π fun z => z.1 i * (z.2 i - z.1 i) := by
    rw [← E_fmul, ← E_fsub, ← E_fsub]
    exact E_congr fun z _ => by ring
  rw [e, t]; ring

theorem sq_mean_le {P : ℝ →₀ ℝ} (hP : IsRealLaw P) : mean P ^ 2 ≤ E P fun x => x ^ 2 := by
  have h : 0 ≤ E P fun x => (x - mean P) ^ 2 := E_nonneg hP.nonneg fun _ _ => sq_nonneg _
  have e : E P (fun x => (x - mean P) ^ 2) = E P (fun x => x ^ 2) - 2 * mean P * mean P
      + mean P ^ 2 := by
    generalize hm : mean P = m
    rw [mean] at hm
    conv_rhs => rw [← E_const_of_total hP.total (m ^ 2)]
    have e2 : 2 * m * m = E P fun x => 2 * m * x := by rw [E_fmul, hm]
    rw [e2, ← E_fsub, ← E_fadd]
    exact E_congr fun x _ => by ring
  rw [e] at h
  nlinarith

theorem IsRealMartingaleLaw.tauSq_le {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d}
    (h : IsRealMartingaleLaw μ ν π) (i : Fin d) : tauSq (μ i) (ν i) ≤ sigmaSq (ν i) := by
  have := sq_mean_le (h.law_initial i)
  rw [tauSq, sigmaSq, h.mean_eq i]
  linarith

theorem Stau_le_Ssigma {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsRealMartingaleLaw μ ν π) :
    Stau μ ν ≤ Ssigma ν :=
  pairSum_mono fun i j _ => mul_le_mul (Real.sqrt_le_sqrt (h.tauSq_le i))
    (Real.sqrt_le_sqrt (h.tauSq_le j)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Cauchy-Schwarz for a finitely supported nonnegative measure. -/
theorem E_mul_le_sqrt {β : Type*} {π : β →₀ ℝ} (hπ : ∀ z, 0 ≤ π z) (f g : β → ℝ) :
    E π (fun z => f z * g z) ≤ √(E π fun z => f z ^ 2) * √(E π fun z => g z ^ 2) := by
  have h : (E π fun z => f z * g z) ^ 2 ≤ (E π fun z => f z ^ 2) * E π fun z => g z ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => mul_nonneg (hπ z) (sq_nonneg _))
      (fun z _ => mul_nonneg (hπ z) (sq_nonneg _)) fun z _ => le_of_eq (by ring)
  rw [← Real.sqrt_mul (E_nonneg hπ fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le h

/-- For any pair martingale law, `E[Y₁Y₂] - ∫ x₁ x₂ du ≤ τ₁ τ₂`. -/
theorem pairValue_sub_le {μ ν : Fin 2 → ℝ →₀ ℝ} {π : PathLaw 2} (h : IsRealMartingaleLaw μ ν π) :
    pairValue π - Mreal (μ 0) (μ 1) ≤ √(tauSq (μ 0) (ν 0)) * √(tauSq (μ 1) (ν 1)) := by
  have h1 := E_mul_le_Mreal h.nonneg h.total (fun z => z.1 0) fun z => z.1 1
  rw [h.initial 0, h.initial 1] at h1
  have h2 := E_mul_le_sqrt h.nonneg (fun z => z.2 0 - z.1 0) fun z => z.2 1 - z.1 1
  rw [← h.tauSq_eq 0, ← h.tauSq_eq 1] at h2
  have e : pairValue π = E π (fun z => z.1 0 * z.1 1)
      + E π (fun z => (z.2 0 - z.1 0) * (z.2 1 - z.1 1)) + E π (fun z => z.1 0 * (z.2 1 - z.1 1))
      + E π fun z => z.1 1 * (z.2 0 - z.1 0) := by
    rw [pairValue, ← E_fadd, ← E_fadd, ← E_fadd]
    exact E_congr fun z _ => by ring
  rw [e, h.test (fun x => x 0) 1, h.test (fun x => x 1) 0]
  linarith

/-! ### The averaged comonotone law -/

/-- The conditional law of asset `i` at date-one state `x` in its pair model with asset `k`. -/
def condLaw (π : Fin d → Fin d → PathLaw 2) (x : Fin d → ℝ) (i k : Fin d) : ℝ →₀ ℝ :=
  if i < k then (kernel (π i k) ![x i, x k]).mapDomain fun y => y 0
  else (kernel (π k i) ![x k, x i]).mapDomain fun y => y 1

/-- A family of comonotone pair models, one for each pair `i < j`. -/
structure IsPairFamily (μ ν : Fin d → ℝ →₀ ℝ) (π : Fin d → Fin d → PathLaw 2) : Prop where
  law : ∀ i j, i < j → IsRealMartingaleLaw ![μ i, μ j] ![ν i, ν j] (π i j)
  comono : ∀ i j, i < j → IsComonotone (π i j)

/-- `ρ` is the averaged mixture of the pair models `π`: in every date-one state the terminal law is
the common quantile (chain) coupling of the averages `P̄ᵢ = (1/(d-1)) ∑_{k ≠ i} P_{ik}`. -/
def IsAveragedMixture (π : Fin d → Fin d → PathLaw 2) (ρ : PathLaw d) : Prop :=
  ∀ x ∈ (dateOne ρ).support, IsChainLaw (kernel ρ x) ∧
    ∀ i, (kernel ρ x).mapDomain (fun y => y i) = avgLaw (condLaw π x) i

theorem exists_ne_index (hd : 2 ≤ d) (i : Fin d) : ∃ k : Fin d, k ≠ i := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  exact exists_ne i

theorem IsPairFamily.laws {μ ν : Fin d → ℝ →₀ ℝ} {π : Fin d → Fin d → PathLaw 2}
    (h : IsPairFamily μ ν π) (hd : 2 ≤ d) (i : Fin d) : IsRealLaw (μ i) ∧ IsRealLaw (ν i) := by
  obtain ⟨k, hk⟩ := exists_ne_index hd i
  rcases lt_or_gt_of_ne hk with hk | hk
  · exact ⟨(h.law k i hk).law_initial 1, (h.law k i hk).law_terminal 1⟩
  · exact ⟨(h.law i k hk).law_initial 0, (h.law i k hk).law_terminal 0⟩

/-- The date-one law of a comonotone pair model is the projection of the `d`-asset chain law. -/
theorem dateOne_eq_pair {μ ν : Fin d → ℝ →₀ ℝ} {r : (Fin d → ℝ) →₀ ℝ} (hr : ∀ x, 0 ≤ r x)
    (hc : IsChainLaw r) (hm : ∀ i, r.mapDomain (fun x => x i) = μ i) (i j : Fin d) {π : PathLaw 2}
    (h : IsRealMartingaleLaw ![μ i, μ j] ![ν i, ν j] π) (hπ : IsComonotone π) :
    dateOne π = r.mapDomain fun x => ![x i, x j] := by
  refine chain_unique (dateOne_nonneg h.nonneg) (mapDomain_nonneg hr) ?_ ?_ fun k => ?_
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := exists_of_mem_mapDomain hx
    obtain ⟨w, hw, rfl⟩ := exists_of_mem_mapDomain hy
    exact hπ z hz w hw
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := exists_of_mem_mapDomain hx
    obtain ⟨w, hw, rfl⟩ := exists_of_mem_mapDomain hy
    have mono : ∀ a b : Fin d → ℝ, a ≤ b → ![a i, a j] ≤ ![b i, b j] := fun a b hab k => by
      fin_cases k
      exacts [hab i, hab j]
    exact (hc z hz w hw).imp (mono z w) (mono w z)
  · refine ext_E fun f => ?_
    rw [dateOne, E_mapDomain, E_mapDomain, E_mapDomain, E_mapDomain, h.E_initial k f]
    fin_cases k
    · change E (μ i) f = E r fun x => f (x i)
      rw [← hm i, E_mapDomain]
    · change E (μ j) f = E r fun x => f (x j)
      rw [← hm j, E_mapDomain]

/-- **The averaging theorem.** For every family of comonotone pair models with marginals `μ, ν`, the
averaged mixture is a comonotone martingale law with the same `2d` marginals, and its loss against
the pair sum is at most `(d-2)/(d-1)` times (pair sum minus `B`). -/
theorem averaged_mixture (hd : 2 ≤ d) {μ ν : Fin d → ℝ →₀ ℝ} {π : Fin d → Fin d → PathLaw 2}
    (h : IsPairFamily μ ν π) :
    ∃ ρ : PathLaw d, IsRealMartingaleLaw μ ν ρ ∧ IsComonotone ρ ∧ IsAveragedMixture π ρ ∧
      pairSum (fun i j => pairValue (π i j)) - valueD ρ ≤
        ((d : ℝ) - 2) / (d - 1) * (pairSum (fun i j => pairValue (π i j)) - Bsum μ) := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hμ := fun i => (h.laws hd i).1
  obtain ⟨r, hr, hrc, hrm⟩ := exists_chain_coupling μ (fun i => (hμ i).nonneg) 1
    fun i => (hμ i).total
  have hr1 : E r (fun _ => 1) = 1 := by
    have := (hμ 0).total
    rwa [← hrm 0, E_mapDomain] at this
  have hproj : ∀ i j, i < j → dateOne (π i j) = r.mapDomain fun x => ![x i, x j] := fun i j hij =>
    dateOne_eq_pair hr hrc hrm i j (h.law i j hij) (h.comono i j hij)
  have hrow : ∀ x ∈ r.support, ∀ i j, i < j → ![x i, x j] ∈ (dateOne (π i j)).support :=
    fun x hx i j hij => by
      rw [hproj i j hij]
      exact mem_support_mapDomain (g := fun x : Fin d → ℝ => ![x i, x j]) hr hx
  -- the conditional laws have the right mass and mean
  have hK : ∀ x ∈ r.support, ∀ i k, k ≠ i → IsRealLaw (condLaw π x i k) := fun x hx i k hk => by
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [condLaw, ite_eq_right (not_lt.mpr hk.le)]
      exact .map (kernel_nonneg (h.law k i hk).nonneg _) (kernel_total (hrow x hx k i hk)) _
    · rw [condLaw, ite_eq_left hk]
      exact .map (kernel_nonneg (h.law i k hk).nonneg _) (kernel_total (hrow x hx i k hk)) _
  have hKm : ∀ x ∈ r.support, ∀ i k, k ≠ i → mean (condLaw π x i k) = x i := fun x hx i k hk => by
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [condLaw, ite_eq_right (not_lt.mpr hk.le), mean, E_mapDomain]
      exact (h.law k i hk).kernel_mean (hrow x hx k i hk) 1
    · rw [condLaw, ite_eq_left hk, mean, E_mapDomain]
      exact (h.law i k hk).kernel_mean (hrow x hx i k hk) 0
  -- integrating a conditional law over the rows gives back the terminal marginal
  have hback : ∀ i j, i < j → ∀ g : (Fin 2 → ℝ) → ℝ,
      E r (fun x => E (kernel (π i j) ![x i, x j]) g) = E (π i j) fun z => g z.2 :=
    fun i j hij g => by
      rw [disintegration (h.law i j hij).nonneg, hproj i j hij, E_mapDomain]
  have hKν : ∀ i k, k ≠ i → ∀ f : ℝ → ℝ, E r (fun x => E (condLaw π x i k) f) = E (ν i) f :=
    fun i k hk f => by
      rcases lt_or_gt_of_ne hk with hk | hk
      · simp only [condLaw, ite_eq_right (not_lt.mpr hk.le), E_mapDomain]
        rw [hback k i hk fun y => f (y 1)]
        exact (h.law k i hk).E_terminal 1 f
      · simp only [condLaw, ite_eq_left hk, E_mapDomain]
        rw [hback i k hk fun y => f (y 0)]
        exact (h.law i k hk).E_terminal 0 f
  -- common quantile coupling of the averages on every row
  have hR : ∀ x ∈ r.support, ∃ R : (Fin d → ℝ) →₀ ℝ, (∀ y, 0 ≤ R y) ∧ IsChainLaw R ∧
      ∀ i, R.mapDomain (fun y => y i) = avgLaw (condLaw π x) i := fun x hx =>
    exists_chain_coupling _ (fun i => (isRealLaw_avgLaw hd (hK x hx i)).nonneg) 1
      fun i => (isRealLaw_avgLaw hd (hK x hx i)).total
  choose! R hR0 hRc hRm using hR
  have hRE : ∀ x ∈ r.support, ∀ i (f : ℝ → ℝ), E (R x) (fun y => f (y i)) =
      ∑ k ∈ Finset.univ.erase i, ((d : ℝ) - 1)⁻¹ * E (condLaw π x i k) f := fun x hx i f => by
    rw [← E_avgLaw, ← hRm x hx i, E_mapDomain]
  have hR1 : ∀ x ∈ r.support, E (R x) (fun _ => 1) = 1 := fun x hx => by
    have := (isRealLaw_avgLaw hd (hK x hx 0)).total
    rwa [← hRm x hx 0, E_mapDomain] at this
  have hRmean : ∀ x ∈ r.support, ∀ i, E (R x) (fun y => y i) = x i := fun x hx i => by
    have := mean_sum_smul (Finset.univ.erase i) (fun _ => ((d : ℝ) - 1)⁻¹) (sum_weights hd i)
      (condLaw π x i) fun k hk => hKm x hx i k (Finset.ne_of_mem_erase hk)
    change mean (avgLaw (condLaw π x) i) = x i at this
    rwa [← hRm x hx i, mean, E_mapDomain] at this
  let ρ : PathLaw d := ∑ x ∈ r.support, r x • push x (R x)
  have Eρ : ∀ f, E ρ f = E r fun x => E (R x) fun y => f (x, y) := fun f => by
    simp only [ρ, E_finset_sum, E_smul, E_push]; rfl
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => by
    rw [← E_indicator, Eρ]
    exact E_nonneg hr fun x hx => E_nonneg (hR0 x hx) fun y _ => by split_ifs <;> norm_num
  have hdate : dateOne ρ = r := ext_E fun f => by
    rw [dateOne, E_mapDomain, Eρ]
    exact E_congr fun x hx => E_const_of_total (hR1 x hx) (f x)
  have hker : ∀ x ∈ r.support, kernel ρ x = R x := fun x hx => ext_E fun g => by
    rw [E_kernel, hdate, Eρ]
    have e : E r (fun x' => E (R x') fun y => if (x', y).1 = x then g (x', y).2 else 0) =
        E (R x) g * r x := by
      rw [← E_indicator r x, ← E_fmul]
      refine E_congr fun x' _ => ?_
      by_cases hx' : x' = x
      · subst hx'; simp
      · simp [hx']
    rw [e, mul_comm, mul_assoc, mul_inv_cancel₀ (Finsupp.mem_support_iff.mp hx), mul_one]
  refine ⟨ρ, .of_test hμ hρ0 (fun i f => ?_) (fun i f => ?_) (fun g i => ?_), ?_, ?_, ?_⟩
  · rw [Eρ, ← hrm i, E_mapDomain]
    exact E_congr fun x hx => E_const_of_total (hR1 x hx) (f (x i))
  · rw [Eρ, E_congr (hRE · · i f)]
    have e : E r (fun x => ∑ k ∈ Finset.univ.erase i, ((d : ℝ) - 1)⁻¹ * E (condLaw π x i k) f) =
        ∑ k ∈ Finset.univ.erase i, ((d : ℝ) - 1)⁻¹ * E r fun x => E (condLaw π x i k) f := by
      simp only [← E_fmul]
      simp only [E, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [e, Finset.sum_congr rfl fun k hk => by rw [hKν i k (Finset.ne_of_mem_erase hk) f],
      ← Finset.sum_mul, sum_weights hd i, one_mul]
  · rw [Eρ, ← E_zero_fun r]
    refine E_congr fun x hx => ?_
    dsimp only
    rw [E_fmul, E_fsub, E_const_of_total (hR1 x hx), hRmean x hx i, sub_self, mul_zero]
  · intro z hz z' hz'
    have a := mem_support_mapDomain (g := Prod.fst) hρ0 hz
    have a' := mem_support_mapDomain (g := Prod.fst) hρ0 hz'
    change z.1 ∈ (dateOne ρ).support at a
    change z'.1 ∈ (dateOne ρ).support at a'
    rw [hdate] at a a'
    exact hrc _ a _ a'
  · intro x hx
    rw [hdate] at hx
    rw [hker x hx]
    exact ⟨hRc x hx, hRm x hx⟩
  · -- the loss, pair by pair
    have hpair : ∀ i j, i < j → Mreal (μ i) (μ j)
        + ((d : ℝ) - 1)⁻¹ * (pairValue (π i j) - Mreal (μ i) (μ j)) ≤ E ρ fun z => z.2 i * z.2 j := by
      intro i j hij
      have hB : Mreal (μ i) (μ j) = E r fun x => x i * x j := by
        rw [E_mul_eq_Mreal hr hr1 (hrc.comono i j), hrm i, hrm j]
      have hW : pairValue (π i j) =
          E r fun x => E (kernel (π i j) ![x i, x j]) fun y => y 0 * y 1 :=
        (hback i j hij fun y => y 0 * y 1).symm
      rw [hB, hW, Eρ, ← E_fsub, ← E_fmul, ← E_fadd]
      refine E_mono hr fun x hx => ?_
      have hne : i ≠ j := hij.ne
      have a := averaged_excess hd (condLaw π x) x (hK x hx) (hKm x hx) hne
      have ex : ∀ i j, j ≠ i → excess (condLaw π x i j) (condLaw π x j i) =
          Mreal (condLaw π x i j) (condLaw π x j i) - x i * x j := fun i j hij => by
        rw [excess, hKm x hx i j hij, hKm x hx j i hij.symm]
      have m : ∀ i, mean (avgLaw (condLaw π x) i) = x i := fun i => by
        rw [← hRm x hx i, mean, E_mapDomain, hRmean x hx i]
      have b := E_mul_le_Mreal (kernel_nonneg (h.law i j hij).nonneg ![x i, x j])
        (kernel_total (hrow x hx i j hij)) (fun y => y 0) fun y => y 1
      have c1 : condLaw π x i j = (kernel (π i j) ![x i, x j]).mapDomain fun y => y 0 := by
        rw [condLaw, ite_eq_left hij]
      have c2 : condLaw π x j i = (kernel (π i j) ![x i, x j]).mapDomain fun y => y 1 := by
        rw [condLaw, ite_eq_right (not_lt.mpr hij.le)]
      rw [← c1, ← c2] at b
      rw [ex i j hne.symm, excess, m i, m j] at a
      have q : E (R x) (fun y => y i * y j) =
          Mreal (avgLaw (condLaw π x) i) (avgLaw (condLaw π x) j) := by
        rw [E_mul_eq_Mreal (hR0 x hx) (hR1 x hx) ((hRc x hx).comono i j), hRm x hx i, hRm x hx j]
      dsimp only
      rw [q]
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right b (x i * x j)) (weight_nonneg hd)
      linarith
    have hsum := pairSum_mono hpair
    rw [← valueD_eq, pairSum_add, pairSum_mul, pairSum_sub] at hsum
    change Bsum μ + ((d : ℝ) - 1)⁻¹ * (pairSum (fun i j => pairValue (π i j)) - Bsum μ) ≤ _ at hsum
    have e : ((d : ℝ) - 2) / (d - 1) = 1 - ((d : ℝ) - 1)⁻¹ := by
      have : (d : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    linarith

/-! ### Optimal values -/

/-- Comonotonicity as a system of polynomial equations in the path masses. -/
theorem isComonotone_iff {n : ℕ} {π : PathLaw n} :
    IsComonotone π ↔ ∀ z z', ¬(z.1 ≤ z'.1 ∨ z'.1 ≤ z.1) → π z * π z' = 0 := by
  constructor
  · intro h z z' hz
    by_contra hne
    exact hz (h z (Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne)) z'
      (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)))
  · intro h z hz z' hz'
    by_contra hcon
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hz) (Finsupp.mem_support_iff.mp hz')
      (h z z' hcon)

/-- Compactness: every linear objective attains its maximum over the martingale laws with given
marginals which do not charge both members of any pair in `T`. -/
theorem exists_max {n : ℕ} [NeZero n] {μ ν : Fin n → ℝ →₀ ℝ}
    (T : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) → Prop)
    (f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) {π : PathLaw n} (h : IsRealMartingaleLaw μ ν π)
    (hT : ∀ z z', T z z' → π z * π z' = 0) :
    ∃ ρ, IsRealMartingaleLaw μ ν ρ ∧ (∀ z z', T z z' → ρ z * ρ z' = 0) ∧
      ∀ ρ', IsRealMartingaleLaw μ ν ρ' → (∀ z z', T z z' → ρ' z * ρ' z' = 0) → E ρ' f ≤ E ρ f := by
  classical
  let S : Finset ((Fin n → ℝ) × (Fin n → ℝ)) :=
    Fintype.piFinset (fun i => (μ i).support) ×ˢ Fintype.piFinset fun i => (ν i).support
  have hS : ∀ ρ, IsRealMartingaleLaw μ ν ρ → ρ.support ⊆ S := fun ρ hρ z hz =>
    Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => (hρ.mem_supports hz i).1,
      Fintype.mem_piFinset.mpr fun i => (hρ.mem_supports hz i).2⟩
  let e : (S → ℝ) → PathLaw n := fun g => ∑ s : S, Finsupp.single s.1 (g s)
  have Ee : ∀ g f, E (e g) f = ∑ s : S, g s * f s.1 := fun g f => by
    simp only [e, E_finset_sum, E_single]
  have hcont : ∀ f, Continuous fun g => E (e g) f := fun f => by
    simp only [Ee]
    exact continuous_finsetSum _ fun s _ => (continuous_apply s).mul continuous_const
  have hpt : ∀ z, Continuous fun g => e g z := fun z => by
    simp only [← E_indicator]
    exact hcont _
  have hret : ∀ ρ, IsRealMartingaleLaw μ ν ρ → e (fun s => ρ s.1) = ρ := fun ρ hρ =>
    ext_E fun f => by
      rw [Ee, E_eq_sum (hS ρ hρ), ← Finset.sum_coe_sort S fun a => ρ a * f a]
  let K : Set (S → ℝ) := {g | (∀ s, 0 ≤ g s) ∧
    (∀ i (f : ℝ → ℝ), E (e g) (fun z => f (z.1 i)) = E (μ i) f) ∧
    (∀ i (f : ℝ → ℝ), E (e g) (fun z => f (z.2 i)) = E (ν i) f) ∧
    (∀ (t : (Fin n → ℝ) → ℝ) i, E (e g) (fun z => t z.1 * (z.2 i - z.1 i)) = 0) ∧
    ∀ z z', T z z' → e g z * e g z' = 0}
  have hKlaw : ∀ g ∈ K, IsRealMartingaleLaw μ ν (e g) := fun g hg => by
    refine .of_test h.law_initial (fun z => ?_) hg.2.1 hg.2.2.1 hg.2.2.2.1
    rw [← E_indicator, Ee]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (hg.1 s) (by split_ifs <;> norm_num)
  have hlawK : ∀ ρ, IsRealMartingaleLaw μ ν ρ → (∀ z z', T z z' → ρ z * ρ z' = 0) →
      (fun s : S => ρ s.1) ∈ K := fun ρ hρ hT => by
    refine ⟨fun s => hρ.nonneg _, ?_⟩
    rw [hret ρ hρ]
    exact ⟨hρ.E_initial, hρ.E_terminal, hρ.test, hT⟩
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
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun z => isClosed_iInter fun z' => isClosed_iInter fun _ =>
        isClosed_eq ((hpt z).mul (hpt z')) continuous_const
  have hsub : K ⊆ Set.Icc 0 1 := fun g hg => by
    refine ⟨fun s => hg.1 s, fun s => ?_⟩
    have h1 := (hKlaw g hg).total
    rw [Ee] at h1
    simp only [mul_one] at h1
    change g s ≤ 1
    rw [← h1]
    exact Finset.single_le_sum (fun s _ => hg.1 s) (Finset.mem_univ s)
  obtain ⟨g, hg, hmax⟩ := (isCompact_Icc.of_isClosed_subset hclosed hsub).exists_isMaxOn
    ⟨_, hlawK π h hT⟩ (hcont f).continuousOn
  refine ⟨e g, hKlaw g hg, hg.2.2.2.2, fun ρ' hρ' hT' => ?_⟩
  have := hmax (hlawK ρ' hρ' hT')
  simp only [Set.mem_ofPred_eq, hret ρ' hρ'] at this
  exact this

/-- The unrestricted value `V_d`. -/
def Vd (μ ν : Fin d → ℝ →₀ ℝ) : ℝ := sSup {v | ∃ π, IsRealMartingaleLaw μ ν π ∧ v = valueD π}

/-- The comonotone date-one value `V_d↑`. -/
def VdUp (μ ν : Fin d → ℝ →₀ ℝ) : ℝ :=
  sSup {v | ∃ π, IsRealMartingaleLaw μ ν π ∧ IsComonotone π ∧ v = valueD π}

/-- The two-asset value `W_{ij}`. -/
def Wpair (μ ν : Fin d → ℝ →₀ ℝ) (i j : Fin d) : ℝ :=
  sSup {v | ∃ π, IsRealMartingaleLaw ![μ i, μ j] ![ν i, ν j] π ∧ v = pairValue π}

/-- The pair sum `W = ∑_{i<j} W_{ij}`. -/
def Wsum (μ ν : Fin d → ℝ →₀ ℝ) : ℝ := pairSum (Wpair μ ν)

/-- The pricing gap `G_d = V_d - V_d↑`. -/
def Gd (μ ν : Fin d → ℝ →₀ ℝ) : ℝ := Vd μ ν - VdUp μ ν

/-- The pair-sum gap `H_d = W - V_d↑`. -/
def Hd (μ ν : Fin d → ℝ →₀ ℝ) : ℝ := Wsum μ ν - VdUp μ ν

theorem isGreatest_Vd (hd : 2 ≤ d) {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d}
    (h : IsRealMartingaleLaw μ ν π) :
    IsGreatest {v | ∃ π, IsRealMartingaleLaw μ ν π ∧ v = valueD π} (Vd μ ν) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ρ, hρ, -, hmax⟩ := exists_max (fun _ _ => False) (fun z => payoffD z.2) h
    fun _ _ h => h.elim
  have hg : IsGreatest {v | ∃ π, IsRealMartingaleLaw μ ν π ∧ v = valueD π} (valueD ρ) :=
    ⟨⟨ρ, hρ, rfl⟩, by rintro v ⟨π', h', rfl⟩; exact hmax π' h' fun _ _ h => h.elim⟩
  rw [Vd, hg.csSup_eq]; exact hg

theorem isGreatest_VdUp (hd : 2 ≤ d) {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d}
    (h : IsRealMartingaleLaw μ ν π) (hc : IsComonotone π) :
    IsGreatest {v | ∃ π, IsRealMartingaleLaw μ ν π ∧ IsComonotone π ∧ v = valueD π}
      (VdUp μ ν) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ρ, hρ, hρc, hmax⟩ := exists_max (fun z z' => ¬(z.1 ≤ z'.1 ∨ z'.1 ≤ z.1))
    (fun z => payoffD z.2) h (isComonotone_iff.mp hc)
  have hg : IsGreatest {v | ∃ π, IsRealMartingaleLaw μ ν π ∧ IsComonotone π ∧ v = valueD π}
      (valueD ρ) :=
    ⟨⟨ρ, hρ, isComonotone_iff.mpr hρc, rfl⟩, by
      rintro v ⟨π', h', hc', rfl⟩; exact hmax π' h' (isComonotone_iff.mp hc')⟩
  rw [VdUp, hg.csSup_eq]; exact hg

/-- Every pair price is attained by a pair model which is comonotone at date one. -/
theorem exists_optimal_pair {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsRealMartingaleLaw μ ν π)
    (i j : Fin d) :
    ∃ ρ, IsRealMartingaleLaw ![μ i, μ j] ![ν i, ν j] ρ ∧ IsComonotone ρ ∧
      pairValue ρ = Wpair μ ν i j ∧
      ∀ ρ', IsRealMartingaleLaw ![μ i, μ j] ![ν i, ν j] ρ' → pairValue ρ' ≤ pairValue ρ := by
  obtain ⟨σ, hσ, -, hmax⟩ := exists_max (fun _ _ => False) (fun z => z.2 0 * z.2 1)
    (h.project i j) fun _ _ h => h.elim
  obtain ⟨ρ, hρ, hc, hle⟩ := two_asset_reduction_real hσ
  have hm : ∀ ρ', IsRealMartingaleLaw ![μ i, μ j] ![ν i, ν j] ρ' → pairValue ρ' ≤ pairValue ρ :=
    fun ρ' h' => (hmax ρ' h' fun _ _ h => h.elim).trans hle
  have hg : IsGreatest {v | ∃ π, IsRealMartingaleLaw ![μ i, μ j] ![ν i, ν j] π ∧ v = pairValue π}
      (pairValue ρ) := ⟨⟨ρ, hρ, rfl⟩, by rintro v ⟨ρ', h', rfl⟩; exact hm ρ' h'⟩
  exact ⟨ρ, hρ, hc, by rw [Wpair, hg.csSup_eq], hm⟩

/-- **The scale-free theorem** for `d ≥ 2` assets and finitely supported marginals on `ℝ`. -/
theorem general_gap_bounds (hd : 2 ≤ d) {μ ν : Fin d → ℝ →₀ ℝ} {π₀ : PathLaw d}
    (h₀ : IsRealMartingaleLaw μ ν π₀) :
    0 ≤ Gd μ ν ∧ Gd μ ν ≤ Hd μ ν ∧
      Hd μ ν ≤ ((d : ℝ) - 2) / (d - 1) * (Wsum μ ν - Bsum μ) ∧
      Wsum μ ν - Bsum μ ≤ Stau μ ν ∧ Stau μ ν ≤ Ssigma ν := by
  have hopt := fun i j => exists_optimal_pair h₀ i j
  choose P hP hPc hPv hPm using hopt
  obtain ⟨ρ, hρ, hc, -, hloss⟩ := averaged_mixture hd ⟨fun i j _ => hP i j, fun i j _ => hPc i j⟩
  have eW : pairSum (fun i j => pairValue (P i j)) = Wsum μ ν := pairSum_congr fun i j _ => hPv i j
  rw [eW] at hloss
  have gV := isGreatest_Vd hd h₀
  have gU := isGreatest_VdUp hd hρ hc
  have hρU : valueD ρ ≤ VdUp μ ν := gU.2 ⟨ρ, hρ, hc, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, Stau_le_Ssigma h₀⟩
  · obtain ⟨σ, hσ, -, e⟩ := gU.1
    rw [Gd, sub_nonneg, e]
    exact gV.2 ⟨σ, hσ, rfl⟩
  · obtain ⟨σ, hσ, e⟩ := gV.1
    refine sub_le_sub_right ?_ _
    rw [e, valueD_eq, ← eW]
    refine pairSum_mono fun i j _ => ?_
    have := hPm i j _ (hσ.project i j)
    rwa [pairValue, E_mapDomain] at this
  · rw [Hd]; linarith
  · rw [← eW, Bsum, ← pairSum_sub]
    exact pairSum_mono fun i j _ => pairValue_sub_le (hP i j)

/-- The scale-free bounds in volatility form. -/
theorem general_gap_volatility (hd : 2 ≤ d) {μ ν : Fin d → ℝ →₀ ℝ} {π₀ : PathLaw d}
    (h₀ : IsRealMartingaleLaw μ ν π₀) :
    Hd μ ν ≤ ((d : ℝ) - 2) / (d - 1) * Stau μ ν ∧
      Hd μ ν ≤ ((d : ℝ) - 2) / (d - 1) * Ssigma ν := by
  obtain ⟨-, -, h1, h2, h3⟩ := general_gap_bounds hd h₀
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ ((d : ℝ) - 2) / (d - 1) := div_nonneg (by linarith) (by linarith)
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 ha)
  exact ⟨h4, h4.trans (mul_le_mul_of_nonneg_left h3 ha)⟩

/-! ### The moving-leaf market -/

variable {m : ℕ}

/-- A sum over ranks, reindexed: the block of `i` ranks after rank `0` moves to the front. -/
theorem sum_rank_shift (i : Fin m) (A B C : ℝ) :
    ∑ k : Fin m, (if (k : ℕ) = 0 then A else if (i : ℕ) < k then B else C) =
      ∑ k : Fin m, if (k : ℕ) < i then C else if (k : ℕ) = i then A else B := by
  obtain ⟨t, ht⟩ : ∃ t, m = ((i : ℕ) + 1) + t := ⟨m - (i + 1), by omega⟩
  rw [Fin.sum_univ_eq_sum_range (fun k => if k = 0 then A else if (i : ℕ) < k then B else C) m,
    Fin.sum_univ_eq_sum_range (fun k => if k < (i : ℕ) then C else if k = i then A else B) m]
  generalize (i : ℕ) = a at *
  subst ht
  rw [Finset.sum_range_add _ (a + 1) t, Finset.sum_range_add _ (a + 1) t,
    Finset.sum_range_succ' _ a, Finset.sum_range_succ _ a]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left this]
    · simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-- A coin flip as a number. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- Move of the last asset: `± c/2`. -/
def swing (c : ℝ) (b : Bool) : ℝ := if b then c / 2 else -(c / 2)

theorem swing_true (c : ℝ) : swing c true = c / 2 := by simp [swing]

theorem swing_false (c : ℝ) : swing c false = -(c / 2) := by simp [swing]

/-- `m` leaves followed by the last asset. -/
def join (y : Fin m → ℝ) (z : ℝ) : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) y z

@[simp] theorem join_leaf (y : Fin m → ℝ) (z : ℝ) (i : Fin m) : join y z i.castSucc = y i := by
  simp [join]

@[simp] theorem join_last (y : Fin m → ℝ) (z : ℝ) : join y z (Fin.last m) = z := by simp [join]

/-- Comonotone model, date one: at rank `k` leaf `k` is at `1/2`, earlier leaves are at `1` and
later leaves are at `0`. -/
def upX (k : Fin m) : Fin (m + 1) → ℝ :=
  join (fun i => if (k : ℕ) < i then 0 else if (k : ℕ) = i then 1 / 2 else 1) 0

/-- Comonotone model, date two: leaf `k` flips a coin; the last asset moves with it at rank `0`. -/
def upY (c : ℝ) (k : Fin m) (b : Bool) : Fin (m + 1) → ℝ :=
  join (fun i => if (k : ℕ) < i then 0 else if (k : ℕ) = i then bit b else 1)
    (if (k : ℕ) = 0 then swing c b else 0)

/-- Free model, date one: in state `0` all leaves are at `1/2`; in state `k ≥ 1` exactly the first
`k` leaves are at `1`. -/
def freeX (k : Fin m) : Fin (m + 1) → ℝ :=
  join (fun i => if (k : ℕ) = 0 then 1 / 2 else if (i : ℕ) < k then 1 else 0) 0

/-- Free model, date two: in state `0` all leaves and the last asset move together. -/
def freeY (c : ℝ) (k : Fin m) (b : Bool) : Fin (m + 1) → ℝ :=
  join (fun i => if (k : ℕ) = 0 then bit b else if (i : ℕ) < k then 1 else 0)
    (if (k : ℕ) = 0 then swing c b else 0)

/-- The law with `2m` equally likely labelled paths. -/
def evenLaw {β : Type*} (g : Fin m → Bool → β) : β →₀ ℝ :=
  ∑ k : Fin m, ∑ b : Bool, Finsupp.single (g k b) (1 / (2 * (m : ℝ)))

theorem E_evenLaw {β : Type*} (g : Fin m → Bool → β) (f : β → ℝ) :
    E (evenLaw g) f = 1 / (2 * (m : ℝ)) * ∑ k : Fin m, (f (g k true) + f (g k false)) := by
  simp only [evenLaw, E_finset_sum, Fintype.sum_bool, E_add, E_single, Finset.mul_sum, mul_add]

theorem evenLaw_nonneg {β : Type*} (g : Fin m → Bool → β) (z : β) : 0 ≤ evenLaw g z := by
  classical
  rw [← E_indicator, E_evenLaw]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  split_ifs <;> norm_num

theorem evenLaw_total {β : Type*} (hm : 1 ≤ m) (g : Fin m → Bool → β) :
    E (evenLaw g) (fun _ => 1) = 1 := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [E_evenLaw]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  norm_num

theorem mem_evenLaw {β : Type*} {g : Fin m → Bool → β} {z : β} (h : z ∈ (evenLaw g).support) :
    ∃ k b, z = g k b := by
  classical
  by_contra hcon
  push Not at hcon
  refine (Finsupp.mem_support_iff.mp h) ?_
  rw [← E_indicator, E_evenLaw]
  simp [fun k b => (hcon k b).symm]

/-- The comonotone model of the moving-leaf market. -/
def starUp (m : ℕ) (c : ℝ) : PathLaw (m + 1) := evenLaw fun k b => (upX k, upY c k b)

/-- The free model of the moving-leaf market. -/
def starFree (m : ℕ) (c : ℝ) : PathLaw (m + 1) := evenLaw fun k b => (freeX k, freeY c k b)

/-- Date-one marginals of the market: leaf `i` has masses `i/m, 1/m, (m-1-i)/m` at `0, 1/2, 1`
(`i = 0, …, m-1`), and the last asset starts at `0`. -/
def starInit (m : ℕ) (c : ℝ) (i : Fin (m + 1)) : ℝ →₀ ℝ := (starUp m c).mapDomain fun z => z.1 i

/-- Date-two marginals of the market. -/
def starTerm (m : ℕ) (c : ℝ) (i : Fin (m + 1)) : ℝ →₀ ℝ := (starUp m c).mapDomain fun z => z.2 i

theorem martingale_evenLaw {n : ℕ} (X : Fin m → Fin n → ℝ) (Y : Fin m → Bool → Fin n → ℝ)
    (h : ∀ k i, Y k true i + Y k false i = 2 * X k i) (x : Fin n → ℝ) (i : Fin n) :
    E (evenLaw fun k b => (X k, Y k b)) (fun z => if z.1 = x then z.2 i - x i else 0) = 0 := by
  rw [E_evenLaw, Finset.sum_eq_zero, mul_zero]
  intro k _
  dsimp only
  split_ifs with hx
  · rw [← hx]; linarith [h k i]
  · simp

theorem starUp_law (hm : 1 ≤ m) (c : ℝ) :
    IsRealMartingaleLaw (starInit m c) (starTerm m c) (starUp m c) := by
  refine ⟨evenLaw_nonneg _, evenLaw_total hm _, fun _ => rfl, fun _ => rfl,
    martingale_evenLaw _ _ fun k i => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [upX, upY, join_last]
    split_ifs <;> simp [swing]
  · simp only [upX, upY, join_leaf]
    split_ifs <;> norm_num [bit]

theorem starFree_law (hm : 1 ≤ m) (c : ℝ) :
    IsRealMartingaleLaw (starInit m c) (starTerm m c) (starFree m c) := by
  refine ⟨evenLaw_nonneg _, evenLaw_total hm _, fun i => ext_E fun f => ?_,
    fun i => ext_E fun f => ?_, martingale_evenLaw _ _ fun k i => ?_⟩
  · rw [starInit, E_mapDomain, E_mapDomain, starFree, starUp, E_evenLaw, E_evenLaw]
    congr 1
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [freeX, upX, join_last]
    · simp only [freeX, upX, join_leaf]
      have := sum_rank_shift i (f (1 / 2) + f (1 / 2)) (f 1 + f 1) (f 0 + f 0)
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (this.trans
        (Finset.sum_congr rfl fun k _ => ?_)) <;> split_ifs <;> rfl
  · rw [starTerm, E_mapDomain, E_mapDomain, starFree, starUp, E_evenLaw, E_evenLaw]
    congr 1
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [freeY, upY, join_last]
    · simp only [freeY, upY, join_leaf]
      have := sum_rank_shift i (f (bit true) + f (bit false)) (f 1 + f 1) (f 0 + f 0)
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (this.trans
        (Finset.sum_congr rfl fun k _ => ?_)) <;> split_ifs <;> rfl
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [freeX, freeY, join_last]
      split_ifs <;> simp [swing]
    · simp only [freeX, freeY, join_leaf]
      split_ifs <;> norm_num [bit]

/-- The free model has at most `d = m + 1` paths. -/
theorem starFree_card (hm : 1 ≤ m) (c : ℝ) : (starFree m c).support.card ≤ m + 1 := by
  classical
  have hsub : (starFree m c).support ⊆ insert (freeX (⟨0, hm⟩ : Fin m), freeY c ⟨0, hm⟩ true)
      (Finset.univ.image fun k : Fin m => (freeX k, freeY c k false)) := fun z hz => by
    obtain ⟨k, b, rfl⟩ := mem_evenLaw hz
    rw [Finset.mem_insert, Finset.mem_image]
    by_cases hk : (k : ℕ) = 0
    · have : k = ⟨0, hm⟩ := Fin.ext hk
      cases b
      · exact Or.inr ⟨k, Finset.mem_univ k, rfl⟩
      · rw [this]; exact Or.inl rfl
    · refine Or.inr ⟨k, Finset.mem_univ k, ?_⟩
      simp only [freeY, hk, ite_false]
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  have := Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
    (f := fun k : Fin m => (freeX k, freeY c k false))
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem comono_evenLaw {β : Type*} {g : Fin m → Bool → β} {f f' : β → ℝ} (t : Fin m → Bool → ℕ)
    (h : ∀ k b k' b', t k b ≤ t k' b' → f (g k b) ≤ f (g k' b') ∧ f' (g k b) ≤ f' (g k' b')) :
    Comono (evenLaw g) f f' := by
  intro y hy z hz
  obtain ⟨k, b, rfl⟩ := mem_evenLaw hy
  obtain ⟨k', b', rfl⟩ := mem_evenLaw hz
  exact (le_total (t k b) (t k' b')).imp (h k b k' b') (h k' b' k b)

theorem upX_mono {k k' : Fin m} (h : k ≤ k') : upX k ≤ upX k' := fun i => by
  have h' : (k : ℕ) ≤ k' := h
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [upX, join_last, le_refl]
  · simp only [upX, join_leaf]
    split_ifs <;> first | omega | norm_num

theorem starUp_comonotone (m : ℕ) (c : ℝ) : IsComonotone (starUp m c) := by
  intro z hz z' hz'
  obtain ⟨k, b, rfl⟩ := mem_evenLaw hz
  obtain ⟨k', b', rfl⟩ := mem_evenLaw hz'
  exact (le_total k k').imp upX_mono upX_mono

theorem starUp_comono_date1 (m : ℕ) (c : ℝ) (i j : Fin (m + 1)) :
    Comono (starUp m c) (fun z => z.1 i) fun z => z.1 j := fun z hz z' hz' =>
  (starUp_comonotone m c z hz z' hz').imp (fun h => ⟨h i, h j⟩) fun h => ⟨h i, h j⟩

theorem starUp_comono_leaves (c : ℝ) (i j : Fin m) :
    Comono (starUp m c) (fun z => z.2 i.castSucc) fun z => z.2 j.castSucc := by
  have key : ∀ (i k k' : Fin m) (b b' : Bool), 2 * (k : ℕ) + b.toNat ≤ 2 * (k' : ℕ) + b'.toNat →
      upY c k b i.castSucc ≤ upY c k' b' i.castSucc := by
    intro i k k' b b' h
    simp only [upY, join_leaf]
    cases b <;> cases b' <;> simp only [Bool.toNat_true, Bool.toNat_false] at h <;>
      split_ifs <;> first | omega | norm_num [bit]
  exact comono_evenLaw (fun k b => 2 * (k : ℕ) + b.toNat) fun k b k' b' h =>
    ⟨key i k k' b b' h, key j k k' b b' h⟩

/-- The terminal prices of the free model form a chain. -/
theorem starFree_comono_date2 {c : ℝ} (hc : 0 ≤ c) (i j : Fin (m + 1)) :
    Comono (starFree m c) (fun z => z.2 i) fun z => z.2 j := by
  have key : ∀ (i : Fin (m + 1)) (k k' : Fin m) (b b' : Bool),
      (if (k : ℕ) = 0 then b.toNat * m else k) ≤ (if (k' : ℕ) = 0 then b'.toNat * m else k') →
      freeY c k b i ≤ freeY c k' b' i := by
    intro i k k' b b' h
    have hk := k.isLt
    have hk' := k'.isLt
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [freeY, join_last, swing]
      cases b <;> cases b' <;> simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul] at h
        <;> split_ifs at h ⊢ <;> first | omega | (simp at *; done) | (simp; linarith)
    · have hi := i.isLt
      simp only [freeY, join_leaf]
      cases b <;> cases b' <;> simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul] at h
        <;> split_ifs at h ⊢ <;> first | omega | norm_num [bit]
  exact comono_evenLaw (fun k b => if (k : ℕ) = 0 then b.toNat * m else k) fun k b k' b' h =>
    ⟨key i k k' b b' h, key j k k' b b' h⟩

theorem starFree_pair (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) (i j : Fin (m + 1)) :
    E (starFree m c) (fun z => z.2 i * z.2 j) = Mreal (starTerm m c i) (starTerm m c j) := by
  have h := starFree_law hm c
  rw [E_mul_eq_Mreal h.nonneg h.total (starFree_comono_date2 hc i j), h.terminal i, h.terminal j]

theorem starUp_leaves (hm : 1 ≤ m) (c : ℝ) (i j : Fin m) :
    E (starUp m c) (fun z => z.2 i.castSucc * z.2 j.castSucc) =
      Mreal (starTerm m c i.castSucc) (starTerm m c j.castSucc) := by
  have h := starUp_law hm c
  rw [E_mul_eq_Mreal h.nonneg h.total (starUp_comono_leaves c i j), h.terminal, h.terminal]

theorem starUp_date1 (hm : 1 ≤ m) (c : ℝ) (i j : Fin (m + 1)) :
    E (starUp m c) (fun z => z.1 i * z.1 j) = Mreal (starInit m c i) (starInit m c j) := by
  have h := starUp_law hm c
  rw [E_mul_eq_Mreal h.nonneg h.total (starUp_comono_date1 m c i j), h.initial, h.initial]

/-- In the comonotone model the increments of two leaves never overlap. -/
theorem starUp_leaves_eq (c : ℝ) {i j : Fin m} (hij : i < j) :
    E (starUp m c) (fun z => z.2 i.castSucc * z.2 j.castSucc) =
      E (starUp m c) fun z => z.1 i.castSucc * z.1 j.castSucc := by
  have hij' : (i : ℕ) < j := hij
  rw [starUp, E_evenLaw, E_evenLaw]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [upX, upY, join_leaf]
  split_ifs <;> first | omega | norm_num [bit]

theorem sum_first (hm : 1 ≤ m) (A : ℝ) : ∑ k : Fin m, (if (k : ℕ) = 0 then A else 0) = A := by
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · simp
  · intro k _ hk
    exact ite_eq_right fun h => hk (Fin.ext h)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem starFree_last (hm : 1 ≤ m) (c : ℝ) (i : Fin m) :
    E (starFree m c) (fun z => z.2 i.castSucc * z.2 (Fin.last m)) = c / (4 * m) := by
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [starFree, E_evenLaw]
  have e : ∑ k : Fin m, (freeY c k true i.castSucc * freeY c k true (Fin.last m)
      + freeY c k false i.castSucc * freeY c k false (Fin.last m)) = c / 2 := by
    rw [← sum_first hm (c / 2)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [freeY, join_leaf, join_last]
    split_ifs <;> simp [bit, swing]
  rw [e]
  field_simp
  ring

theorem starUp_last (hm : 1 ≤ m) (c : ℝ) :
    ∑ i : Fin m, E (starUp m c) (fun z => z.2 i.castSucc * z.2 (Fin.last m)) = c / (4 * m) := by
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have e : ∀ i : Fin m, E (starUp m c) (fun z => z.2 i.castSucc * z.2 (Fin.last m)) =
      if (i : ℕ) = 0 then c / (4 * m) else 0 := fun i => by
    have e : ∑ k : Fin m, (upY c k true i.castSucc * upY c k true (Fin.last m)
        + upY c k false i.castSucc * upY c k false (Fin.last m)) =
          if (i : ℕ) = 0 then c / 2 else 0 := by
      rw [← sum_first hm (if (i : ℕ) = 0 then c / 2 else 0)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [upY, join_leaf, join_last]
      split_ifs <;> first | omega | simp [bit, swing]
    rw [starUp, E_evenLaw, e]
    split_ifs
    · field_simp
      ring
    · simp
  rw [Finset.sum_congr rfl fun i _ => e i, sum_first hm]

/-- **The dual certificate.** Every comonotone model of the market has leaf-last products at most
those of `starUp`: distinct leaves move on disjoint ranks, so they compete for one spike. -/
theorem star_last_le (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) {π : PathLaw (m + 1)}
    (h : IsRealMartingaleLaw (starInit m c) (starTerm m c) π) (hπ : IsComonotone π) :
    ∑ i : Fin m, E π (fun z => z.2 i.castSucc * z.2 (Fin.last m)) ≤ c / (4 * m) := by
  classical
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hs := starUp_law hm c
  -- supports
  have x1 : ∀ z ∈ π.support, ∀ i : Fin m,
      z.1 i.castSucc = 0 ∨ z.1 i.castSucc = 1 / 2 ∨ z.1 i.castSucc = 1 := fun z hz i => by
    obtain ⟨w, hw, e⟩ := exists_of_mem_mapDomain (h.mem_supports hz i.castSucc).1
    obtain ⟨k, b, rfl⟩ := mem_evenLaw hw
    rw [← e]
    simp only [upX, join_leaf]
    split_ifs <;> simp
  have x2 : ∀ z ∈ π.support, ∀ i : Fin m, 0 ≤ z.2 i.castSucc ∧ z.2 i.castSucc ≤ 1 :=
    fun z hz i => by
      obtain ⟨w, hw, e⟩ := exists_of_mem_mapDomain (h.mem_supports hz i.castSucc).2
      obtain ⟨k, b, rfl⟩ := mem_evenLaw hw
      rw [← e]
      simp only [upY, join_leaf]
      cases b <;> split_ifs <;> norm_num [bit]
  have x3 : ∀ z ∈ π.support, z.1 (Fin.last m) = 0 := fun z hz => by
    obtain ⟨w, hw, e⟩ := exists_of_mem_mapDomain (h.mem_supports hz (Fin.last m)).1
    obtain ⟨k, b, rfl⟩ := mem_evenLaw hw
    rw [← e]
    simp only [upX, join_last]
  have x4 : ∀ z ∈ π.support, -(c / 2) ≤ z.2 (Fin.last m) ∧ z.2 (Fin.last m) ≤ c / 2 :=
    fun z hz => by
      obtain ⟨w, hw, e⟩ := exists_of_mem_mapDomain (h.mem_supports hz (Fin.last m)).2
      obtain ⟨k, b, rfl⟩ := mem_evenLaw hw
      rw [← e]
      simp only [upY, join_last]
      cases b <;> split_ifs <;> (try simp only [swing_true, swing_false]) <;> constructor <;> linarith
  -- at most one leaf is active in each date-one state
  have hone : ∀ z ∈ π.support, ∀ i j : Fin m,
      z.1 i.castSucc = 1 / 2 → z.1 j.castSucc = 1 / 2 → i = j := fun z hz i j hi hj => by
    have mono : ∀ {τ : PathLaw (m + 1)}, IsComonotone τ →
        IsChainLaw (τ.mapDomain fun z => ![z.1 i.castSucc, z.1 j.castSucc]) := by
      intro τ hτ x hx y hy
      obtain ⟨w, hw, rfl⟩ := exists_of_mem_mapDomain hx
      obtain ⟨w', hw', rfl⟩ := exists_of_mem_mapDomain hy
      have mono : ∀ a b : Fin (m + 1) → ℝ, a ≤ b →
          ![a i.castSucc, a j.castSucc] ≤ ![b i.castSucc, b j.castSucc] := fun a b hab k => by
        fin_cases k
        exacts [hab _, hab _]
      exact (hτ w hw w' hw').imp (mono _ _) (mono _ _)
    have e := chain_unique (mapDomain_nonneg h.nonneg) (mapDomain_nonneg hs.nonneg) (mono hπ)
      (mono (starUp_comonotone m c)) fun k => by
        rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
        fin_cases k
        · exact (h.initial i.castSucc).trans (hs.initial i.castSucc).symm
        · exact (h.initial j.castSucc).trans (hs.initial j.castSucc).symm
    have hmem := mem_support_mapDomain
      (g := fun z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) => ![z.1 i.castSucc, z.1 j.castSucc])
      h.nonneg hz
    rw [e] at hmem
    obtain ⟨w, hw, ew⟩ := exists_of_mem_mapDomain hmem
    obtain ⟨k, b, rfl⟩ := mem_evenLaw hw
    have e0 := congrFun ew 0
    have e1 := congrFun ew 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hi, hj, upX, join_leaf] at e0 e1
    have k0 : (k : ℕ) = i := by
      by_contra hne
      split_ifs at e0 <;> norm_num at e0
    have k1 : (k : ℕ) = j := by
      by_contra hne
      split_ifs at e1 <;> norm_num at e1
    exact Fin.ext (k0.symm.trans k1)
  -- hedge ratios as functions of the date-one price of one leaf
  let g : ℝ → ℝ := fun t => if t = 0 then c / 2 else if t = 1 then -(c / 2) else 0
  let q : ℝ → ℝ := fun t => if t = 1 then 1 else 0
  have hpt : ∀ z ∈ π.support, ∀ i : Fin m, z.2 i.castSucc * z.2 (Fin.last m) ≤
      (if z.1 i.castSucc = 1 / 2 then max (z.2 (Fin.last m)) 0 else 0)
        + (g (z.1 i.castSucc) * (z.2 i.castSucc - z.1 i.castSucc)
          + q (z.1 i.castSucc) * (z.2 (Fin.last m) - z.1 (Fin.last m))) := by
    intro z hz i
    obtain ⟨y0, y1⟩ := x2 z hz i
    obtain ⟨w0, w1⟩ := x4 z hz
    rw [x3 z hz]
    generalize z.2 i.castSucc = y at *
    generalize z.2 (Fin.last m) = w at *
    rcases x1 z hz i with hx | hx | hx <;> rw [hx]
    · norm_num [g, q]
      nlinarith
    · norm_num [g, q]
      exact le_max_iff.mp ((mul_le_mul_of_nonneg_left (le_max_left w 0) y0).trans
        (mul_le_of_le_one_left (le_max_right w 0) y1))
    · norm_num [g, q]
      nlinarith
  have hsum : ∀ z ∈ π.support,
      ∑ i : Fin m, (if z.1 i.castSucc = 1 / 2 then max (z.2 (Fin.last m)) 0 else 0) ≤
        max (z.2 (Fin.last m)) 0 := by
    intro z hz
    by_cases hex : ∃ i : Fin m, z.1 i.castSucc = 1 / 2
    · obtain ⟨i, hi⟩ := hex
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left hi]
      · intro j _ hj
        exact ite_eq_right fun hj' => hj (hone z hz j i hj' hi)
      · intro h; exact absurd (Finset.mem_univ i) h
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right (hex i)]
      exact le_max_right _ _
  have hE : ∀ i : Fin m, E π (fun z => z.2 i.castSucc * z.2 (Fin.last m)) ≤
      E π fun z => if z.1 i.castSucc = 1 / 2 then max (z.2 (Fin.last m)) 0 else 0 := fun i => by
    have := E_mono h.nonneg fun z hz => hpt z hz i
    rwa [E_fadd, E_fadd, h.test (fun x => g (x i.castSucc)) i.castSucc,
      h.test (fun x => q (x i.castSucc)) (Fin.last m), add_zero, add_zero] at this
  have hswap : ∑ i : Fin m, E π (fun z => if z.1 i.castSucc = 1 / 2 then
      max (z.2 (Fin.last m)) 0 else 0) =
      E π fun z => ∑ i : Fin m, if z.1 i.castSucc = 1 / 2 then max (z.2 (Fin.last m)) 0 else 0 := by
    simp only [E, Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => hE i).trans ?_
  rw [hswap]
  refine (E_mono h.nonneg hsum).trans (le_of_eq ?_)
  rw [h.E_terminal (Fin.last m) fun w => max w 0, starTerm, E_mapDomain, starUp, E_evenLaw]
  have e : ∑ k : Fin m, (max (upY c k true (Fin.last m)) 0 + max (upY c k false (Fin.last m)) 0) =
      c / 2 := by
    rw [← sum_first hm (c / 2)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [upY, join_last]
    split_ifs
    · simp only [swing, ite_true]
      rw [max_eq_left (by linarith), max_eq_right (by simp; linarith), add_zero]
    · simp
  rw [e]
  field_simp
  ring

theorem pairSum_const (m : ℕ) (a : ℝ) :
    pairSum (fun _ _ : Fin m => a) = (m : ℝ) * (m - 1) / 2 * a := by
  induction m with
  | zero => simp [pairSum]
  | succ m ih =>
    rw [pairSum_succ, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

theorem star_Stau (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) :
    Stau (starInit m c) (starTerm m c) = ((m : ℝ) * (m - 1) / 2 + m * c) / (4 * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs := starUp_law hm c
  have t1 : ∀ i : Fin m, tauSq (starInit m c i.castSucc) (starTerm m c i.castSucc) = 1 / (4 * m) :=
    fun i => by
      rw [hs.tauSq_eq, starUp, E_evenLaw]
      have e : ∑ k : Fin m, ((upY c k true i.castSucc - upX k i.castSucc) ^ 2
          + (upY c k false i.castSucc - upX k i.castSucc) ^ 2) = 1 / 2 := by
        rw [Finset.sum_eq_single i]
        · simp only [upX, upY, join_leaf, lt_irrefl, ite_true, ite_false]
          norm_num [bit]
        · intro k _ hk
          have : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
          simp only [upX, upY, join_leaf]
          split_ifs <;> first | omega | norm_num
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [e]
      field_simp
      norm_num
  have t2 : tauSq (starInit m c (Fin.last m)) (starTerm m c (Fin.last m)) = c ^ 2 / (4 * m) := by
    rw [hs.tauSq_eq, starUp, E_evenLaw]
    have e : ∑ k : Fin m, ((upY c k true (Fin.last m) - upX k (Fin.last m)) ^ 2
        + (upY c k false (Fin.last m) - upX k (Fin.last m)) ^ 2) = c ^ 2 / 2 := by
      rw [← sum_first hm (c ^ 2 / 2)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [upX, upY, join_last]
      split_ifs
      · simp only [swing, ite_true]; norm_num; ring
      · norm_num
    rw [e]
    field_simp
    ring
  rw [Stau, pairSum_succ]
  simp only [t1, t2]
  have r1 : √(1 / (4 * (m : ℝ))) * √(1 / (4 * m)) = 1 / (4 * m) :=
    Real.mul_self_sqrt (by positivity)
  have r2 : √(1 / (4 * (m : ℝ))) * √(c ^ 2 / (4 * m)) = c / (4 * m) := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 1 / (4 * (m : ℝ)) * (c ^ 2 / (4 * m)) = (c / (4 * m)) ^ 2 := by field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  rw [r1, r2, pairSum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **The moving-leaf market** with `d = m + 1` assets: exact values. -/
theorem star_market (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) :
    Vd (starInit m c) (starTerm m c) = Wsum (starInit m c) (starTerm m c) ∧
      Gd (starInit m c) (starTerm m c) = ((m : ℝ) - 1) * c / (4 * m) ∧
      Hd (starInit m c) (starTerm m c) = ((m : ℝ) - 1) * c / (4 * m) ∧
      Wsum (starInit m c) (starTerm m c) - Bsum (starInit m c) = c / 4 := by
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hf := starFree_law hm c
  have hs := starUp_law hm c
  set μ := starInit m c with hμ
  set ν := starTerm m c with hν
  have vF : valueD (starFree m c) = pairSum fun i j => Mreal (ν i) (ν j) := by
    rw [valueD_eq]; exact pairSum_congr fun i j _ => starFree_pair hm hc i j
  have hV : Vd μ ν = valueD (starFree m c) := by
    refine IsGreatest.csSup_eq ⟨⟨_, hf, rfl⟩, ?_⟩
    rintro v ⟨π, hπ, rfl⟩
    rw [vF, valueD_eq]
    refine pairSum_mono fun i j _ => ?_
    have := E_mul_le_Mreal hπ.nonneg hπ.total (fun z => z.2 i) fun z => z.2 j
    rwa [hπ.terminal i, hπ.terminal j] at this
  have hW : Wsum μ ν = valueD (starFree m c) := by
    rw [vF]
    refine pairSum_congr fun i j _ => IsGreatest.csSup_eq ⟨⟨_, hf.project i j, ?_⟩, ?_⟩
    · rw [pairValue, E_mapDomain]; exact (starFree_pair hm hc i j).symm
    · rintro v ⟨π, hπ, rfl⟩
      have := E_mul_le_Mreal hπ.nonneg hπ.total (fun z => z.2 0) fun z => z.2 1
      rwa [hπ.terminal 0, hπ.terminal 1] at this
  let L : ℝ := pairSum fun i j : Fin m => Mreal (ν i.castSucc) (ν j.castSucc)
  have vF' : valueD (starFree m c) = L + c / 4 := by
    rw [valueD_eq, pairSum_succ, pairSum_congr fun i j _ => starFree_pair hm hc _ _,
      Finset.sum_congr rfl fun i _ => starFree_last hm c i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    field_simp
  have vU : valueD (starUp m c) = L + c / (4 * m) := by
    rw [valueD_eq, pairSum_succ, pairSum_congr fun i j _ => starUp_leaves hm c i j,
      starUp_last hm c]
  have hU : VdUp μ ν = valueD (starUp m c) := by
    refine IsGreatest.csSup_eq ⟨⟨_, hs, starUp_comonotone m c, rfl⟩, ?_⟩
    rintro v ⟨π, hπ, hc', rfl⟩
    rw [vU, valueD_eq, pairSum_succ]
    refine add_le_add (pairSum_mono fun i j _ => ?_) (star_last_le hm hc hπ hc')
    have := E_mul_le_Mreal hπ.nonneg hπ.total (fun z => z.2 i.castSucc) fun z => z.2 j.castSucc
    rwa [hπ.terminal, hπ.terminal] at this
  have hB : Bsum μ = L := by
    rw [Bsum, pairSum_succ]
    have e : ∀ i : Fin m, Mreal (μ i.castSucc) (μ (Fin.last m)) = 0 := fun i => by
      rw [hμ, ← starUp_date1 hm c, starUp, E_evenLaw]
      simp only [upX, join_last, mul_zero, add_zero, Finset.sum_const_zero]
    rw [Finset.sum_eq_zero fun i _ => e i, add_zero]
    refine pairSum_congr fun i j hij => ?_
    rw [hμ, hν, ← starUp_date1 hm c, ← starUp_leaves hm c, starUp_leaves_eq c hij]
  refine ⟨hV.trans hW.symm, ?_, ?_, ?_⟩
  · rw [Gd, hV, hU, vF', vU]
    field_simp
    ring
  · rw [Hd, hW, hU, vF', vU]
    field_simp
    ring
  · rw [hW, hB, vF']; ring

/-! ### Sharpness -/

/-- **Sharpness.** For every `d ≥ 2` there is a family of markets, indexed by a scale `c > 0`, with
`G_d = H_d = a (W - B)`, `W - B > 0`, a free optimizer with at most `d` paths, and
`G_d / S_τ → a` as `c → ∞`, where `a = (d-2)/(d-1)`. -/
theorem general_sharpness (hd : 2 ≤ d) :
    ∃ μ ν : ℝ → Fin d → ℝ →₀ ℝ,
      (∀ c, 0 < c →
        (∃ π, IsRealMartingaleLaw (μ c) (ν c) π ∧ π.support.card ≤ d ∧
          valueD π = Vd (μ c) (ν c)) ∧
        Hd (μ c) (ν c) = Gd (μ c) (ν c) ∧ 0 < Wsum (μ c) (ν c) - Bsum (μ c) ∧
        Gd (μ c) (ν c) / (Wsum (μ c) (ν c) - Bsum (μ c)) = ((d : ℝ) - 2) / (d - 1) ∧
        0 < Stau (μ c) (ν c) ∧
        Gd (μ c) (ν c) / Stau (μ c) (ν c) =
          ((d : ℝ) - 2) * c / ((d - 1) * (d - 2) / 2 + (d - 1) * c)) ∧
      Filter.Tendsto (fun c => Gd (μ c) (ν c) / Stau (μ c) (ν c)) Filter.atTop
        (nhds (((d : ℝ) - 2) / (d - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have e1 : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  have e2 : ((m + 1 : ℕ) : ℝ) - 2 = m - 1 := by push_cast; ring
  rw [e1, e2]
  have ratio : ∀ c : ℝ, 0 < c → Gd (starInit m c) (starTerm m c) / Stau (starInit m c) (starTerm m c)
      = ((m : ℝ) - 1) * c / (m * (m - 1) / 2 + m * c) := fun c hc => by
    rw [(star_market hm hc.le).2.1, star_Stau hm hc.le]
    have : 0 < (m : ℝ) * (m - 1) / 2 + m * c := by positivity
    field_simp
  refine ⟨starInit m, starTerm m, fun c hc => ?_, ?_⟩
  · obtain ⟨hV, hG, hH, hR⟩ := star_market hm hc.le
    refine ⟨⟨starFree m c, starFree_law hm c, starFree_card hm c, ?_⟩, hH.trans hG.symm, ?_, ?_, ?_,
      ratio c hc⟩
    · refine le_antisymm ?_ ?_
      · exact (isGreatest_Vd hd (starFree_law hm c)).2 ⟨_, starFree_law hm c, rfl⟩
      · obtain ⟨π, hπ, e⟩ := (isGreatest_Vd hd (starFree_law hm c)).1
        rw [e, valueD_eq, valueD_eq]
        refine pairSum_mono fun i j _ => ?_
        rw [starFree_pair hm hc.le i j, ← hπ.terminal i, ← hπ.terminal j]
        exact E_mul_le_Mreal hπ.nonneg hπ.total _ _
    · rw [hR]; positivity
    · rw [hG, hR]; field_simp
    · rw [star_Stau hm hc.le]
      have : 0 < (m : ℝ) * (m - 1) / 2 + m * c := by positivity
      positivity
  · have lim : Filter.Tendsto (fun c : ℝ => ((m : ℝ) - 1) / (m * (m - 1) / 2 * c⁻¹ + m)) Filter.atTop
        (nhds (((m : ℝ) - 1) / m)) := by
      have h1 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ((m : ℝ) * (m - 1) / 2)
      have h2 := (h1.add_const (m : ℝ))
      rw [mul_zero, zero_add] at h2
      exact tendsto_const_nhds.div h2 hm0.ne'
    refine lim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with c hc
    rw [ratio c hc]
    have : 0 < (m : ℝ) * (m - 1) / 2 + m * c := by positivity
    have : 0 < (m : ℝ) * (m - 1) / 2 * c⁻¹ + m := by positivity
    field_simp

/-- **The sharp constant.** `(d-2)/(d-1)` is the supremum of `G_d / S_τ` and of `H_d / S_τ` over all
feasible markets with `S_τ > 0`. -/
theorem isLUB_gap_ratio (hd : 2 ≤ d) :
    IsLUB {r | ∃ μ ν : Fin d → ℝ →₀ ℝ, (∃ π, IsRealMartingaleLaw μ ν π) ∧ 0 < Stau μ ν ∧
        r = Gd μ ν / Stau μ ν} (((d : ℝ) - 2) / (d - 1)) ∧
      IsLUB {r | ∃ μ ν : Fin d → ℝ →₀ ℝ, (∃ π, IsRealMartingaleLaw μ ν π) ∧ 0 < Stau μ ν ∧
        r = Hd μ ν / Stau μ ν} (((d : ℝ) - 2) / (d - 1)) := by
  obtain ⟨μ, ν, h, hlim⟩ := general_sharpness hd
  refine ⟨⟨?_, fun b hb => ?_⟩, ⟨?_, fun b hb => ?_⟩⟩
  · rintro r ⟨μ, ν, ⟨π, hπ⟩, hS, rfl⟩
    exact (div_le_iff₀ hS).mpr
      ((general_gap_bounds hd hπ).2.1.trans (general_gap_volatility hd hπ).1)
  · refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with c hc
    obtain ⟨⟨π, hπ, -⟩, -, -, -, hS, -⟩ := h c hc
    exact hb ⟨μ c, ν c, ⟨π, hπ⟩, hS, rfl⟩
  · rintro r ⟨μ, ν, ⟨π, hπ⟩, hS, rfl⟩
    exact (div_le_iff₀ hS).mpr (general_gap_volatility hd hπ).1
  · refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with c hc
    obtain ⟨⟨π, hπ, -⟩, hHG, -, -, hS, -⟩ := h c hc
    exact hb ⟨μ c, ν c, ⟨π, hπ⟩, hS, by rw [hHG]⟩

end

end MOTComonotone
