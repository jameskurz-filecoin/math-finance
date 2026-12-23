module

public import MOTComonotone.Defs

/-!
# Chain couplings and the layer-cake formula

* existence of a coupling with chain support for finitely many finitely supported laws;
* existence of discrete layer laws, the layer-cake formula for chain couplings and the matching
  upper bound for arbitrary couplings;
* the maximal product moment `M P Q`;
* uniqueness of the chain coupling of two marginals.
-/

@[expose] public section

namespace MOTComonotone

noncomputable section

/-! ### Existence of chain couplings -/

/-- Finitely many nonnegative finitely supported measures on `ℝ` of equal mass have a coupling
supported in a chain. -/
theorem exists_chain_coupling {n : ℕ} [NeZero n] (P : Fin n → ℝ →₀ ℝ) (hP : ∀ i x, 0 ≤ P i x)
    (m : ℝ) (hm : ∀ i, E (P i) (fun _ => 1) = m) :
    ∃ γ : (Fin n → ℝ) →₀ ℝ, (∀ y, 0 ≤ γ y) ∧ IsChainLaw γ ∧
      ∀ i, γ.mapDomain (fun y => y i) = P i := by
  classical
  induction hN : ∑ i, (P i).support.card using Nat.strong_induction_on generalizing P m with
  | _ N ih =>
    by_cases h0 : m = 0
    · refine ⟨0, by simp, by intro x hx; simp at hx, fun i => ?_⟩
      rw [Finsupp.mapDomain_zero]
      by_contra hne
      obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hne)
      have h1 := pos_of_mem_support (hP i) hx
      have h2 : P i x ≤ E (P i) (fun _ => 1) := by
        rw [← E_indicator (P i) x]
        exact E_mono (hP i) fun a _ => by split_ifs <;> norm_num
      rw [hm, h0] at h2
      linarith
    have hne : ∀ i, (P i).support.Nonempty := fun i =>
      exists_mem_support (by rw [hm i]; exact h0)
    -- the lowest atoms, and the largest mass which can be removed from all of them
    let a : Fin n → ℝ := fun i => (P i).support.min' (hne i)
    have ha : ∀ i, a i ∈ (P i).support := fun i => Finset.min'_mem _ _
    obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => P i (a i))
      Finset.univ_nonempty
    set δ := P k (a k) with hδ
    have hδpos : 0 < δ := pos_of_mem_support (hP k) (ha k)
    let P' : Fin n → ℝ →₀ ℝ := fun i => P i - Finsupp.single (a i) δ
    have hP'x : ∀ i x, P' i x = P i x - if a i = x then δ else 0 := fun i x => by
      simp [P', Finsupp.single_apply, eq_comm]
    have hP' : ∀ i x, 0 ≤ P' i x := fun i x => by
      rw [hP'x]
      split_ifs with h
      · have := hk i (Finset.mem_univ i); rw [← h]; linarith
      · linarith [hP i x]
    have hsub : ∀ i, (P' i).support ⊆ (P i).support := fun i x hx => by
      rw [Finsupp.mem_support_iff, hP'x] at hx
      by_contra hxP
      have : a i ≠ x := fun h => hxP (h ▸ ha i)
      rw [Finsupp.notMem_support_iff] at hxP
      simp [this, hxP] at hx
    have hlt : ∑ i, (P' i).support.card < N := by
      rw [← hN]
      refine Finset.sum_lt_sum (fun i _ => Finset.card_le_card (hsub i)) ⟨k, Finset.mem_univ k, ?_⟩
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub k, fun h => ?_⟩)
      have := ha k
      rw [← h, Finsupp.mem_support_iff, hP'x] at this
      simp [hδ] at this
    obtain ⟨γ, hγ, hchain, hmarg⟩ := ih _ hlt P' hP' (m - δ)
      (fun i => by simp [P', hm i]) rfl
    have hle : ∀ y ∈ γ.support, a ≤ y := fun y hy i => by
      have := mem_support_mapDomain (g := fun y => y i) hγ hy
      rw [hmarg i] at this
      exact Finset.min'_le _ _ (hsub i this)
    have hsupp : ∀ y ∈ (γ + Finsupp.single a δ).support, y ∈ γ.support ∨ y = a := fun y hy => by
      rcases Finset.mem_union.mp (Finsupp.support_add hy) with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
    refine ⟨γ + Finsupp.single a δ, fun y => ?_, fun x hx y hy => ?_, fun i => ?_⟩
    · have := hγ y
      simp only [add_apply, Finsupp.single_apply]
      split_ifs <;> linarith
    · rcases hsupp x hx with hx | rfl <;> rcases hsupp y hy with hy | rfl
      · exact hchain x hx y hy
      · exact Or.inr (hle x hx)
      · exact Or.inl (hle y hy)
      · exact Or.inl le_rfl
    · rw [Finsupp.mapDomain_add, hmarg i, Finsupp.mapDomain_single]
      simp [P']

/-! ### Layer laws -/

/-- Every finite subset of `[0, 1]` has a discrete layer law. -/
theorem exists_isLayer (S : Finset ℝ) (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ D, IsLayer S D := by
  classical
  have key : ∀ S : Finset ℝ, (∀ y ∈ S, 0 ≤ y) → ∀ b, 0 ≤ b → (∀ y ∈ S, y ≤ b) →
      ∃ D : ℝ →₀ ℝ, (∀ x, 0 ≤ D x) ∧ E D (fun _ => 1) = b ∧ (∀ t ∈ D.support, t < b) ∧
        ∀ y ∈ S, E D (fun t => if t < y then 1 else 0) = y := by
    intro S
    induction S using Finset.induction_on_max with
    | empty =>
      intro _ b hb _
      refine ⟨Finsupp.single 0 b, fun x => ?_, by simp, fun t ht => ?_, by simp⟩
      · rw [Finsupp.single_apply]; split_ifs <;> simp [hb]
      · have h1 := Finsupp.support_single_subset ht
        rw [Finset.mem_singleton] at h1
        subst h1
        rw [Finsupp.mem_support_iff, Finsupp.single_eq_same] at ht
        exact lt_of_le_of_ne hb (Ne.symm ht)
    | insert a S hmax ih =>
      intro hpos b _ hle
      have ha0 : 0 ≤ a := hpos a (Finset.mem_insert_self _ _)
      have hab : a ≤ b := hle a (Finset.mem_insert_self _ _)
      obtain ⟨D, hD, htot, hsupp, hlay⟩ := ih (fun y hy => hpos y (Finset.mem_insert_of_mem hy))
        a ha0 fun y hy => (hmax y hy).le
      refine ⟨D + Finsupp.single a (b - a), fun x => ?_, by simp [htot], fun t ht => ?_,
        fun y hy => ?_⟩
      · have := hD x
        simp only [add_apply, Finsupp.single_apply]
        split_ifs <;> linarith
      · rcases Finset.mem_union.mp (Finsupp.support_add ht) with h | h
        · exact lt_of_lt_of_le (hsupp t h) hab
        · have h1 := Finsupp.support_single_subset h
          rw [Finset.mem_singleton] at h1
          subst h1
          rw [Finsupp.mem_support_iff, Finsupp.single_eq_same] at h
          exact lt_of_le_of_ne hab fun h' => h (by linarith)
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · have : E D (fun t => if t < y then (1 : ℝ) else 0) = y := by
            refine Eq.trans (E_congr fun t ht => ?_) htot
            rw [ite_eq_left (hsupp t ht)]
          simp [this]
        · simp [hlay y hy, not_lt.mpr (hmax y hy).le]
  obtain ⟨D, h1, h2, -, h4⟩ := key S (fun y hy => (hS y hy).1) 1 zero_le_one fun y hy => (hS y hy).2
  exact ⟨D, h1, h2, h4⟩

theorem IsLayer.mono {S T : Finset ℝ} {D : ℝ →₀ ℝ} (h : IsLayer T D) (hST : S ⊆ T) :
    IsLayer S D :=
  ⟨h.nonneg, h.total, fun y hy => h.layer y (hST hy)⟩

/-! ### The layer-cake formula -/

variable {α : Type*}

/-- Joint exceedance formula for a product moment. -/
theorem E_mul_eq_layer {S : Finset ℝ} {D : ℝ →₀ ℝ} (hD : IsLayer S D) (γ : α →₀ ℝ) (f g : α → ℝ)
    (hf : ∀ y ∈ γ.support, f y ∈ S) (hg : ∀ y ∈ γ.support, g y ∈ S) :
    E γ (fun y => f y * g y) =
      E D fun t => E D fun v => E γ fun y => if t < f y ∧ v < g y then 1 else 0 := by
  have h1 : E γ (fun y => f y * g y) =
      E γ fun y => E D fun t => E D fun v => if t < f y ∧ v < g y then 1 else 0 := by
    refine E_congr fun y hy => ?_
    conv_lhs => rw [← hD.layer _ (hf y hy), ← hD.layer _ (hg y hy), ← E_fmul_right]
    refine E_congr fun t _ => ?_
    rw [← E_fmul]
    exact E_congr fun v _ => by split_ifs <;> simp_all
  rw [h1, E_comm]
  exact E_congr fun t _ => E_comm _ _ _

theorem tail_mapDomain (γ : α →₀ ℝ) (f : α → ℝ) (t : ℝ) :
    tail (γ.mapDomain f) t = E γ fun y => if t < f y then 1 else 0 := by
  rw [tail, E_mapDomain]

/-- Any coupling has product moment at most the layer moment of its marginals. -/
theorem E_mul_le_layerMoment {S : Finset ℝ} {D : ℝ →₀ ℝ} (hD : IsLayer S D) {γ : α →₀ ℝ}
    (hγ : ∀ y, 0 ≤ γ y) (f g : α → ℝ)
    (hf : ∀ y ∈ γ.support, f y ∈ S) (hg : ∀ y ∈ γ.support, g y ∈ S) :
    E γ (fun y => f y * g y) ≤ layerMoment D (γ.mapDomain f) (γ.mapDomain g) := by
  rw [E_mul_eq_layer hD γ f g hf hg]
  refine E_mono hD.nonneg fun t _ => E_mono hD.nonneg fun v _ => ?_
  rw [tail_mapDomain, tail_mapDomain]
  refine le_min (E_mono hγ fun y _ => ?_) (E_mono hγ fun y _ => ?_)
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

/-- For a chain the exceedance events are nested, so the joint probability is the minimum. -/
theorem joint_eq_min {γ : α →₀ ℝ} (hγ : ∀ y, 0 ≤ γ y) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q]
    (hnest : (∀ y ∈ γ.support, p y → q y) ∨ (∀ y ∈ γ.support, q y → p y)) :
    E γ (fun y => if p y ∧ q y then 1 else 0) =
      min (E γ fun y => if p y then 1 else 0) (E γ fun y => if q y then 1 else 0) := by
  rcases hnest with h | h
  · rw [min_eq_left]
    · exact E_congr fun y hy => by have := h y hy; split_ifs <;> simp_all
    · exact E_mono hγ fun y hy => by have := h y hy; split_ifs <;> simp_all
  · rw [min_eq_right]
    · exact E_congr fun y hy => by have := h y hy; split_ifs <;> simp_all
    · exact E_mono hγ fun y hy => by have := h y hy; split_ifs <;> simp_all

/-- `f` and `g` are jointly ordered on the support of `γ`. -/
def Comono (γ : α →₀ ℝ) (f g : α → ℝ) : Prop :=
  ∀ y ∈ γ.support, ∀ z ∈ γ.support, (f y ≤ f z ∧ g y ≤ g z) ∨ (f z ≤ f y ∧ g z ≤ g y)

theorem Comono.nested {γ : α →₀ ℝ} {f g : α → ℝ} (h : Comono γ f g) (p q : ℝ → Prop)
    (hp : ∀ a b, a ≤ b → p a → p b) (hq : ∀ a b, a ≤ b → q a → q b) :
    (∀ y ∈ γ.support, p (f y) → q (g y)) ∨ (∀ y ∈ γ.support, q (g y) → p (f y)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨y, hy, h1, h2⟩, z, hz, h3, h4⟩ := hcon
  rcases h y hy z hz with h' | h'
  · exact h4 (hp _ _ h'.1 h1)
  · exact h2 (hq _ _ h'.2 h3)

/-- Equality in the layer-cake bound for comonotone couplings. -/
theorem E_mul_eq_layerMoment {S : Finset ℝ} {D : ℝ →₀ ℝ} (hD : IsLayer S D) {γ : α →₀ ℝ}
    (hγ : ∀ y, 0 ≤ γ y) {f g : α → ℝ} (hfg : Comono γ f g)
    (hf : ∀ y ∈ γ.support, f y ∈ S) (hg : ∀ y ∈ γ.support, g y ∈ S) :
    E γ (fun y => f y * g y) = layerMoment D (γ.mapDomain f) (γ.mapDomain g) := by
  rw [E_mul_eq_layer hD γ f g hf hg]
  refine E_congr fun t _ => E_congr fun v _ => ?_
  rw [tail_mapDomain, tail_mapDomain]
  exact joint_eq_min hγ _ _ (hfg.nested (fun a => t < a) (fun a => v < a)
    (fun _ _ h h' => lt_of_lt_of_le h' h) (fun _ _ h h' => lt_of_lt_of_le h' h))

theorem IsChainLaw.comono {n : ℕ} {γ : (Fin n → ℝ) →₀ ℝ} (h : IsChainLaw γ) (i j : Fin n) :
    Comono γ (fun y => y i) (fun y => y j) := fun y hy z hz =>
  (h y hy z hz).imp (fun h => ⟨h i, h j⟩) (fun h => ⟨h i, h j⟩)

/-! ### The maximal product moment -/

/-- For every layer law `D` covering both supports, the layer moment of `P` and `Q` is the largest
product moment over all their couplings. -/
theorem isGreatest_layerMoment {P Q D : ℝ →₀ ℝ} {S : Finset ℝ} (hP : IsUnitLaw P)
    (hQ : IsUnitLaw Q) (hD : IsLayer S D) (hPS : P.support ⊆ S) (hQS : Q.support ⊆ S) :
    IsGreatest {r | ∃ γ : (Fin 2 → ℝ) →₀ ℝ, (∀ y, 0 ≤ γ y) ∧ γ.mapDomain (fun y => y 0) = P ∧
      γ.mapDomain (fun y => y 1) = Q ∧ r = E γ fun y => y 0 * y 1} (layerMoment D P Q) := by
  have hmem : ∀ γ : (Fin 2 → ℝ) →₀ ℝ, (∀ y, 0 ≤ γ y) → γ.mapDomain (fun y => y 0) = P →
      γ.mapDomain (fun y => y 1) = Q → (∀ y ∈ γ.support, y 0 ∈ S) ∧ ∀ y ∈ γ.support, y 1 ∈ S := by
    intro γ hγ h0 h1
    refine ⟨fun y hy => hPS ?_, fun y hy => hQS ?_⟩
    · rw [← h0]; exact mem_support_mapDomain (g := fun y : Fin 2 → ℝ => y 0) hγ hy
    · rw [← h1]; exact mem_support_mapDomain (g := fun y : Fin 2 → ℝ => y 1) hγ hy
  constructor
  · obtain ⟨γ, hγ, hc, hm⟩ := exists_chain_coupling ![P, Q]
      (by intro i; fin_cases i; exacts [hP.nonneg, hQ.nonneg]) 1
      (by intro i; fin_cases i; exacts [hP.total, hQ.total])
    have h0 : γ.mapDomain (fun y => y 0) = P := hm 0
    have h1 : γ.mapDomain (fun y => y 1) = Q := hm 1
    refine ⟨γ, hγ, h0, h1, ?_⟩
    rw [E_mul_eq_layerMoment hD hγ (hc.comono 0 1) (hmem γ hγ h0 h1).1 (hmem γ hγ h0 h1).2, h0, h1]
  · rintro r ⟨γ, hγ, h0, h1, rfl⟩
    have := E_mul_le_layerMoment hD hγ (fun y => y 0) (fun y => y 1) (hmem γ hγ h0 h1).1
      (hmem γ hγ h0 h1).2
    rwa [h0, h1] at this

open scoped Classical in
/-- The discrete layer-cake maximal product moment: `∑ₜ ∑ᵥ Dₜ Dᵥ min(P(t,∞), Q(v,∞))` for a layer
law `D` of the two supports.  By `M_eq_layerMoment` the value does not depend on the choice of
`D`. -/
def M (P Q : ℝ →₀ ℝ) : ℝ :=
  if h : ∃ D, IsLayer (P.support ∪ Q.support) D then layerMoment h.choose P Q else 0

/-- `M P Q` is the largest product moment over all couplings of `P` and `Q`. -/
theorem isGreatest_M {P Q : ℝ →₀ ℝ} (hP : IsUnitLaw P) (hQ : IsUnitLaw Q) :
    IsGreatest {r | ∃ γ : (Fin 2 → ℝ) →₀ ℝ, (∀ y, 0 ≤ γ y) ∧ γ.mapDomain (fun y => y 0) = P ∧
      γ.mapDomain (fun y => y 1) = Q ∧ r = E γ fun y => y 0 * y 1} (M P Q) := by
  classical
  have hex : ∃ D, IsLayer (P.support ∪ Q.support) D := exists_isLayer _ fun y hy =>
    (Finset.mem_union.mp hy).elim (hP.unit y) (hQ.unit y)
  rw [M, dite_eq_left hex]
  exact isGreatest_layerMoment hP hQ hex.choose_spec (fun _ h => Finset.mem_union_left _ h)
    fun _ h => Finset.mem_union_right _ h

/-- `M P Q` can be computed with any layer law covering the two supports. -/
theorem M_eq_layerMoment {P Q D : ℝ →₀ ℝ} {S : Finset ℝ} (hP : IsUnitLaw P) (hQ : IsUnitLaw Q)
    (hD : IsLayer S D) (hPS : P.support ⊆ S) (hQS : Q.support ⊆ S) :
    M P Q = layerMoment D P Q :=
  (isGreatest_M hP hQ).unique (isGreatest_layerMoment hP hQ hD hPS hQS)

/-! ### Uniqueness of the chain coupling of two marginals -/

/-- The point mass of a comonotone pair is determined by the two marginals. -/
theorem comono_mass {γ : α →₀ ℝ} (hγ : ∀ y, 0 ≤ γ y) {f g : α → ℝ} (h : Comono γ f g) (a b : ℝ) :
    E γ (fun y => if f y = a ∧ g y = b then 1 else 0) =
      min (E (γ.mapDomain f) fun x => if a ≤ x then 1 else 0)
          (E (γ.mapDomain g) fun x => if b ≤ x then 1 else 0)
      - min (E (γ.mapDomain f) fun x => if a < x then 1 else 0)
          (E (γ.mapDomain g) fun x => if b ≤ x then 1 else 0)
      - min (E (γ.mapDomain f) fun x => if a ≤ x then 1 else 0)
          (E (γ.mapDomain g) fun x => if b < x then 1 else 0)
      + min (E (γ.mapDomain f) fun x => if a < x then 1 else 0)
          (E (γ.mapDomain g) fun x => if b < x then 1 else 0) := by
  have le_up : ∀ c a b : ℝ, a ≤ b → c ≤ a → c ≤ b := fun _ _ _ h h' => h'.trans h
  have lt_up : ∀ c a b : ℝ, a ≤ b → c < a → c < b := fun _ _ _ h h' => lt_of_lt_of_le h' h
  simp only [E_mapDomain]
  rw [← joint_eq_min hγ _ _ (h.nested (fun x => a ≤ x) (fun x => b ≤ x) (le_up a) (le_up b)),
    ← joint_eq_min hγ _ _ (h.nested (fun x => a < x) (fun x => b ≤ x) (lt_up a) (le_up b)),
    ← joint_eq_min hγ _ _ (h.nested (fun x => a ≤ x) (fun x => b < x) (le_up a) (lt_up b)),
    ← joint_eq_min hγ _ _ (h.nested (fun x => a < x) (fun x => b < x) (lt_up a) (lt_up b)),
    ← E_fsub, ← E_fsub, ← E_fadd]
  refine E_congr fun y _ => ?_
  split_ifs <;> grind

/-- Two chain laws on `ℝ²` with the same marginals are equal. -/
theorem chain_unique {γ γ' : (Fin 2 → ℝ) →₀ ℝ} (hγ : ∀ y, 0 ≤ γ y) (hγ' : ∀ y, 0 ≤ γ' y)
    (hc : IsChainLaw γ) (hc' : IsChainLaw γ')
    (h : ∀ i, γ.mapDomain (fun y => y i) = γ'.mapDomain fun y => y i) : γ = γ' := by
  classical
  ext y
  have key : ∀ ρ : (Fin 2 → ℝ) →₀ ℝ,
      ρ y = E ρ (fun z => if z 0 = y 0 ∧ z 1 = y 1 then 1 else 0) := by
    intro ρ
    rw [← E_indicator ρ y]
    refine E_congr fun z _ => ?_
    have : z = y ↔ z 0 = y 0 ∧ z 1 = y 1 := by rw [funext_iff, Fin.forall_fin_two]
    simp only [this]
  rw [key γ, key γ', comono_mass hγ (hc.comono 0 1), comono_mass hγ' (hc'.comono 0 1), h 0, h 1]

end

end MOTComonotone
