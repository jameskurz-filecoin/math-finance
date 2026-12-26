module

public import MOTComonotone.GeneralD

/-!
# Basket calls have no comonotonicity gap, in any dimension

For every number `d` of assets, all weights `w ≥ 0`, every strike `K` and all finitely supported
marginals on `ℝ`, every martingale law is dominated, for the payoff `(∑ wᵢ yᵢ - K)₊`, by a
martingale law with the same `2d` marginals and a comonotone date-one law.  The same holds for
`max (∑ aᵢ yᵢ + c₀) (∑ bᵢ yᵢ + c₁)` with `a ≤ b`, and after adding any separable payoff `∑ fᵢ(yᵢ)`.

The proof is a primal exchange argument.

* `scalar_swap`: only the exercise probability of a row and, asset by asset, the first moments on
  the exercise event matter for a one-kink payoff.  So the exchange of two rows splits into scalar
  problems, which are solved by moving mass between four explicit measures.
* `Exchangeable`: two rows `x, x'` can be replaced by `x ⊓ x'` and `x ⊔ x'` without loss.
* `exists_comonotone_of_exchangeable`: an exchangeable payoff has no comonotonicity gap.

One kink and nonnegative weights are both needed: `two_kink_gap` and `spread_call_gap`.
-/

@[expose] public section

namespace MOTComonotone

open Finsupp (single)

noncomputable section

variable {d : ℕ}

/-! ### Payoffs -/

/-- The basket call `(∑ wᵢ yᵢ - K)₊`. -/
def basketCall (w : Fin d → ℝ) (K : ℝ) (y : Fin d → ℝ) : ℝ := max (∑ i, w i * y i - K) 0

/-- The maximum of two affine payoffs, `max (∑ aᵢ yᵢ + c₀) (∑ bᵢ yᵢ + c₁)`. -/
def twoBranch (a b : Fin d → ℝ) (c₀ c₁ : ℝ) (y : Fin d → ℝ) : ℝ :=
  max (∑ i, a i * y i + c₀) (∑ i, b i * y i + c₁)

/-- A two-branch payoff is a basket call plus a separable payoff. -/
theorem twoBranch_eq (a b : Fin d → ℝ) (c₀ c₁ : ℝ) (y : Fin d → ℝ) :
    twoBranch a b c₀ c₁ y =
      basketCall (fun i => b i - a i) (c₀ - c₁) y + (∑ i, a i * y i + c₀) := by
  have e : ∑ i, (b i - a i) * y i = ∑ i, b i * y i - ∑ i, a i * y i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [twoBranch, basketCall, e, max_add, max_comm]
  congr 1 <;> ring

/-! ### The scalar swap -/

/-- **Scalar swap.** Two rows exercise with probabilities `p ≤ q`; `a₁, a₀` and `b₁, b₀` are the
parts of the scalar terminal laws on and off exercise.  Mass can be moved between the four measures
so that the total law and the four masses are kept, the first row gets the smaller of the two means,
and the first moment on exercise does not decrease. -/
theorem scalar_swap {a₁ a₀ b₁ b₀ : ℝ →₀ ℝ} {p q : ℝ} (ha₁ : ∀ x, 0 ≤ a₁ x) (ha₀ : ∀ x, 0 ≤ a₀ x)
    (hb₁ : ∀ x, 0 ≤ b₁ x) (hb₀ : ∀ x, 0 ≤ b₀ x) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (ma₁ : E a₁ (fun _ => 1) = p) (ma₀ : E a₀ (fun _ => 1) = 1 - p)
    (mb₁ : E b₁ (fun _ => 1) = q) (mb₀ : E b₀ (fun _ => 1) = 1 - q) :
    ∃ A₁ A₀ B₁ B₀ : ℝ →₀ ℝ, ((∀ x, 0 ≤ A₁ x) ∧ (∀ x, 0 ≤ A₀ x) ∧ (∀ x, 0 ≤ B₁ x) ∧ ∀ x, 0 ≤ B₀ x) ∧
      (E A₁ (fun _ => 1) = p ∧ E A₀ (fun _ => 1) = 1 - p ∧ E B₁ (fun _ => 1) = q ∧
        E B₀ (fun _ => 1) = 1 - q) ∧
      (∀ f, E A₁ f + E A₀ f + (E B₁ f + E B₀ f) = E a₁ f + E a₀ f + (E b₁ f + E b₀ f)) ∧
      mean A₁ + mean A₀ = min (mean a₁ + mean a₀) (mean b₁ + mean b₀) ∧
      mean a₁ + mean b₁ ≤ mean A₁ + mean B₁ := by
  rcases le_or_gt (mean a₁ + mean a₀) (mean b₁ + mean b₀) with hle | hlt
  · exact ⟨a₁, a₀, b₁, b₀, ⟨ha₁, ha₀, hb₁, hb₀⟩, ⟨ma₁, ma₀, mb₁, mb₀⟩, fun _ => rfl,
      (min_eq_left hle).symm, le_rfl⟩
  rw [min_eq_right hlt.le]
  rcases hpq.eq_or_lt with rfl | hD
  · exact ⟨b₁, b₀, a₁, a₀, ⟨hb₁, hb₀, ha₁, ha₀⟩, ⟨mb₁, mb₀, ma₁, ma₀⟩, fun f => by ring, rfl,
      (add_comm _ _).le⟩
  -- the fractions `s + s' = 1` of `b₁` and `t + t' = 1` of `a₀`
  have hq0 : 0 < q := hp.trans_lt hD
  have hp1 : 0 < 1 - p := by linarith
  obtain ⟨s, s', hs, hs', hss, hsq⟩ : ∃ s s' : ℝ, 0 ≤ s ∧ 0 ≤ s' ∧ s + s' = 1 ∧ s * q = p :=
    ⟨p / q, (q - p) / q, div_nonneg hp hq0.le, div_nonneg (by linarith) hq0.le,
      by rw [← add_div, add_sub_cancel, div_self hq0.ne'], div_mul_cancel₀ _ hq0.ne'⟩
  obtain ⟨t, t', ht, ht', htt, htp⟩ : ∃ t t' : ℝ, 0 ≤ t ∧ 0 ≤ t' ∧ t + t' = 1 ∧
      t * (1 - p) = q - p :=
    ⟨(q - p) / (1 - p), (1 - q) / (1 - p), div_nonneg (by linarith) hp1.le,
      div_nonneg (by linarith) hp1.le, by
        rw [← add_div, show q - p + (1 - q) = 1 - p by ring, div_self hp1.ne'],
      div_mul_cancel₀ _ hp1.ne'⟩
  rcases le_or_gt (s' * mean b₁) (t * mean a₀) with hc | hc
  · -- swap the rows, then exchange exercise for non-exercise
    refine ⟨s • b₁, b₀ + s' • b₁, a₁ + t • a₀, t' • a₀, ⟨fun x => ?_, fun x => ?_, fun x => ?_,
      fun x => ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun f => ?_, ?_, ?_⟩
    · exact mul_nonneg hs (hb₁ x)
    · exact add_nonneg (hb₀ x) (mul_nonneg hs' (hb₁ x))
    · exact add_nonneg (ha₁ x) (mul_nonneg ht (ha₀ x))
    · exact mul_nonneg ht' (ha₀ x)
    · rw [E_smul, mb₁, hsq]
    · rw [E_add, E_smul, mb₀, mb₁]; linear_combination q * hss - hsq
    · rw [E_add, E_smul, ma₁, ma₀, htp]; ring
    · rw [E_smul, ma₀]; linear_combination (1 - p) * htt - htp
    · simp only [E_add, E_smul]; linear_combination E b₁ f * hss + E a₀ f * htt
    · simp only [mean, E_add, E_smul]; linear_combination (E b₁ fun x => x) * hss
    · simp only [mean, E_add, E_smul] at hc ⊢
      linear_combination hc - (E b₁ fun x => x) * hss
  · -- exchange exercise for exercise and non-exercise for non-exercise, then interpolate
    set m := s * mean b₁ + mean b₀ + t * mean a₀ with hm
    have hmb : m < mean b₁ + mean b₀ := by
      linear_combination hc + mean b₁ * hss
    have hma : 0 < mean a₁ + mean a₀ - m := by linarith
    obtain ⟨r, r', hr, hr', hrr, hrm⟩ : ∃ r r' : ℝ, 0 ≤ r ∧ 0 ≤ r' ∧ r + r' = 1 ∧
        r * (mean a₁ + mean a₀ - m) = mean b₁ + mean b₀ - m :=
      ⟨(mean b₁ + mean b₀ - m) / (mean a₁ + mean a₀ - m),
        (mean a₁ + mean a₀ - (mean b₁ + mean b₀)) / (mean a₁ + mean a₀ - m),
        div_nonneg (by linarith) hma.le, div_nonneg (by linarith) hma.le, by
          rw [← add_div, div_eq_one_iff_eq hma.ne']; ring, div_mul_cancel₀ _ hma.ne'⟩
    refine ⟨r • a₁ + r' • s • b₁, r • a₀ + r' • (b₀ + t • a₀), r • b₁ + r' • (a₁ + s' • b₁),
      r • b₀ + r' • t' • a₀, ⟨fun x => ?_, fun x => ?_, fun x => ?_,
      fun x => ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun f => ?_, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg hr (ha₁ x)) (mul_nonneg hr' (mul_nonneg hs (hb₁ x)))
    · exact add_nonneg (mul_nonneg hr (ha₀ x))
        (mul_nonneg hr' (add_nonneg (hb₀ x) (mul_nonneg ht (ha₀ x))))
    · exact add_nonneg (mul_nonneg hr (hb₁ x))
        (mul_nonneg hr' (add_nonneg (ha₁ x) (mul_nonneg hs' (hb₁ x))))
    · exact add_nonneg (mul_nonneg hr (hb₀ x)) (mul_nonneg hr' (mul_nonneg ht' (ha₀ x)))
    · simp only [E_add, E_smul, ma₁, mb₁]; linear_combination p * hrr + r' * hsq
    · simp only [E_add, E_smul, ma₀, mb₀]; linear_combination (1 - p) * hrr + r' * htp
    · simp only [E_add, E_smul, ma₁, mb₁]
      linear_combination q * hrr - r' * hsq + r' * q * hss
    · simp only [E_add, E_smul, ma₀, mb₀]
      linear_combination (1 - q) * hrr - r' * htp + r' * (1 - p) * htt
    · simp only [E_add, E_smul]
      linear_combination (E a₁ f + E a₀ f + E b₁ f + E b₀ f) * hrr + r' * E b₁ f * hss
        + r' * E a₀ f * htt
    · simp only [mean, E_add, E_smul] at hm hrm ⊢
      linear_combination hrm + m * hrr - r' * hm
    · simp only [mean, E_add, E_smul]
      refine le_of_eq ?_
      linear_combination -((E a₁ fun x => x) + E b₁ fun x => x) * hrr
        - r' * (E b₁ fun x => x) * hss

/-! ### Exchangeable payoffs -/

/-- `c` is exchangeable: any two terminal laws on `ℝᵈ` with means `x, x'` can be replaced by laws
with means `x ⊓ x'` and `x ⊔ x'`, with the same sum of the scalar marginals and no loss in `c`. -/
def Exchangeable (c : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ κ κ' : (Fin d → ℝ) →₀ ℝ, (∀ y, 0 ≤ κ y) → (∀ y, 0 ≤ κ' y) →
    E κ (fun _ => 1) = 1 → E κ' (fun _ => 1) = 1 →
    ∃ l l' : (Fin d → ℝ) →₀ ℝ, (∀ y, 0 ≤ l y) ∧ (∀ y, 0 ≤ l' y) ∧
      E l (fun _ => 1) = 1 ∧ E l' (fun _ => 1) = 1 ∧
      (∀ i, E l (fun y => y i) = min (E κ fun y => y i) (E κ' fun y => y i)) ∧
      (∀ i, E l' (fun y => y i) = max (E κ fun y => y i) (E κ' fun y => y i)) ∧
      (∀ i (f : ℝ → ℝ), E l (fun y => f (y i)) + E l' (fun y => f (y i)) =
        E κ (fun y => f (y i)) + E κ' fun y => f (y i)) ∧
      E κ c + E κ' c ≤ E l c + E l' c

theorem E_sum {α ι : Type*} (π : α →₀ ℝ) (s : Finset ι) (f : ι → α → ℝ) :
    E π (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, E π (f i) := by
  simp only [E, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- Expectation of the exercised branch in terms of first moments. -/
theorem E_basket (γ : (Fin d → ℝ) →₀ ℝ) (w : Fin d → ℝ) (K : ℝ) :
    E γ (fun y => ∑ i, w i * y i - K) =
      ∑ i, w i * E γ (fun y => y i) - K * E γ (fun _ => 1) := by
  rw [E_fsub, E_const, E_sum]
  simp only [E_fmul]

/-- A separable payoff only sees the scalar marginals, so it can be added for free. -/
theorem Exchangeable.add_separable {c : (Fin d → ℝ) → ℝ} (hc : Exchangeable c)
    (f : Fin d → ℝ → ℝ) (c₀ : ℝ) : Exchangeable fun y => c y + (∑ i, f i (y i) + c₀) := by
  intro κ κ' h0 h0' h1 h1'
  obtain ⟨l, l', l0, l0', l1, l1', hm, hm', hs, hv⟩ := hc κ κ' h0 h0' h1 h1'
  refine ⟨l, l', l0, l0', l1, l1', hm, hm', hs, ?_⟩
  have key : ∑ i, E l (fun y => f i (y i)) + ∑ i, E l' (fun y => f i (y i)) =
      ∑ i, E κ (fun y => f i (y i)) + ∑ i, E κ' fun y => f i (y i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hs i (f i)
  simp only [E_fadd, E_sum, E_const_of_total, h1, h1', l1, l1']
  linarith

/-- The exchange for a basket call when the first row exercises less often. -/
theorem basketCall_exchange [NeZero d] {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (K : ℝ)
    {κ κ' : (Fin d → ℝ) →₀ ℝ} (h0 : ∀ y, 0 ≤ κ y) (h0' : ∀ y, 0 ≤ κ' y)
    (h1 : E κ (fun _ => 1) = 1) (h1' : E κ' (fun _ => 1) = 1)
    (hpq : E κ (fun y => if K < ∑ i, w i * y i then 1 else 0) ≤
      E κ' fun y => if K < ∑ i, w i * y i then 1 else 0) :
    ∃ l l' : (Fin d → ℝ) →₀ ℝ, (∀ y, 0 ≤ l y) ∧ (∀ y, 0 ≤ l' y) ∧
      E l (fun _ => 1) = 1 ∧ E l' (fun _ => 1) = 1 ∧
      (∀ i, E l (fun y => y i) = min (E κ fun y => y i) (E κ' fun y => y i)) ∧
      (∀ i, E l' (fun y => y i) = max (E κ fun y => y i) (E κ' fun y => y i)) ∧
      (∀ i (f : ℝ → ℝ), E l (fun y => f (y i)) + E l' (fun y => f (y i)) =
        E κ (fun y => f (y i)) + E κ' fun y => f (y i)) ∧
      E κ (basketCall w K) + E κ' (basketCall w K) ≤
        E l (basketCall w K) + E l' (basketCall w K) := by
  classical
  let X : (Fin d → ℝ) → Prop := fun y => K < ∑ i, w i * y i
  -- parts of a law on and off exercise
  have split : ∀ (ρ : (Fin d → ℝ) →₀ ℝ) f,
      E (ρ.filter X) f + E (ρ.filter fun y => ¬X y) f = E ρ f := fun ρ f => by
      rw [E_filter, E_filter, ← E_fadd]
      exact E_congr fun y _ => by split_ifs <;> simp_all
  have part0 : ∀ (ρ : (Fin d → ℝ) →₀ ℝ) (P : (Fin d → ℝ) → Prop) [DecidablePred P],
      (∀ y, 0 ≤ ρ y) → ∀ y, 0 ≤ ρ.filter P y := fun ρ P _ h y => by
    rw [Finsupp.filter_apply]; split_ifs; exacts [h y, le_rfl]
  have mass : ∀ ρ : (Fin d → ℝ) →₀ ℝ, E (ρ.filter X) (fun _ => 1) =
      E ρ fun y => if K < ∑ i, w i * y i then 1 else 0 := fun ρ => E_filter _ _ _
  set p := E κ (fun y => if K < ∑ i, w i * y i then 1 else 0) with hp
  set q := E κ' (fun y => if K < ∑ i, w i * y i then 1 else 0) with hq
  have mass0 : E (κ.filter fun y => ¬X y) (fun _ => 1) = 1 - p := by
    linarith [split κ fun _ => 1, mass κ]
  have mass0' : E (κ'.filter fun y => ¬X y) (fun _ => 1) = 1 - q := by
    linarith [split κ' fun _ => 1, mass κ']
  have hp0 : 0 ≤ p := E_nonneg h0 fun y _ => by split_ifs <;> norm_num
  have hq1 : q ≤ 1 := by
    rw [← h1']; exact E_mono h0' fun y _ => by split_ifs <;> norm_num
  -- the scalar swap, asset by asset
  choose A₁ A₀ B₁ B₀ hpos hmass hsum hmean hex using fun i : Fin d =>
    scalar_swap (a₁ := (κ.filter X).mapDomain fun y => y i)
      (a₀ := (κ.filter fun y => ¬X y).mapDomain fun y => y i)
      (b₁ := (κ'.filter X).mapDomain fun y => y i)
      (b₀ := (κ'.filter fun y => ¬X y).mapDomain fun y => y i)
      (mapDomain_nonneg (part0 κ X h0)) (mapDomain_nonneg (part0 κ _ h0))
      (mapDomain_nonneg (part0 κ' X h0')) (mapDomain_nonneg (part0 κ' _ h0')) hp0 hpq hq1
      ((E_mapDomain _ _ _).trans (mass κ)) ((E_mapDomain _ _ _).trans mass0)
      ((E_mapDomain _ _ _).trans (mass κ')) ((E_mapDomain _ _ _).trans mass0')
  simp only [mean, E_mapDomain, split] at hsum hmean hex
  -- couple the assets, separately on and off exercise
  obtain ⟨g₁, g0₁, -, gm₁⟩ := exists_chain_coupling A₁ (fun i => (hpos i).1) p fun i => (hmass i).1
  obtain ⟨g₀, g0₀, -, gm₀⟩ := exists_chain_coupling A₀ (fun i => (hpos i).2.1) (1 - p)
    fun i => (hmass i).2.1
  obtain ⟨k₁, k0₁, -, km₁⟩ := exists_chain_coupling B₁ (fun i => (hpos i).2.2.1) q
    fun i => (hmass i).2.2.1
  obtain ⟨k₀, k0₀, -, km₀⟩ := exists_chain_coupling B₀ (fun i => (hpos i).2.2.2) (1 - q)
    fun i => (hmass i).2.2.2
  have marg : ∀ {γ : (Fin d → ℝ) →₀ ℝ} {P : Fin d → ℝ →₀ ℝ},
      (∀ i, γ.mapDomain (fun y => y i) = P i) → ∀ i (f : ℝ → ℝ),
      E γ (fun y => f (y i)) = E (P i) f := fun h i f => by rw [← h i, E_mapDomain]
  have tot : ∀ {γ : (Fin d → ℝ) →₀ ℝ} {P : Fin d → ℝ →₀ ℝ} {m : ℝ},
      (∀ i, γ.mapDomain (fun y => y i) = P i) → (∀ i, E (P i) (fun _ => 1) = m) →
      E γ (fun _ => 1) = m := fun h hm => (marg h 0 fun _ => 1).trans (hm 0)
  have t₁ := tot gm₁ fun i => (hmass i).1
  have t₀ := tot gm₀ fun i => (hmass i).2.1
  have u₁ := tot km₁ fun i => (hmass i).2.2.1
  have u₀ := tot km₀ fun i => (hmass i).2.2.2
  have hsum' : ∀ i (f : ℝ → ℝ), E (g₁ + g₀) (fun y => f (y i)) + E (k₁ + k₀) (fun y => f (y i)) =
      E κ (fun y => f (y i)) + E κ' fun y => f (y i) := fun i f => by
    rw [E_add, E_add, marg gm₁, marg gm₀, marg km₁, marg km₀, hsum]
  have hlow : ∀ i, E (g₁ + g₀) (fun y => y i) = min (E κ fun y => y i) (E κ' fun y => y i) :=
    fun i => by
      rw [E_add, marg gm₁ i fun x => x, marg gm₀ i fun x => x, hmean]
  refine ⟨g₁ + g₀, k₁ + k₀, fun y => add_nonneg (g0₁ y) (g0₀ y),
    fun y => add_nonneg (k0₁ y) (k0₀ y), by rw [E_add, t₁, t₀]; ring, by rw [E_add, u₁, u₀]; ring,
    hlow, fun i => ?_, hsum', ?_⟩
  · have e1 := hsum' i fun x => x
    have e2 := min_add_max (E κ fun y => y i) (E κ' fun y => y i)
    rw [hlow] at e1
    linarith
  · -- the old value is computed on exercise, the new value is at least the same expression
    have old : ∀ ρ : (Fin d → ℝ) →₀ ℝ, E ρ (basketCall w K) =
        ∑ i, w i * E (ρ.filter X) (fun y => y i) - K * E (ρ.filter X) fun _ => 1 := fun ρ => by
      rw [← E_basket, E_filter]
      refine E_congr fun y _ => ?_
      by_cases h : X y
      · rw [ite_eq_left h]; exact max_eq_left (sub_nonneg.mpr (le_of_lt h))
      · rw [ite_eq_right h]; exact max_eq_right (sub_nonpos.mpr (not_lt.mp h))
    have new : ∀ γ γ' : (Fin d → ℝ) →₀ ℝ, (∀ y, 0 ≤ γ y) → (∀ y, 0 ≤ γ' y) →
        ∑ i, w i * E γ (fun y => y i) - K * E γ (fun _ => 1) ≤ E (γ + γ') (basketCall w K) :=
      fun γ γ' h h' => by
        rw [← E_basket, E_add]
        have e1 := E_mono h (f := fun y => ∑ i, w i * y i - K) (g := basketCall w K)
          fun y _ => le_max_left _ _
        have e2 := E_nonneg h' (f := basketCall w K) fun y _ => le_max_right _ _
        linarith
    have n₁ := new g₁ g₀ g0₁ g0₀
    have n₂ := new k₁ k₀ k0₁ k0₀
    have cmp : ∑ i, w i * E (κ.filter X) (fun y => y i) +
          ∑ i, w i * E (κ'.filter X) (fun y => y i) ≤
        ∑ i, w i * E g₁ (fun y => y i) + ∑ i, w i * E k₁ fun y => y i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_add, ← mul_add, marg gm₁ i fun x => x, marg km₁ i fun x => x]
      exact mul_le_mul_of_nonneg_left (hex i) (hw i)
    rw [old, old, mass, mass]
    rw [t₁] at n₁
    rw [u₁] at n₂
    linarith

/-- Basket calls with nonnegative weights are exchangeable. -/
theorem exchangeable_basketCall [NeZero d] {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (K : ℝ) :
    Exchangeable (basketCall w K) := by
  intro κ κ' h0 h0' h1 h1'
  rcases le_total (E κ fun y => if K < ∑ i, w i * y i then 1 else 0)
    (E κ' fun y => if K < ∑ i, w i * y i then 1 else 0) with h | h
  · exact basketCall_exchange hw K h0 h0' h1 h1' h
  · obtain ⟨l, l', l0, l0', l1, l1', hm, hm', hs, hv⟩ := basketCall_exchange hw K h0' h0 h1' h1 h
    exact ⟨l, l', l0, l0', l1, l1', fun i => (hm i).trans (min_comm _ _),
      fun i => (hm' i).trans (max_comm _ _), fun i f => (hs i f).trans (add_comm _ _),
      (add_comm _ _).trans_le hv⟩

/-! ### Uncrossing two rows -/

/-- Two incomparable rows can be uncrossed: the marginals are kept, an exchangeable payoff does not
decrease and `E (∑ Xᵢ)²` increases strictly. -/
theorem Exchangeable.uncross [NeZero d] {c : (Fin d → ℝ) → ℝ} (hc : Exchangeable c)
    {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsRealMartingaleLaw μ ν π) {x x' : Fin d → ℝ}
    (hx : x ∈ (dateOne π).support) (hx' : x' ∈ (dateOne π).support) (h₁ : ¬x ≤ x') (h₂ : ¬x' ≤ x) :
    ∃ π', IsRealMartingaleLaw μ ν π' ∧ E π (fun z => c z.2) ≤ E π' (fun z => c z.2) ∧
      E π (fun z => (∑ i, z.1 i) ^ 2) < E π' fun z => (∑ i, z.1 i) ^ 2 := by
  have k := fun i => h.kernel_mean hx i
  have k' := fun i => h.kernel_mean hx' i
  have K1 := kernel_total hx
  have K1' := kernel_total hx'
  obtain ⟨l, l', l0, l0', l1, l1', hm, hm', hms, hval⟩ :=
    hc _ _ (kernel_nonneg h.nonneg x) (kernel_nonneg h.nonneg x') K1 K1'
  simp only [k, k'] at hm hm'
  have mpos := pos_of_mem_support (dateOne_nonneg h.nonneg) hx
  have mpos' := pos_of_mem_support (dateOne_nonneg h.nonneg) hx'
  obtain ⟨ε, hε, hεm, hεm'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ dateOne π x ∧ ε ≤ dateOne π x' :=
    ⟨min _ _, lt_min mpos mpos', min_le_left _ _, min_le_right _ _⟩
  let π' : PathLaw d := π - ε • (push x (kernel π x) + push x' (kernel π x'))
    + ε • (push (x ⊓ x') l + push (x ⊔ x') l')
  have Eπ' : ∀ f, E π' f = E π f
      - ε * (E (kernel π x) (fun y => f (x, y)) + E (kernel π x') fun y => f (x', y))
      + ε * (E l (fun y => f (x ⊓ x', y)) + E l' fun y => f (x ⊔ x', y)) := fun f => by
    simp only [π', E_add, E_sub, E_smul, E_push]
  have hne : x ≠ x' := fun e => h₁ e.le
  refine ⟨π', .of_test h.law_initial (fun z => ?_) (fun i f => ?_) (fun i f => ?_)
    (fun g i => ?_), ?_, ?_⟩
  · have hrow : 0 ≤ π z - ε * (push x (kernel π x) z + push x' (kernel π x') z) := by
      have hz := h.nonneg z
      have key : ∀ c : ℝ, 0 < c → ε ≤ c → ε * (c⁻¹ * π z) ≤ π z := fun c hc hεc => by
        rw [← mul_assoc, ← div_eq_mul_inv]
        exact mul_le_of_le_one_left hz ((div_le_one hc).mpr hεc)
      rw [push_kernel_apply, push_kernel_apply]
      by_cases e : z.1 = x
      · have e' : z.1 ≠ x' := fun e' => hne (e.symm.trans e')
        rw [ite_eq_left e, ite_eq_right e', add_zero]
        linarith [key _ mpos hεm]
      · rw [ite_eq_right e, zero_add]
        split_ifs
        · linarith [key _ mpos' hεm']
        · simpa using hz
    have hnew : 0 ≤ ε * (push (x ⊓ x') l z + push (x ⊔ x') l' z) :=
      mul_nonneg hε.le (add_nonneg (push_nonneg l0 z) (push_nonneg l0' z))
    simp only [π', add_apply, sub_apply, smul_apply, smul_eq_mul]
    linarith
  · rw [Eπ', h.E_initial i f]
    dsimp only
    rw [E_const_of_total K1, E_const_of_total K1', E_const_of_total l1, E_const_of_total l1',
      Pi.inf_apply, Pi.sup_apply]
    rcases le_total (x i) (x' i) with hi | hi
    · rw [inf_eq_left.mpr hi, sup_eq_right.mpr hi]; ring
    · rw [inf_eq_right.mpr hi, sup_eq_left.mpr hi]; ring
  · rw [Eπ', h.E_terminal i f]
    linear_combination ε * hms i f
  · rw [Eπ', h.test g i]
    have t : ∀ (ρ : (Fin d → ℝ) →₀ ℝ) (v : Fin d → ℝ), E ρ (fun _ => 1) = 1 →
        E ρ (fun y => y i) = v i → E ρ (fun y => g v * (y i - v i)) = 0 := fun ρ v h1 h2 => by
      rw [E_fmul, E_fsub, E_const_of_total h1, h2, sub_self, mul_zero]
    dsimp only
    rw [t _ x K1 (k i), t _ x' K1' (k' i), t l (x ⊓ x') l1 (hm i), t l' (x ⊔ x') l1' (hm' i)]
    ring
  · rw [Eπ']
    linarith [mul_le_mul_of_nonneg_left hval hε.le]
  · rw [Eπ']
    dsimp only
    rw [E_const_of_total K1, E_const_of_total K1', E_const_of_total l1, E_const_of_total l1']
    obtain ⟨i, hi⟩ := not_forall.mp h₁
    obtain ⟨j, hj⟩ := not_forall.mp h₂
    have s1 : ∑ i, (x ⊓ x') i < ∑ i, x i :=
      Finset.sum_lt_sum (fun i _ => inf_le_left) ⟨i, Finset.mem_univ i, inf_lt_left.mpr hi⟩
    have s2 : ∑ i, (x ⊓ x') i < ∑ i, x' i :=
      Finset.sum_lt_sum (fun i _ => inf_le_right) ⟨j, Finset.mem_univ j, inf_lt_right.mpr hj⟩
    have s3 : ∑ i, (x ⊓ x') i + ∑ i, (x ⊔ x') i = ∑ i, x i + ∑ i, x' i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => inf_add_sup (x i) (x' i)
    have s4 : ∑ i, (x ⊔ x') i = ∑ i, x i + ∑ i, x' i - ∑ i, (x ⊓ x') i := by linarith
    have : 0 < ε * (2 * ((∑ i, x i - ∑ i, (x ⊓ x') i) * (∑ i, x' i - ∑ i, (x ⊓ x') i))) :=
      mul_pos hε (mul_pos two_pos (mul_pos (sub_pos.mpr s1) (sub_pos.mpr s2)))
    rw [s4]
    linear_combination this

/-- **No gap for exchangeable payoffs.** Every martingale law is dominated by a martingale law with
the same marginals and a comonotone date-one law. -/
theorem exists_comonotone_of_exchangeable [NeZero d] {c : (Fin d → ℝ) → ℝ} (hc : Exchangeable c)
    {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsRealMartingaleLaw μ ν π) :
    ∃ π', IsRealMartingaleLaw μ ν π' ∧ IsComonotone π' ∧
      E π (fun z => c z.2) ≤ E π' fun z => c z.2 := by
  let g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun z => (∑ i, z.1 i) ^ 2
  -- maximizers of `c + ε g` are comonotone
  have pen : ∀ ε : ℝ, 0 < ε → ∃ ρ, IsRealMartingaleLaw μ ν ρ ∧ IsComonotone ρ ∧
      E π (fun z => c z.2) + ε * E π g ≤ E ρ (fun z => c z.2) + ε * E ρ g := by
    intro ε hε
    obtain ⟨ρ, hρ, -, hmax⟩ := exists_max (fun _ _ => False) (fun z => c z.2 + ε * g z) h
      fun _ _ h => h.elim
    have hmax' : ∀ ρ', IsRealMartingaleLaw μ ν ρ' →
        E ρ' (fun z => c z.2) + ε * E ρ' g ≤ E ρ (fun z => c z.2) + ε * E ρ g := fun ρ' h' => by
      have := hmax ρ' h' fun _ _ h => h.elim
      rwa [E_fadd, E_fadd, E_fmul, E_fmul] at this
    refine ⟨ρ, hρ, fun z hz z' hz' => ?_, hmax' π h⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨ρ', hρ', hv, hlt⟩ := hc.uncross hρ (mem_support_mapDomain hρ.nonneg hz)
      (mem_support_mapDomain hρ.nonneg hz') hcon.1 hcon.2
    linarith [hmax' ρ' hρ', mul_lt_mul_of_pos_left hlt hε]
  -- the best comonotone law, and a bound for `g`
  obtain ⟨ρ₁, hρ₁, hc₁, -⟩ := pen 1 one_pos
  obtain ⟨π', hπ', hc', hbest⟩ := exists_max (fun z z' => ¬(z.1 ≤ z'.1 ∨ z'.1 ≤ z.1))
    (fun z => c z.2) hρ₁ (isComonotone_iff.mp hc₁)
  obtain ⟨σ, -, -, hσ⟩ := exists_max (fun _ _ => False) g h fun _ _ h => h.elim
  refine ⟨π', hπ', isComonotone_iff.mpr hc', le_of_forall_pos_le_add fun δ hδ => ?_⟩
  have hG : 0 ≤ E σ g - E π g := sub_nonneg.mpr (hσ π h fun _ _ h => h.elim)
  obtain ⟨ρ, hρ, hcρ, hle⟩ := pen (δ / (E σ g - E π g + 1)) (by positivity)
  have b1 := hbest ρ hρ (isComonotone_iff.mp hcρ)
  have b2 := hσ ρ hρ fun _ _ h => h.elim
  have b3 : δ / (E σ g - E π g + 1) * (E ρ g - E π g) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  linarith

/-! ### The theorems -/

/-- **Basket calls plus separable payoffs have no comonotonicity gap**, for every number of assets,
nonnegative weights, every strike and all finitely supported marginals on `ℝ`. -/
theorem basket_call_separable_exact_comonotone {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (K : ℝ)
    (f : Fin d → ℝ → ℝ) (c₀ : ℝ) {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d}
    (h : IsRealMartingaleLaw μ ν π) :
    ∃ π', IsRealMartingaleLaw μ ν π' ∧ IsComonotone π' ∧
      E π (fun z => basketCall w K z.2 + (∑ i, f i (z.2 i) + c₀)) ≤
        E π' fun z => basketCall w K z.2 + (∑ i, f i (z.2 i) + c₀) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨π, h, fun _ _ _ _ => Or.inl fun i => i.elim0, le_rfl⟩
  · have : NeZero d := ⟨hd.ne'⟩
    exact exists_comonotone_of_exchangeable ((exchangeable_basketCall hw K).add_separable f c₀) h

/-- **Basket calls have no comonotonicity gap.** Let `w ≥ 0`.  Every martingale law `π` of `d`
assets with finitely supported marginals on `ℝ` is dominated, for the payoff `(∑ wᵢ yᵢ - K)₊`, by a
martingale law with the same `2d` marginals and a comonotone date-one law. -/
theorem basket_call_exact_comonotone {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (K : ℝ)
    {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsRealMartingaleLaw μ ν π) :
    ∃ π', IsRealMartingaleLaw μ ν π' ∧ IsComonotone π' ∧
      E π (fun z => basketCall w K z.2) ≤ E π' fun z => basketCall w K z.2 := by
  simpa using basket_call_separable_exact_comonotone hw K (fun _ _ => 0) 0 h

/-- **Two-branch payoffs have no comonotonicity gap**: the same for
`max (∑ aᵢ yᵢ + c₀) (∑ bᵢ yᵢ + c₁)` whenever `a ≤ b`. -/
theorem two_branch_exact_comonotone {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (c₀ c₁ : ℝ)
    {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsRealMartingaleLaw μ ν π) :
    ∃ π', IsRealMartingaleLaw μ ν π' ∧ IsComonotone π' ∧
      E π (fun z => twoBranch a b c₀ c₁ z.2) ≤ E π' fun z => twoBranch a b c₀ c₁ z.2 := by
  simp only [twoBranch_eq]
  exact basket_call_separable_exact_comonotone (fun i => sub_nonneg.mpr (hab i)) (c₀ - c₁)
    (fun i y => a i * y) c₀ h

/-- A martingale law on `ℝ` whose marginals live on `[0, 1]` is a martingale law on `[0, 1]`. -/
theorem IsRealMartingaleLaw.unit_of_marginals {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d}
    (h : IsRealMartingaleLaw μ ν π) (hμ : ∀ i, IsUnitLaw (μ i)) (hν : ∀ i, IsUnitLaw (ν i)) :
    IsMartingaleLaw μ ν π :=
  ⟨h.nonneg, h.total, fun _ hz i => ⟨(hμ i).unit _ (h.mem_supports hz i).1,
    (hν i).unit _ (h.mem_supports hz i).2⟩, h.initial, h.terminal, h.martingale⟩

/-- The two-branch theorem inside the class of martingale laws on `[0, 1]`. -/
theorem two_branch_exact_comonotone_unit {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (c₀ c₁ : ℝ)
    {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsMartingaleLaw μ ν π) :
    ∃ π', IsMartingaleLaw μ ν π' ∧ IsComonotone π' ∧
      E π (fun z => twoBranch a b c₀ c₁ z.2) ≤ E π' fun z => twoBranch a b c₀ c₁ z.2 := by
  obtain ⟨π', hπ', hc, hv⟩ := two_branch_exact_comonotone hab c₀ c₁ h.real
  exact ⟨π', hπ'.unit_of_marginals h.isUnitLaw_initial h.isUnitLaw_terminal, hc, hv⟩

/-- The basket call theorem inside the class of martingale laws on `[0, 1]`. -/
theorem basket_call_exact_comonotone_unit {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (K : ℝ)
    {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsMartingaleLaw μ ν π) :
    ∃ π', IsMartingaleLaw μ ν π' ∧ IsComonotone π' ∧
      E π (fun z => basketCall w K z.2) ≤ E π' fun z => basketCall w K z.2 := by
  obtain ⟨π', hπ', hc, hv⟩ := basket_call_exact_comonotone hw K h.real
  exact ⟨π', hπ'.unit_of_marginals h.isUnitLaw_initial h.isUnitLaw_terminal, hc, hv⟩

/-! ### Optimal values -/

/-- Expected payoffs of all martingale laws with marginals `μ, ν`. -/
def freeValues (c : (Fin d → ℝ) → ℝ) (μ ν : Fin d → ℝ →₀ ℝ) : Set ℝ :=
  {v | ∃ π, IsRealMartingaleLaw μ ν π ∧ v = E π fun z => c z.2}

/-- Expected payoffs of the martingale laws with marginals `μ, ν` and comonotone date-one law. -/
def comonotoneValues (c : (Fin d → ℝ) → ℝ) (μ ν : Fin d → ℝ →₀ ℝ) : Set ℝ :=
  {v | ∃ π, IsRealMartingaleLaw μ ν π ∧ IsComonotone π ∧ v = E π fun z => c z.2}

/-- In a feasible market both optimal values of a two-branch payoff are attained, and they are
equal. -/
theorem two_branch_optimum {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (c₀ c₁ : ℝ)
    {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsRealMartingaleLaw μ ν π) :
    ∃ V, IsGreatest (freeValues (twoBranch a b c₀ c₁) μ ν) V ∧
      IsGreatest (comonotoneValues (twoBranch a b c₀ c₁) μ ν) V := by
  obtain ⟨ρ, hρ, hmax⟩ : ∃ ρ, IsRealMartingaleLaw μ ν ρ ∧ ∀ ρ', IsRealMartingaleLaw μ ν ρ' →
      E ρ' (fun z => twoBranch a b c₀ c₁ z.2) ≤ E ρ fun z => twoBranch a b c₀ c₁ z.2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨π, h, fun ρ' h' => le_of_eq ?_⟩
      simp only [twoBranch, Finset.univ_eq_empty, Finset.sum_empty]
      rw [E_const_of_total h.total, E_const_of_total h'.total]
    · have : NeZero d := ⟨hd.ne'⟩
      obtain ⟨ρ, hρ, -, hmax⟩ := exists_max (fun _ _ => False)
        (fun z => twoBranch a b c₀ c₁ z.2) h fun _ _ h => h.elim
      exact ⟨ρ, hρ, fun ρ' h' => hmax ρ' h' fun _ _ h => h.elim⟩
  obtain ⟨π', hπ', hc, hv⟩ := two_branch_exact_comonotone hab c₀ c₁ hρ
  refine ⟨_, ⟨⟨ρ, hρ, rfl⟩, ?_⟩, ⟨π', hπ', hc, le_antisymm hv (hmax π' hπ')⟩, ?_⟩
  · rintro v ⟨σ, hσ, rfl⟩; exact hmax σ hσ
  · rintro v ⟨σ, hσ, -, rfl⟩; exact hmax σ hσ

/-- The two suprema of a two-branch payoff agree in every market. -/
theorem two_branch_sSup_eq {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (c₀ c₁ : ℝ)
    (μ ν : Fin d → ℝ →₀ ℝ) :
    sSup (freeValues (twoBranch a b c₀ c₁) μ ν) =
      sSup (comonotoneValues (twoBranch a b c₀ c₁) μ ν) := by
  by_cases hex : ∃ π, IsRealMartingaleLaw μ ν π
  · obtain ⟨π, h⟩ := hex
    obtain ⟨V, h1, h2⟩ := two_branch_optimum hab c₀ c₁ h
    rw [h1.csSup_eq, h2.csSup_eq]
  · have e1 : freeValues (twoBranch a b c₀ c₁) μ ν = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨π, h, _⟩ => hex ⟨π, h⟩
    have e2 : comonotoneValues (twoBranch a b c₀ c₁) μ ν = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨π, h, _⟩ => hex ⟨π, h⟩
    rw [e1, e2]

theorem basketCall_eq_twoBranch (w : Fin d → ℝ) (K : ℝ) :
    basketCall w K = twoBranch (fun _ => 0) w 0 (-K) := by
  funext y
  simp [basketCall, twoBranch, max_comm, sub_eq_add_neg]

/-- In a feasible market both optimal basket call values are attained, and they are equal. -/
theorem basket_call_optimum {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (K : ℝ)
    {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsRealMartingaleLaw μ ν π) :
    ∃ V, IsGreatest (freeValues (basketCall w K) μ ν) V ∧
      IsGreatest (comonotoneValues (basketCall w K) μ ν) V := by
  rw [basketCall_eq_twoBranch]
  exact two_branch_optimum hw 0 (-K) h

/-- The two basket call suprema agree in every market. -/
theorem basket_call_sSup_eq {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (K : ℝ) (μ ν : Fin d → ℝ →₀ ℝ) :
    sSup (freeValues (basketCall w K) μ ν) = sSup (comonotoneValues (basketCall w K) μ ν) := by
  rw [basketCall_eq_twoBranch]
  exact two_branch_sSup_eq hw 0 (-K) μ ν

/-! ### Two kinks: a gap of `1/8` -/

/-- The sum of two basket calls `(y₁ + y₂ + y₃ - 1)₊ + (y₁ + y₂ + y₃ - 2)₊`. -/
def twoKink (y : Fin 3 → ℝ) : ℝ := basketCall (fun _ => 1) 1 y + basketCall (fun _ => 1) 2 y

/-- On the terminal grid of the sharp market the two-kink payoff is `y₁y₂ + y₁y₃ + y₂y₃`. -/
theorem twoKink_value {π : PathLaw 3} (h : IsMartingaleLaw sharpInit sharpTerm π) :
    E π (fun z => twoKink z.2) = value π := by
  refine E_congr fun z hz => ?_
  have t0 : z.2 0 = 0 ∨ z.2 0 = 1 :=
    (mem_support_add (h.mem_supports hz 0).2).imp mem_support_single mem_support_single
  have t1 : z.2 1 = 0 ∨ z.2 1 = 1 :=
    (mem_support_add (h.mem_supports hz 1).2).imp mem_support_single mem_support_single
  have t2 : (z.2 2 = 0 ∨ z.2 2 = 1/2) ∨ z.2 2 = 1 :=
    (mem_support_add (h.mem_supports hz 2).2).imp
      (fun h => (mem_support_add h).imp mem_support_single mem_support_single)
      mem_support_single
  simp only [twoKink, basketCall, payoff, Fin.sum_univ_three]
  rcases t0 with t0 | t0 <;> rcases t1 with t1 | t1 <;> rcases t2 with (t2 | t2) | t2 <;>
    rw [t0, t1, t2] <;> norm_num

/-- **Two kinks fail.** For `(y₁ + y₂ + y₃ - 1)₊ + (y₁ + y₂ + y₃ - 2)₊` on the sharp market the
unrestricted optimum is `1` and the comonotone date-one optimum is `7/8`. -/
theorem two_kink_gap :
    IsGreatest (freeValues twoKink sharpInit sharpTerm) 1 ∧
      IsGreatest (comonotoneValues twoKink sharpInit sharpTerm) (7 / 8) := by
  refine ⟨⟨⟨sharpFree, sharpFree_isMartingaleLaw.real, ?_⟩, ?_⟩,
    ⟨⟨sharpUp, sharpUp_isMartingaleLaw.real, sharpUp_isComonotone, ?_⟩, ?_⟩⟩
  · rw [twoKink_value sharpFree_isMartingaleLaw, sharpFree_value]
  · rintro v ⟨π, h, rfl⟩
    have h' := h.unit_of_marginals sharpInit_unit sharpTerm_unit
    rw [twoKink_value h']
    exact sharp_unrestricted_le h'
  · rw [twoKink_value sharpUp_isMartingaleLaw, sharpUp_value]
  · rintro v ⟨π, h, hc, rfl⟩
    have h' := h.unit_of_marginals sharpInit_unit sharpTerm_unit
    rw [twoKink_value h']
    exact sharp_comonotone_le h' hc

/-! ### A negative weight: a gap of `1/2` -/

/-- The spread call `(y₁ + y₂ - y₃ - 1)₊`. -/
def spreadCall : (Fin 3 → ℝ) → ℝ := basketCall ![1, 1, -1] 1

theorem spreadCall_apply (y : Fin 3 → ℝ) : spreadCall y = max (y 0 + y 1 - y 2 - 1) 0 := by
  simp [spreadCall, basketCall, Fin.sum_univ_three, sub_eq_add_neg]

/-- A fair coin for every asset, at both dates. -/
def coinMarg : Fin 3 → ℝ →₀ ℝ := fun _ => single 0 (1/2) + single 1 (1/2)

/-- The third asset moves against the first two. -/
def coinFree : PathLaw 3 :=
  single (![0, 0, 1], ![0, 0, 1]) (1/2) + single (![1, 1, 0], ![1, 1, 0]) (1/2)

/-- All three assets move together. -/
def coinUp : PathLaw 3 :=
  single (![0, 0, 0], ![0, 0, 0]) (1/2) + single (![1, 1, 1], ![1, 1, 1]) (1/2)

theorem coinMarg_unit (i : Fin 3) : IsUnitLaw (coinMarg i) := by
  dsimp only [coinMarg]; unit_atoms

theorem coinFree_isMartingaleLaw : IsMartingaleLaw coinMarg coinMarg coinFree := by
  refine .of_test coinMarg_unit coinMarg_unit (fun z => ?_) (fun i f => ?_) (fun i f => ?_)
    (fun g i => ?_)
  · exact add_nonneg (single_nonneg' _ (by norm_num) _) (single_nonneg' _ (by norm_num) _)
  · fin_cases i <;> simp [coinFree, coinMarg]
    ring
  · fin_cases i <;> simp [coinFree, coinMarg]
    ring
  · fin_cases i <;> simp [coinFree]

theorem coinUp_isMartingaleLaw : IsMartingaleLaw coinMarg coinMarg coinUp := by
  refine .of_test coinMarg_unit coinMarg_unit (fun z => ?_) (fun i f => ?_) (fun i f => ?_)
    (fun g i => ?_)
  · exact add_nonneg (single_nonneg' _ (by norm_num) _) (single_nonneg' _ (by norm_num) _)
  · fin_cases i <;> simp [coinUp, coinMarg]
  · fin_cases i <;> simp [coinUp, coinMarg]
  · fin_cases i <;> simp [coinUp]

theorem coinUp_isComonotone : IsComonotone coinUp := by
  have h : ∀ z ∈ coinUp.support, z.1 = ![0, 0, 0] ∨ z.1 = ![1, 1, 1] := fun z hz =>
    (mem_support_add hz).imp (fun h => by rw [mem_support_single h])
      fun h => by rw [mem_support_single h]
  have hle : (![0, 0, 0] : Fin 3 → ℝ) ≤ ![1, 1, 1] := by
    intro i; fin_cases i <;> norm_num
  intro z hz z' hz'
  rcases h z hz with h1 | h1 <;> rcases h z' hz' with h2 | h2 <;> rw [h1, h2]
  · exact Or.inl le_rfl
  · exact Or.inl hle
  · exact Or.inr hle
  · exact Or.inl le_rfl

theorem coin_mem {x : ℝ} {i : Fin 3} (h : x ∈ (coinMarg i).support) : x = 0 ∨ x = 1 :=
  (mem_support_add h).imp mem_support_single mem_support_single

/-- Under a comonotone date-one law the first and the third coin agree. -/
theorem coin_rows {π : PathLaw 3} (h : IsMartingaleLaw coinMarg coinMarg π) (hc : IsComonotone π) :
    ∀ z ∈ π.support, z.1 0 = z.1 2 := by
  have r := fun z hz i => coin_mem (h.mem_supports (z := z) hz i).1
  have mean0 : ∀ i j, E π (fun z => z.1 i - z.1 j) = 0 := fun i j => by
    rw [E_fsub, h.E_initial i fun x => x, h.E_initial j fun x => x]; simp [coinMarg]
  -- a nonnegative difference with mean zero vanishes
  have van : ∀ i j, (∀ z ∈ π.support, z.1 j ≤ z.1 i) → ∀ z ∈ π.support, z.1 i = z.1 j := by
    intro i j hle z hz
    have := (Finset.sum_eq_zero_iff_of_nonneg fun z hz =>
      mul_nonneg (h.nonneg z) (sub_nonneg.mpr (hle z hz))).mp (mean0 i j) z hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pos_of_mem_support h.nonneg hz).ne')
  by_cases hex : ∃ z ∈ π.support, z.1 0 < z.1 2
  · obtain ⟨w, hw, hlt⟩ := hex
    have hw' : w.1 0 = 0 ∧ w.1 2 = 1 := by
      rcases r w hw 0 with a | a <;> rcases r w hw 2 with b | b <;> rw [a, b] at hlt <;>
        first | exact ⟨a, b⟩ | exact absurd hlt (by norm_num)
    refine fun z hz => (van 2 0 (fun z hz => ?_) z hz).symm
    have u := h.unit z hz
    rcases hc w hw z hz with hle | hle
    · exact (u 0).1.2.trans (hw'.2 ▸ hle 2)
    · exact (hw'.1 ▸ hle 0 : z.1 0 ≤ 0).trans (u 2).1.1
  · exact van 0 2 fun z hz => not_lt.mp fun hlt => hex ⟨z, hz, hlt⟩

/-- **A negative weight fails.** For the spread call `(y₁ + y₂ - y₃ - 1)₊` and three fair coins the
unrestricted optimum is `1/2` and the comonotone date-one optimum is `0`. -/
theorem spread_call_gap :
    IsGreatest (freeValues spreadCall coinMarg coinMarg) (1 / 2) ∧
      IsGreatest (comonotoneValues spreadCall coinMarg coinMarg) 0 := by
  refine ⟨⟨⟨coinFree, coinFree_isMartingaleLaw.real, ?_⟩, ?_⟩,
    ⟨⟨coinUp, coinUp_isMartingaleLaw.real, coinUp_isComonotone, ?_⟩, ?_⟩⟩
  · simp [coinFree, spreadCall_apply]
  · rintro v ⟨π, h, rfl⟩
    have e : E π (fun z => z.2 0) = 1 / 2 := by
      rw [h.E_terminal 0 fun x => x]; simp [coinMarg]
    rw [← e]
    refine E_mono h.nonneg fun z hz => ?_
    have t := fun i => coin_mem (h.mem_supports hz i).2
    rw [spreadCall_apply]
    rcases t 0 with a | a <;> rcases t 1 with b | b <;> rcases t 2 with c | c <;> rw [a, b, c] <;>
      norm_num
  · simp [coinUp, spreadCall_apply]
  · rintro v ⟨π, h, hc, rfl⟩
    have h' := h.unit_of_marginals coinMarg_unit coinMarg_unit
    have hdual : ∀ z ∈ π.support, spreadCall z.2 ≤
        (1 - z.1 0) * (z.2 0 - z.1 0) + -z.1 0 * (z.2 2 - z.1 2) := by
      intro z hz
      have t := fun i => coin_mem (h.mem_supports hz i).2
      rw [spreadCall_apply, ← coin_rows h' hc z hz]
      rcases coin_mem (h.mem_supports hz 0).1 with r | r <;> rcases t 0 with a | a <;>
        rcases t 1 with b | b <;> rcases t 2 with c | c <;> rw [r, a, b, c] <;> norm_num
    refine (E_mono h.nonneg hdual).trans (le_of_eq ?_)
    rw [E_fadd, h.test (fun x => 1 - x 0) 0, h.test (fun x => -x 0) 2, add_zero]

/-! ### The dichotomy on one market -/

/-- **Sharp dichotomy.** On the sharp three-asset market every basket call with nonnegative weights
has equal unrestricted and comonotone optima, while two kinks and the quadratic payoff
`y₁y₂ + y₁y₃ + y₂y₃` both have optima `1` and `7/8`. -/
theorem sharp_dichotomy :
    (∀ (w : Fin 3 → ℝ) (K : ℝ), (∀ i, 0 ≤ w i) →
      ∃ V, IsGreatest (freeValues (basketCall w K) sharpInit sharpTerm) V ∧
        IsGreatest (comonotoneValues (basketCall w K) sharpInit sharpTerm) V) ∧
    (IsGreatest (freeValues twoKink sharpInit sharpTerm) 1 ∧
      IsGreatest (comonotoneValues twoKink sharpInit sharpTerm) (7 / 8)) ∧
    IsGreatest (freeValues payoff sharpInit sharpTerm) 1 ∧
      IsGreatest (comonotoneValues payoff sharpInit sharpTerm) (7 / 8) := by
  refine ⟨fun w K hw => basket_call_optimum hw K sharpFree_isMartingaleLaw.real, two_kink_gap,
    ⟨⟨sharpFree, sharpFree_isMartingaleLaw.real, sharpFree_value.symm⟩, ?_⟩,
    ⟨⟨sharpUp, sharpUp_isMartingaleLaw.real, sharpUp_isComonotone, sharpUp_value.symm⟩, ?_⟩⟩
  · rintro v ⟨π, h, rfl⟩
    exact sharp_unrestricted_le (h.unit_of_marginals sharpInit_unit sharpTerm_unit)
  · rintro v ⟨π, h, hc, rfl⟩
    exact sharp_comonotone_le (h.unit_of_marginals sharpInit_unit sharpTerm_unit) hc

end

end MOTComonotone
