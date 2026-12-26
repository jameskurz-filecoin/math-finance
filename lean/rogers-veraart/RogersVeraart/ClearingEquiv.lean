module

public import RogersVeraart.Defs

/-!
# Clearing bailouts and the order linear programs

* `nonneg_of_super`: a summed-negative-part maximum principle for `b`-contractions.
* `res_nonneg`, `isUnit_res`: suffix resolvents exist and are nonnegative.
* `sStar_nonneg`, `short_sStar_bounds`: backward induction for the equality solution.
* `sStar_clearing`: the equality solution clears.
* `exists_order_of_clearing`: every clearing bailout satisfies the order LP of some order.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace RogersVeraart

/-! ### A maximum principle and resolvents -/

section Resolvent

variable {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {b : ℝ}

theorem nonneg_of_super (hR : ∀ i j, 0 ≤ R i j) (hc : ∀ j, ∑ i, R i j ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (u : Fin n → ℝ)
    (hu : ∀ j, 0 ≤ u j ∨ b * ∑ l, R j l * u l ≤ u j) : ∀ j, 0 ≤ u j := by
  set v : Fin n → ℝ := fun j => max (-u j) 0 with hv
  have hv0 : ∀ j, 0 ≤ v j := fun j => le_max_right _ _
  have hvR : ∀ j, 0 ≤ ∑ l, R j l * v l := fun j =>
    sum_nonneg fun l _ => mul_nonneg (hR j l) (hv0 l)
  have key : ∀ j, v j ≤ b * ∑ l, R j l * v l := by
    intro j
    have h1 : -(b * ∑ l, R j l * u l) ≤ b * ∑ l, R j l * v l := by
      rw [← mul_neg, ← sum_neg_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) hb0
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hR j l)
    refine max_le ?_ (mul_nonneg hb0 (hvR j))
    rcases hu j with h | h
    · linarith [mul_nonneg hb0 (hvR j)]
    · linarith
  have hsum : ∑ j, v j ≤ b * ∑ j, v j := by
    calc ∑ j, v j ≤ ∑ j, b * ∑ l, R j l * v l := sum_le_sum fun j _ => key j
      _ = b * ∑ l, (∑ j, R j l) * v l := by
          rw [← mul_sum, sum_comm]; simp only [sum_mul]
      _ ≤ b * ∑ l, v l := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) hb0
          exact mul_le_of_le_one_left (hv0 l) (hc l)
  have hS0 : 0 ≤ ∑ j, v j := sum_nonneg fun j _ => hv0 j
  have hS : ∑ j, v j = 0 := by nlinarith
  intro j
  have := (sum_eq_zero_iff_of_nonneg fun j _ => hv0 j).1 hS j (mem_univ j)
  have h2 : -u j ≤ v j := le_max_left _ _
  linarith

theorem one_sub_mulVec (x : Fin n → ℝ) (j : Fin n) :
    ((1 - b • R) *ᵥ x) j = x j - b * ∑ l, R j l * x l := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl

theorem isUnit_one_sub (hR : ∀ i j, 0 ≤ R i j) (hc : ∀ j, ∑ i, R i j ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) : IsUnit (1 - b • R) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h : ∀ j, x j - b * ∑ l, R j l * x l = y j - b * ∑ l, R j l * y l := fun j => by
    rw [← one_sub_mulVec, ← one_sub_mulVec]; exact congrFun hxy j
  have e : ∀ (p q : Fin n → ℝ) j, ∑ l, R j l * (p l - q l)
      = ∑ l, R j l * p l - ∑ l, R j l * q l := fun p q j => by
    simp [mul_sub, sum_sub_distrib]
  have h1 := nonneg_of_super hR hc hb0 hb1 (fun j => x j - y j)
    fun j => Or.inr (by rw [e, mul_sub]; linarith [h j])
  have h2 := nonneg_of_super hR hc hb0 hb1 (fun j => y j - x j)
    fun j => Or.inr (by rw [e, mul_sub]; linarith [h j])
  funext j
  linarith [h1 j, h2 j]

theorem inv_one_sub_nonneg (hR : ∀ i j, 0 ≤ R i j) (hc : ∀ j, ∑ i, R i j ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (i j : Fin n) : 0 ≤ (1 - b • R)⁻¹ i j := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_sub hR hc hb0 hb1)
  have hm := Matrix.mul_nonsing_inv _ hu
  refine nonneg_of_super hR hc hb0 hb1 (fun k => (1 - b • R)⁻¹ k j) (fun k => Or.inr ?_) i
  have h1 := one_sub_mulVec (R := R) (b := b) (fun k => (1 - b • R)⁻¹ k j) k
  have h2 : ((1 - b • R) *ᵥ fun k => (1 - b • R)⁻¹ k j) k = (1 : Matrix _ _ ℝ) k j :=
    congrFun (congrFun hm k) j
  have h3 : (0 : ℝ) ≤ (1 : Matrix (Fin n) (Fin n) ℝ) k j := by
    rw [Matrix.one_apply]; split_ifs <;> norm_num
  linarith

end Resolvent

namespace Network

variable {n : ℕ} (N : Network n) {a b : ℝ}

theorem Qres_nonneg (D : Finset (Fin n)) (i j : Fin n) : 0 ≤ N.Qres D i j := by
  unfold Qres; split_ifs
  exacts [N.Q_nonneg i j, le_rfl]

theorem Qres_col_le (D : Finset (Fin n)) (j : Fin n) : ∑ i, N.Qres D i j ≤ 1 := by
  refine (sum_le_sum fun i _ => ?_).trans (N.Q_col_le j)
  unfold Qres; split_ifs
  exacts [le_rfl, N.Q_nonneg i j]

/-- The suffix systems are invertible. -/
theorem isUnit_res (hb0 : 0 ≤ b) (hb1 : b < 1) (D : Finset (Fin n)) :
    IsUnit (1 - b • N.Qres D) :=
  isUnit_one_sub (N.Qres_nonneg D) (N.Qres_col_le D) hb0 hb1

/-- The suffix resolvents are nonnegative. -/
theorem res_nonneg (hb0 : 0 ≤ b) (hb1 : b < 1) (D : Finset (Fin n)) (i j : Fin n) :
    0 ≤ N.res b D i j :=
  inv_one_sub_nonneg (N.Qres_nonneg D) (N.Qres_col_le D) hb0 hb1 i j

theorem H_nonneg (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    0 ≤ N.H b σ i j := by
  unfold H; split_ifs
  · rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (N.Qres_nonneg _ i k) (N.res_nonneg hb0 hb1 _ k j)
  · exact le_rfl

/-- `H` is upper triangular in the order `σ`. -/
theorem H_eq_zero (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : σ j < σ i) :
    N.H b σ i j = 0 := by simp [H, not_le.2 hij]

theorem A_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    N.A a b σ i j = (if i = j then 1 else 0) + a * N.H b σ i j := by
  simp [A, Matrix.one_apply]

/-- `A` is invertible: it is triangular with diagonal at least one. -/
theorem isUnit_A (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    IsUnit (N.A a b σ) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hT : ((N.A a b σ).submatrix σ.symm σ.symm).BlockTriangular id := by
    intro i j hij
    have hij' : j < i := hij
    rw [Matrix.submatrix_apply, A_apply, H_eq_zero _ _ (by simpa using hij'),
      ite_eq_right (fun h => hij'.ne (σ.symm.injective h).symm)]
    simp
  rw [← Matrix.det_submatrix_equiv_self σ.symm, Matrix.det_of_isUpperTriangular hT]
  refine (prod_pos fun i _ => ?_).ne'.isUnit
  rw [Matrix.submatrix_apply, A_apply, ite_eq_left rfl]
  linarith [mul_nonneg ha (N.H_nonneg hb0 hb1 σ (σ.symm i) (σ.symm i))]

/-! ### Hypothetical suffix shortfalls -/

/-- The shortfall vector when all banks in `D` default and all others pay in full. -/
noncomputable def short (a b : ℝ) (D : Finset (Fin n)) (s : Fin n → ℝ) : Fin n → ℝ :=
  N.res b D *ᵥ fun j => if j ∈ D then (1 - b) * N.O j - a * s j else 0

theorem short_eq (hb0 : 0 ≤ b) (hb1 : b < 1) (D : Finset (Fin n)) (s : Fin n → ℝ) (j : Fin n) :
    N.short a b D s j = (if j ∈ D then (1 - b) * N.O j - a * s j else 0)
      + b * ∑ l, N.Qres D j l * N.short a b D s l := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (N.isUnit_res hb0 hb1 D)
  have h1 : (1 - b • N.Qres D) *ᵥ N.short a b D s
      = fun j => if j ∈ D then (1 - b) * N.O j - a * s j else 0 := by
    rw [short, res, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h2 := congrFun h1 j
  rw [one_sub_mulVec] at h2
  linarith

theorem short_off (hb0 : 0 ≤ b) (hb1 : b < 1) {D : Finset (Fin n)} (s : Fin n → ℝ) {j : Fin n}
    (hj : j ∉ D) : N.short a b D s j = 0 := by
  rw [N.short_eq hb0 hb1]; simp [Qres, hj]

theorem Qres_sum {D : Finset (Fin n)} {x : Fin n → ℝ} (hx : ∀ j, j ∉ D → x j = 0) {i : Fin n}
    (hi : i ∈ D) : ∑ l, N.Qres D i l * x l = N.inflow x i := by
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ D
  · simp [Qres, hi, hl]
  · simp [hx l hl]

theorem short_on (hb0 : 0 ≤ b) (hb1 : b < 1) {D : Finset (Fin n)} (s : Fin n → ℝ) {j : Fin n}
    (hj : j ∈ D) : N.short a b D s j = (1 - b) * N.O j - a * s j
      + b * N.inflow (N.short a b D s) j := by
  have := N.short_eq (a := a) hb0 hb1 D s j
  rwa [N.Qres_sum (fun j hj => N.short_off hb0 hb1 s hj) hj, ite_eq_left hj] at this

/-- The solvency test at `i` against the suffix `D_i` is the LP row of `i`. -/
theorem inflow_short (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
    (i : Fin n) : N.inflow (N.short a b (suffix σ i) s) i = N.h b σ i - a * (N.H b σ *ᵥ s) i := by
  have hi : i ∈ suffix σ i := by simp [suffix]
  rw [← N.Qres_sum (fun j hj => N.short_off hb0 hb1 s hj) hi]
  have h1 : ∑ l, N.Qres (suffix σ i) i l * N.short a b (suffix σ i) s l
      = ((N.Qres (suffix σ i) * N.res b (suffix σ i)) *ᵥ
          fun j => if j ∈ suffix σ i then (1 - b) * N.O j - a * s j else 0) i := by
    rw [← Matrix.mulVec_mulVec]; rfl
  rw [h1]
  simp only [h, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : σ i ≤ σ j
  · simp only [H, suffix, mem_filter, mem_univ, true_and, hj, ite_true]; ring
  · simp [H, suffix, hj]

theorem A_mulVec (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) (i : Fin n) :
    (N.A a b σ *ᵥ s) i = s i + a * (N.H b σ *ᵥ s) i := by
  simp [A, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- LP feasibility at row `i` is the solvency test of bank `i`. -/
theorem row_iff (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) (i : Fin n) :
    N.h b σ i ≤ (N.A a b σ *ᵥ s) i ↔ N.inflow (N.short a b (suffix σ i) s) i ≤ s i := by
  rw [N.inflow_short hb0 hb1, A_mulVec]
  constructor <;> intro h <;> linarith

theorem A_sStar (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    N.A a b σ *ᵥ N.sStar a b σ = N.h b σ := by
  rw [sStar, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 (N.isUnit_A ha hb0 hb1 σ)), Matrix.one_mulVec]

theorem sStar_eq (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    N.sStar a b σ i = N.inflow (N.short a b (suffix σ i) (N.sStar a b σ)) i := by
  have h1 := congrFun (N.A_sStar ha hb0 hb1 σ) i
  rw [A_mulVec] at h1
  rw [N.inflow_short hb0 hb1]; linarith

/-! ### Backward induction -/

/-- One backward step: adding bank `i` to a suffix `D'` with shortfalls in `[0, O]`, at equality in
the solvency test of `i`, keeps the shortfalls in `[0, O]` and the injection nonnegative. -/
theorem backward_step (hb0 : 0 ≤ b) (hb1 : b < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {D D' : Finset (Fin n)} {i : Fin n} (hi : i ∉ D') (hD : ∀ j, j ∈ D ↔ j = i ∨ j ∈ D')
    {s : Fin n → ℝ} (hs' : ∀ j ∈ D', 0 ≤ s j)
    (hx' : ∀ j, 0 ≤ N.short a b D' s j ∧ N.short a b D' s j ≤ N.O j)
    (hsi : s i = N.inflow (N.short a b D s) i) :
    0 ≤ s i ∧ ∀ j, 0 ≤ N.short a b D s j ∧ N.short a b D s j ≤ N.O j := by
  classical
  set x := N.short a b D s with hxdef
  set x' := N.short a b D' s with hx'def
  have hiD : i ∈ D := (hD i).2 (Or.inl rfl)
  -- response of the later shortfalls to a unit shortfall of `i`
  obtain ⟨z, hzi, hzon, hzoff⟩ : ∃ z : Fin n → ℝ, z i = 1 ∧
      (∀ j ∈ D', z j = b * N.inflow z j) ∧ ∀ j, j ≠ i → j ∉ D' → z j = 0 := by
    set g : Fin n → ℝ := fun j => if j ∈ D' then b * N.Q j i else 0
    set y := N.res b D' *ᵥ g with hy
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 (N.isUnit_res hb0 hb1 D')
    have h1 : (1 - b • N.Qres D') *ᵥ y = g := by
      rw [hy, res, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    have h2 : ∀ j, y j = g j + b * ∑ l, N.Qres D' j l * y l := fun j => by
      have := congrFun h1 j
      rw [one_sub_mulVec] at this; linarith
    have hyoff : ∀ j, j ∉ D' → y j = 0 := fun j hj => by rw [h2]; simp [g, Qres, hj]
    refine ⟨fun j => (if j = i then 1 else 0) + y j, by simp [hyoff i hi], fun j hj => ?_,
      fun j hj hj' => by simp [hj, hyoff j hj']⟩
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    have h3 := h2 j
    rw [N.Qres_sum hyoff hj] at h3
    have h4 : N.inflow (fun l => if l = i then (1 : ℝ) else 0) j = N.Q j i := by simp [inflow]
    simp only [ite_eq_right hji]
    rw [N.inflow_add, h4, zero_add, h3]
    simp only [g, ite_eq_left hj]; ring
  have hz0 : ∀ j, 0 ≤ z j := nonneg_of_super N.Q_nonneg N.Q_col_le hb0 hb1 z fun j => by
    by_cases hj : j ∈ D'
    · exact Or.inr (hzon j hj).ge
    · by_cases hji : j = i
      · left; rw [hji, hzi]; exact zero_le_one
      · left; rw [hzoff j hji hj]
  have hx'off : ∀ j, j ∉ D' → x' j = 0 := fun j hj => N.short_off hb0 hb1 s hj
  have hx'on : ∀ j ∈ D', x' j = (1 - b) * N.O j - a * s j + b * N.inflow x' j :=
    fun j hj => N.short_on hb0 hb1 s hj
  have hxoff : ∀ j, j ∉ D → x j = 0 := fun j hj => N.short_off hb0 hb1 s hj
  have hxon : ∀ j ∈ D, x j = (1 - b) * N.O j - a * s j + b * N.inflow x j :=
    fun j hj => N.short_on hb0 hb1 s hj
  -- decomposition `x = x' + x i • z`
  have hdec : ∀ j, x j = x' j + x i * z j := by
    have hE : ∀ j, (x j - (x' j + x i * z j) = 0) ∨
        x j - (x' j + x i * z j) = b * N.inflow (fun l => x l - (x' l + x i * z l)) j := by
      intro j
      by_cases hj : j ∈ D'
      · right
        rw [N.inflow_sub, N.inflow_add, N.inflow_smul, hxon j ((hD j).2 (Or.inr hj)),
          hx'on j hj, hzon j hj]
        ring
      · left
        by_cases hji : j = i
        · subst hji; rw [hzi, hx'off _ hj]; ring
        · rw [hxoff j (fun h => ((hD j).1 h).elim hji hj), hx'off j hj, hzoff j hji hj]; ring
    have h1 := nonneg_of_super N.Q_nonneg N.Q_col_le hb0 hb1
      (fun j => x j - (x' j + x i * z j))
      fun j => (hE j).elim (fun h => Or.inl h.ge) (fun h => Or.inr h.ge)
    have h2 := nonneg_of_super N.Q_nonneg N.Q_col_le hb0 hb1
      (fun j => (x' j + x i * z j) - x j) fun j => by
        rcases hE j with h | h
        · left; linarith
        · right
          have := N.inflow_sub (fun l => x' l + x i * z l) x j
          have h' := N.inflow_sub x (fun l => x' l + x i * z l) j
          change b * N.inflow (fun l => x' l + x i * z l - x l) j ≤ _
          rw [this]; rw [h'] at h; linarith
    intro j; linarith [h1 j, h2 j]
  -- even with zero payment of `i` the later payments are nonnegative
  have hstar : ∀ j, x' j + N.O i * z j ≤ N.O j := by
    have := nonneg_of_super N.Q_nonneg N.Q_col_le hb0 hb1
      (fun j => N.O j - (x' j + N.O i * z j)) fun j => by
        by_cases hj : j ∈ D'
        · right
          change b * N.inflow (fun l => N.O l - (x' l + N.O i * z l)) j ≤ _
          rw [N.inflow_sub, N.inflow_add, N.inflow_smul, N.inflow_O, hx'on j hj, hzon j hj]
          nlinarith [mul_nonneg ha0 (hs' j hj)]
        · left
          by_cases hji : j = i
          · subst hji; rw [hzi, hx'off _ hj]; simp
          · rw [hx'off j hj, hzoff j hji hj]; simpa using N.O_nonneg j
    intro j; linarith [this j]
  set α := N.inflow x' i with hα
  set γ := N.inflow z i with hγ
  have hα0 : 0 ≤ α := N.inflow_nonneg (fun j => (hx' j).1) i
  have hγ0 : 0 ≤ γ := N.inflow_nonneg hz0 i
  have hαγ : α + N.O i * γ ≤ N.O i := by
    have := N.inflow_mono hstar i
    rwa [N.inflow_add, N.inflow_smul, N.inflow_O] at this
  -- mass balance: `γ ≤ 1`
  have hγ1 : γ ≤ 1 := by
    have h1 : ∑ j, N.inflow z j ≤ ∑ j, z j := by
      simp only [inflow]
      rw [sum_comm]
      refine sum_le_sum fun l _ => ?_
      rw [← sum_mul]; exact mul_le_of_le_one_left (hz0 l) (N.Q_col_le l)
    have h2 : ∀ j, z j + (if j = i then γ else 0) ≤ N.inflow z j + if j = i then 1 else 0 := by
      intro j
      have h0 := N.inflow_nonneg hz0 j
      by_cases hji : j = i
      · subst hji; simp [hzi, add_comm, ← hγ]
      · simp only [ite_eq_right hji, add_zero]
        by_cases hj : j ∈ D'
        · rw [hzon j hj]; nlinarith
        · rw [hzoff j hji hj]; exact h0
    have h3 := sum_le_sum fun j (_ : j ∈ univ) => h2 j
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h3
    linarith
  have hQx : N.inflow x i = α + x i * γ := by
    have : N.inflow x i = N.inflow (fun j => x' j + x i * z j) i := by
      congr 1; funext j; exact hdec j
    rw [this, N.inflow_add, N.inflow_smul]
  have hxi : x i = (1 - b) * N.O i + (b - a) * (α + x i * γ) := by
    have := hxon i hiD
    rw [hsi, hQx] at this
    linarith
  have hO := N.O_nonneg i
  have hden : 0 < 1 - (b - a) * γ := by
    rcases le_total a b with h | h
    · nlinarith
    · nlinarith
  have hxi' : x i * (1 - (b - a) * γ) = (1 - b) * N.O i + (b - a) * α := by linarith
  have hOγ : 0 ≤ N.O i * γ := mul_nonneg hO hγ0
  have hαO : α ≤ N.O i := by linarith
  have hx0 : 0 ≤ x i := by
    refine nonneg_of_mul_nonneg_left ?_ hden
    rw [hxi']
    rcases le_total a b with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h) hα0, mul_nonneg (sub_nonneg.2 hb1.le) hO]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hαO), mul_nonneg (sub_nonneg.2 ha1) hO]
  have hx1 : x i ≤ N.O i := by
    refine le_of_mul_le_mul_right ?_ hden
    rw [hxi']
    rcases le_total a b with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hαγ), mul_nonneg ha0 hO]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg hα0 hOγ), mul_nonneg hb0 hO]
  refine ⟨?_, fun j => ⟨?_, ?_⟩⟩
  · rw [hsi, hQx]; positivity
  · rw [hdec j]; exact add_nonneg (hx' j).1 (mul_nonneg hx0 (hz0 j))
  · rw [hdec j]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hx1 (hz0 j)) _).trans (hstar j)

/-- The set of banks at positions `≥ k`. -/
def tail (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) := univ.filter fun j => k ≤ (σ j : ℕ)

theorem tail_eq_suffix (σ : Equiv.Perm (Fin n)) (i : Fin n) : tail σ (σ i) = suffix σ i := by
  ext j; simp [tail, suffix]

theorem sStar_backward (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (m k : ℕ) (hk : n ≤ k + m) :
    (∀ j ∈ tail σ k, 0 ≤ N.sStar a b σ j) ∧
    ∀ j, 0 ≤ N.short a b (tail σ k) (N.sStar a b σ) j ∧
      N.short a b (tail σ k) (N.sStar a b σ) j ≤ N.O j := by
  induction m generalizing k with
  | zero =>
    have hE : ∀ j, j ∉ tail σ k := fun j => by
      simp only [tail, mem_filter, mem_univ, true_and]; have := (σ j).isLt; omega
    refine ⟨fun j hj => absurd hj (hE j), fun j => ?_⟩
    rw [N.short_off hb0 hb1 _ (hE j)]; exact ⟨le_rfl, N.O_nonneg j⟩
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (k + 1) (by omega)
    by_cases hkn : k < n
    · set i := σ.symm ⟨k, hkn⟩ with hidef
      have hσi : (σ i : ℕ) = k := by simp [hidef]
      have hD : ∀ j, j ∈ tail σ k ↔ j = i ∨ j ∈ tail σ (k + 1) := by
        intro j
        have : j = i ↔ (σ j : ℕ) = k := by
          rw [← hσi, ← Fin.ext_iff, σ.injective.eq_iff]
        rw [this]; simp only [tail, mem_filter, mem_univ, true_and]; omega
      have hi : i ∉ tail σ (k + 1) := by simp [tail, hσi]
      have hst := N.sStar_eq ha0 hb0 hb1 σ i
      rw [← tail_eq_suffix, hσi] at hst
      obtain ⟨h1, h2⟩ := N.backward_step hb0 hb1 ha0 ha1 hi hD ih1 ih2 hst
      exact ⟨fun j hj => ((hD j).1 hj).elim (fun h => h ▸ h1) (ih1 j), h2⟩
    · have hE : tail σ k = tail σ (k + 1) := by
        ext j; simp only [tail, mem_filter, mem_univ, true_and]; have := (σ j).isLt; omega
      rw [hE]; exact ⟨ih1, ih2⟩

/-- The equality solution is nonnegative. -/
theorem sStar_nonneg (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : 0 ≤ N.sStar a b σ i :=
  (N.sStar_backward ha0 ha1 hb0 hb1 σ n 0 (by omega)).1 i (by simp [tail])

/-- Suffix shortfalls lie in `[0, O]`; equivalently, the hypothetical suffix payments
`O - short` lie in `[0, O]`. -/
theorem short_sStar_bounds (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    0 ≤ N.short a b (suffix σ i) (N.sStar a b σ) j ∧
      N.short a b (suffix σ i) (N.sStar a b σ) j ≤ N.O j := by
  rw [← tail_eq_suffix]
  exact (N.sStar_backward ha0 ha1 hb0 hb1 σ n _ (by omega)).2 j

/-- **The equality solution clears**: every fixed point in the payment box is full. -/
theorem sStar_clearing (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) : N.IsClearing a b (N.sStar a b σ) := by
  intro p _ hp1 hfix
  set s := N.sStar a b σ
  have hcase : ∀ j, p j = N.O j ∨ p j = a * s j + b * N.inflow p j := fun j => by
    have := congrFun hfix j
    unfold Phi at this
    split_ifs at this
    exacts [Or.inl this.symm, Or.inr this.symm]
  have key : ∀ k : ℕ, ∀ i, (σ i : ℕ) = k → p i = N.O i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      set x := N.short a b (suffix σ i) s with hx
      have hb := N.short_sStar_bounds ha0 ha1 hb0 hb1 σ i
      have hu : ∀ j, 0 ≤ p j - (N.O j - x j) :=
        nonneg_of_super N.Q_nonneg N.Q_col_le hb0 hb1 _ fun j => by
          by_cases hj : j ∈ suffix σ i
          · rcases hcase j with h | h
            · left; rw [h]; linarith [(hb j).1]
            · right
              change b * N.inflow (fun l => p l - (N.O l - x l)) j ≤ _
              rw [N.inflow_sub, N.inflow_sub, N.inflow_O]
              have := N.short_on (a := a) hb0 hb1 s hj
              rw [← hx] at this
              linarith
          · left
            have hlt : (σ j : ℕ) < k := by
              rw [← hik]; simpa [suffix] using hj
            rw [ih _ hlt j rfl, hx, N.short_off hb0 hb1 s hj]; simp
      have h1 : N.O i - N.inflow x i ≤ N.inflow p i := by
        have := N.inflow_mono (p := fun j => N.O j - x j) (q := p)
          (fun j => by linarith [hu j]) i
        rwa [N.inflow_sub, N.inflow_O] at this
      have h2 := N.sStar_eq ha0 hb0 hb1 σ i
      have h3 := congrFun hfix i
      unfold Phi at h3
      rw [ite_eq_left (by linarith)] at h3
      exact h3.symm
  funext i; exact key _ i rfl

/-! ### Knaster–Tarski and the converse -/

theorem Phi_mono (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {s p q : Fin n → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hp : ∀ i, 0 ≤ p i) (hpq : ∀ i, p i ≤ q i) (i : Fin n) :
    N.Phi a b s p i ≤ N.Phi a b s q i := by
  have h1 := N.inflow_mono hpq i
  have h0 := N.inflow_nonneg hp i
  unfold Phi
  split_ifs with h2 h3 h3
  · exact le_rfl
  · linarith
  · nlinarith [hs i]
  · nlinarith

theorem Phi_nonneg (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) {s p : Fin n → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hp : ∀ i, 0 ≤ p i) (i : Fin n) : 0 ≤ N.Phi a b s p i := by
  unfold Phi; split_ifs
  exacts [N.O_nonneg i, add_nonneg (mul_nonneg ha0 (hs i)) (mul_nonneg hb0 (N.inflow_nonneg hp i))]

/-- Knaster–Tarski below a super-solution: there is a least fixed point in `[0, v]`. -/
theorem exists_least_fixed_below (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {s v : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (hv : 0 ≤ v) (hPv : N.Phi a b s v ≤ v) :
    ∃ p, IsLeast {p : Fin n → ℝ | 0 ≤ p ∧ p ≤ v ∧ N.Phi a b s p = p} p := by
  have : Fact ((0 : Fin n → ℝ) ≤ v) := ⟨hv⟩
  let F : Set.Icc (0 : Fin n → ℝ) v →o Set.Icc (0 : Fin n → ℝ) v :=
    { toFun := fun p => ⟨N.Phi a b s p.1, fun i => N.Phi_nonneg ha0 hb0 hs p.2.1 i,
        fun i => (N.Phi_mono ha1 hb0 hb1 hs p.2.1 p.2.2 i).trans (hPv i)⟩
      monotone' := fun p q hpq i => N.Phi_mono ha1 hb0 hb1 hs p.2.1 hpq i }
  refine ⟨(OrderHom.lfp F).1, ⟨(OrderHom.lfp F).2.1, (OrderHom.lfp F).2.2,
    congrArg Subtype.val (OrderHom.map_lfp F)⟩, ?_⟩
  rintro q ⟨hq0, hqv, hq⟩
  exact OrderHom.lfp_le_fixed F (a := ⟨q, hq0, hqv⟩) (Subtype.ext hq)

/-- The least fixed point in the payment box exists. -/
theorem exists_least_fixed (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) :
    ∃ p, IsLeast {p : Fin n → ℝ | 0 ≤ p ∧ p ≤ N.O ∧ N.Phi a b s p = p} p :=
  N.exists_least_fixed_below ha0 ha1 hb0 hb1 hs N.O_nonneg (N.Phi_O hs).le

/-- `s` clears iff the least fixed point is full payment. -/
theorem isClearing_iff_isLeast {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) :
    N.IsClearing a b s ↔
      IsLeast {p : Fin n → ℝ | 0 ≤ p ∧ p ≤ N.O ∧ N.Phi a b s p = p} N.O := by
  constructor
  · intro h
    exact ⟨⟨N.O_nonneg, le_rfl, N.Phi_O hs⟩, fun p hp => (h p hp.1 hp.2.1 hp.2.2).ge⟩
  · intro h p h0 h1 hf
    exact le_antisymm h1 (h.2 ⟨h0, h1, hf⟩)

/-- If `s` clears, then in every nonempty set `D` some bank passes the solvency test against the
all-default system on `D`. -/
theorem exists_test (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (hc : N.IsClearing a b s) (D : Finset (Fin n))
    (hD : D.Nonempty) : ∃ i ∈ D, N.inflow (N.short a b D s) i ≤ s i := by
  by_contra hcon
  push Not at hcon
  set x := N.short a b D s with hx
  set p : Fin n → ℝ := fun j => N.O j - x j with hp
  have hon : ∀ j ∈ D, p j = a * s j + b * N.inflow p j := fun j hj => by
    have := N.short_on (a := a) hb0 hb1 s hj
    rw [← hx] at this
    rw [hp, N.inflow_sub, N.inflow_O]; linarith
  have hoff : ∀ j, j ∉ D → p j = N.O j := fun j hj => by
    simp [hp, hx, N.short_off hb0 hb1 s hj]
  have hp0 : ∀ j, 0 ≤ p j := nonneg_of_super N.Q_nonneg N.Q_col_le hb0 hb1 p fun j => by
    by_cases hj : j ∈ D
    · right
      change b * N.inflow p j ≤ p j
      rw [hon j hj]; linarith [mul_nonneg ha0 (hs j)]
    · left; rw [hoff j hj]; exact N.O_nonneg j
  have hfail : ∀ j ∈ D, s j + N.inflow p j < N.O j := fun j hj => by
    rw [hp, N.inflow_sub, N.inflow_O]; linarith [hcon j hj]
  have hlt : ∀ j ∈ D, p j < N.O j := fun j hj => by
    have h1 := hfail j hj
    have h2 := N.inflow_nonneg hp0 j
    rw [hon j hj]; nlinarith [hs j]
  have hle : ∀ j, p j ≤ N.O j := fun j => by
    by_cases hj : j ∈ D
    exacts [(hlt j hj).le, (hoff j hj).le]
  have hPhi : N.Phi a b s p ≤ p := fun j => by
    by_cases hj : j ∈ D
    · unfold Phi; rw [ite_eq_right (not_le.2 (hfail j hj))]; exact (hon j hj).ge
    · rw [hoff j hj]
      calc N.Phi a b s p j ≤ N.Phi a b s N.O j := N.Phi_mono ha1 hb0 hb1.le hs hp0 hle j
        _ = N.O j := congrFun (N.Phi_O hs) j
  obtain ⟨q, ⟨hq0, hqp, hqf⟩, -⟩ := N.exists_least_fixed_below ha0 ha1 hb0 hb1.le hs hp0 hPhi
  have hqO := hc q hq0 (fun j => (hqp j).trans (hle j)) hqf
  obtain ⟨j, hj⟩ := hD
  have := hqp j
  rw [hqO] at this
  exact absurd this (not_le.2 (hlt j hj))

/-- **Converse**: every nonnegative clearing bailout is feasible for the LP of some order. -/
theorem exists_order_of_clearing (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (hc : N.IsClearing a b s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, N.h b σ i ≤ (N.A a b σ *ᵥ s) i := by
  classical
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; have := N.total_pos; simp at this
    · exact h
  have hex : ∀ D : Finset (Fin n), ∃ i, D.Nonempty → i ∈ D ∧ N.inflow (N.short a b D s) i ≤ s i := by
    intro D
    by_cases hD : D.Nonempty
    · obtain ⟨i, hi⟩ := N.exists_test ha0 ha1 hb0 hb1 hs hc D hD
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, hn⟩, fun h => absurd h hD⟩
  choose nxt hnxt using hex
  -- remaining banks after `k` tests
  let D : ℕ → Finset (Fin n) := fun k => Nat.rec univ (fun _ D => D.erase (nxt D)) k
  have hDs : ∀ k, D (k + 1) = (D k).erase (nxt (D k)) := fun k => rfl
  have hcard : ∀ k, k ≤ n → (D k).card = n - k := by
    intro k
    induction k with
    | zero => intro _; simp [D]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hne : (D k).Nonempty := card_pos.1 (by omega)
      rw [hDs, card_erase_of_mem (hnxt _ hne).1, h1]; omega
  have hne : ∀ k : Fin n, (D k).Nonempty := fun k => card_pos.1 (by
    rw [hcard k k.isLt.le]; omega)
  have hanti : ∀ k l, k ≤ l → D l ⊆ D k := by
    intro k l hkl
    induction hkl with
    | refl => exact Subset.rfl
    | step _ ih => exact (erase_subset _ _).trans ih
  have hgone : ∀ k l, k < l → nxt (D k) ∉ D l := fun k l hkl hmem => by
    have := hanti (k + 1) l hkl hmem
    rw [hDs] at this; exact notMem_erase _ _ this
  let e : Fin n → Fin n := fun k => nxt (D k)
  have hinj : Function.Injective e := by
    intro k l hkl
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · exact hgone k l h (by have := (hnxt _ (hne l)).1; rwa [show nxt (D k) = nxt (D l) from hkl])
    · exact hgone l k h (by have := (hnxt _ (hne k)).1; rwa [show nxt (D l) = nxt (D k) from hkl.symm])
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj)
  have hπ : ∀ k, π k = nxt (D k) := fun k => rfl
  refine ⟨π.symm, fun i => ?_⟩
  rw [N.row_iff hb0 hb1]
  obtain ⟨k, rfl⟩ := π.surjective i
  have hsuf : suffix π.symm (π k) = D k := by
    symm
    refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨l, rfl⟩ := π.surjective j
      simp only [suffix, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      by_contra hlt
      exact hgone l k (not_le.1 hlt) (hπ l ▸ hj)
    · rw [hcard k k.isLt.le]
      have : suffix π.symm (π k) = (univ.filter fun l => k ≤ l).map π.toEmbedding := by
        ext j; obtain ⟨l, rfl⟩ := π.surjective j; simp [suffix]
      rw [this, card_map]
      have : (univ.filter fun l => k ≤ l) = Finset.Ici k := by ext; simp
      rw [this, Fin.card_Ici]
  rw [hsuf, hπ]
  exact (hnxt _ (hne k)).2

end Network

end RogersVeraart
