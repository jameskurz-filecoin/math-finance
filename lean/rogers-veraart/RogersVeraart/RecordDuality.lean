module

public import RogersVeraart.RecordScore

/-!
# Record duality and the reverse-pair inequality

* `H_transpose_eq`: `Hᵀ = K (I - b K)⁻¹` with `K` the first-record kernel.
* `dualF_eq`, `dualY_eq`: `f = (I + a Hᵀ)⁻¹ Hᵀ 1`, `y = 1 - a f`, `Aᵀ y = 1`, `Hᵀ y = f`.
* `isLeast_orderCost`: the equality solution is an LP optimum.
* `tendsto_pathE_score`: `B_σ / W = (1 - b) * lim_T E_T[score]` over finite stationary paths.
* `reverse_pair_le`: `B_σ + B_σrev ≤ W (1 - b²) / (1 - b² + a b)`.
* `exists_clearing_bailout_le`: some clearing bailout costs at most `cConst a b * W`.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped BigOperators

namespace RogersVeraart

namespace Network

variable {n : ℕ} (N : Network n) {a b : ℝ}

/-! ### Finite stationary path sums -/

/-- Stationary weight of a finite path. -/
noncomputable def pathWeight {T : ℕ} (w : Fin (T + 1) → Fin n) : ℝ :=
  N.mu (w 0) * ∏ t : Fin T, N.P (w t.castSucc) (w t.succ)

/-- Expectation over stationary paths with `T` steps. -/
noncomputable def pathE (T : ℕ) (F : (Fin (T + 1) → Fin n) → ℝ) : ℝ :=
  ∑ w : Fin (T + 1) → Fin n, N.pathWeight w * F w

/-- Expected `T`-step score from state `x` with running minimum `m`. -/
noncomputable def val (a b : ℝ) (σ : Equiv.Perm (Fin n)) : ℕ → Fin n → Fin n → ℝ
  | 0, _, _ => 0
  | T + 1, m, x => ∑ y, N.P x y *
      (if σ y ≤ σ m then 1 + (b - a) * val a b σ T y y else b * val a b σ T m y)

theorem sum_cons {T : ℕ} (F : (Fin (T + 1) → Fin n) → ℝ) :
    ∑ w : Fin (T + 1) → Fin n, F w = ∑ x, ∑ v : Fin T → Fin n, F (Fin.cons x v) := by
  rw [← (Fin.consEquiv fun _ : Fin (T + 1) => Fin n).sum_comp, Fintype.sum_prod_type]
  rfl

theorem chain_cons {T : ℕ} (x y : Fin n) (v : Fin T → Fin n) :
    ∏ t : Fin (T + 1), N.P ((Fin.cons x (Fin.cons y v : Fin (T + 1) → Fin n) :
        Fin (T + 2) → Fin n) t.castSucc) ((Fin.cons y v : Fin (T + 1) → Fin n) t)
      = N.P x y * ∏ t : Fin T, N.P ((Fin.cons y v : Fin (T + 1) → Fin n) t.castSucc) (v t) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ]

theorem P_eq_zero_of_inactive {y : Fin n} (hy : N.O y = 0) (x : Fin n) : N.P x y = 0 := by
  have h1 : N.L x y ≤ 0 := by
    rw [← hy, N.O_eq_in y]
    exact single_le_sum (f := fun x => N.L x y) (fun x _ => N.nonneg x y) (mem_univ x)
  simp [P, le_antisymm h1 (N.nonneg x y)]

theorem sum_chain_one (T : ℕ) (x : Fin n) (hx : N.O x ≠ 0) :
    ∑ v : Fin T → Fin n, ∏ t : Fin T,
        N.P ((Fin.cons x v : Fin (T + 1) → Fin n) t.castSucc) (v t) = 1 := by
  induction T generalizing x with
  | zero => simp
  | succ T ih =>
    rw [sum_cons, ← N.P_row_of_pos hx]
    refine sum_congr rfl fun y _ => ?_
    simp only [chain_cons, ← mul_sum]
    by_cases hy : N.O y = 0
    · simp [N.P_eq_zero_of_inactive hy]
    · rw [ih y hy, mul_one]

theorem sum_chain_recScore (a b : ℝ) (σ : Equiv.Perm (Fin n)) (T : ℕ) (m x : Fin n) :
    ∑ v : Fin T → Fin n, (∏ t : Fin T,
        N.P ((Fin.cons x v : Fin (T + 1) → Fin n) t.castSucc) (v t))
          * recScore a b σ m (List.ofFn v) = N.val a b σ T m x := by
  induction T generalizing m x with
  | zero => simp [recScore, val]
  | succ T ih =>
    rw [sum_cons, val]
    refine sum_congr rfl fun y _ => ?_
    simp only [chain_cons, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, recScore, mul_assoc,
      ← mul_sum]
    by_cases hy : N.O y = 0
    · simp [N.P_eq_zero_of_inactive hy]
    · congr 1
      split_ifs with hm
      · rw [← ih y y, mul_sum]
        conv_rhs => rw [← N.sum_chain_one T y hy]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun v _ => by ring
      · rw [← ih m y, mul_sum]
        exact sum_congr rfl fun v _ => by ring

theorem pathWeight_cons {T : ℕ} (x : Fin n) (v : Fin T → Fin n) :
    N.pathWeight (Fin.cons x v : Fin (T + 1) → Fin n) = N.mu x * ∏ t : Fin T,
      N.P ((Fin.cons x v : Fin (T + 1) → Fin n) t.castSucc) (v t) := by
  simp [pathWeight]

theorem pathWeight_nonneg {T : ℕ} (w : Fin (T + 1) → Fin n) : 0 ≤ N.pathWeight w :=
  mul_nonneg (N.mu_nonneg _) (prod_nonneg fun _ _ => N.P_nonneg _ _)

/-- Finite stationary paths carry total mass one. -/
theorem pathE_one (T : ℕ) : N.pathE T (fun _ => 1) = 1 := by
  simp only [pathE, mul_one]
  rw [sum_cons, ← N.mu_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [pathWeight_cons, ← mul_sum]
  by_cases hx : N.O x = 0
  · simp [mu, hx]
  · rw [N.sum_chain_one T x hx, mul_one]

/-- Shift invariance of the stationary path measure: `X₁` has the law of `X₀`. -/
theorem pathE_shift (T : ℕ) (F : (Fin (T + 1) → Fin n) → ℝ) :
    N.pathE (T + 1) (fun w => F (Fin.tail w)) = N.pathE T F := by
  simp only [pathE]
  rw [sum_cons]
  simp only [Fin.tail_cons, pathWeight_cons]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_mul]
  congr 1
  rw [← Fin.cons_self_tail w]
  simp only [chain_cons, ← mul_assoc, ← sum_mul, N.mu_stationary, pathWeight_cons]

/-- The expected finite-horizon score of a stationary path. -/
theorem pathE_score (a b : ℝ) (σ : Equiv.Perm (Fin n)) (T : ℕ) :
    N.pathE T (score a b σ) = ∑ x, N.mu x * N.val a b σ T x x := by
  rw [pathE, sum_cons]
  refine sum_congr rfl fun x _ => ?_
  rw [← N.sum_chain_recScore, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [pathWeight_cons, score_eq_recScore]
  simp only [Fin.cons_zero, Fin.cons_succ]; ring

/-! ### The dual certificate -/

/-- The dual vector `y = (Aᵀ)⁻¹ 1`. -/
noncomputable def dualY (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  (N.A a b σ)ᵀ⁻¹ *ᵥ fun _ => 1

/-- The record functional `f = Hᵀ y`. -/
noncomputable def dualF (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  (N.H b σ)ᵀ *ᵥ N.dualY a b σ

theorem At_dualY (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    (N.A a b σ)ᵀ *ᵥ N.dualY a b σ = fun _ => 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (N.isUnit_A ha hb0 hb1 σ)
  rw [dualY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (by rwa [Matrix.det_transpose]),
    Matrix.one_mulVec]

/-- `y = 1 - a f`. -/
theorem dualY_eq (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    N.dualY a b σ i = 1 - a * N.dualF a b σ i := by
  have h1 := congrFun (N.At_dualY ha hb0 hb1 σ) i
  have h2 : (N.A a b σ)ᵀ = 1 + a • (N.H b σ)ᵀ := by simp [A]
  rw [h2, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  rw [dualF]; linarith

/-- `f = (I + a Hᵀ)⁻¹ Hᵀ 1`. -/
theorem dualF_eq (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    N.dualF a b σ = (1 + a • (N.H b σ)ᵀ)⁻¹ *ᵥ ((N.H b σ)ᵀ *ᵥ fun _ => 1) := by
  have h2 : (N.A a b σ)ᵀ = 1 + a • (N.H b σ)ᵀ := by simp [A]
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (N.isUnit_A ha hb0 hb1 σ)
  rw [← Matrix.det_transpose, h2] at hu
  have h3 : (1 + a • (N.H b σ)ᵀ) *ᵥ N.dualF a b σ = (N.H b σ)ᵀ *ᵥ fun _ => 1 := by
    have h4 : (fun _ => (1 : ℝ)) = N.dualY a b σ + a • N.dualF a b σ := by
      funext i; simp [N.dualY_eq ha hb0 hb1]
    rw [h4, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, ← dualF]
  rw [← h3, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-- Discounted weight of paths `x → i` staying weakly above `i` after leaving `x`. -/
noncomputable def descent (b : ℝ) (σ : Equiv.Perm (Fin n)) (i x : Fin n) : ℝ :=
  N.P x i + b * ∑ y, N.P x y * N.H b σ i y

theorem H_eq_descent (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) {i x : Fin n}
    (hix : σ i ≤ σ x) : N.H b σ i x = N.descent b σ i x := by
  set M := N.Qres (suffix σ i) with hM
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (N.isUnit_res hb0 hb1 (suffix σ i))
  have h1 : M * N.res b (suffix σ i) = M + b • (M * N.res b (suffix σ i) * M) := by
    have h2 : N.res b (suffix σ i) * (1 - b • M) = 1 := Matrix.nonsing_inv_mul _ hu
    have h3 : M * (N.res b (suffix σ i) * (1 - b • M)) = M := by rw [h2, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc, sub_eq_iff_eq_add] at h3
    exact h3
  have h4 := congrFun (congrFun h1 i) x
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply (M := M * _)] at h4
  have h5 : N.H b σ i x = (M * N.res b (suffix σ i)) i x := by simp only [H, ite_eq_left hix, hM]
  rw [h5, h4, descent, smul_eq_mul]
  congr 1
  · simp [hM, Qres, suffix, hix, Q_apply]
  · congr 1
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : σ i ≤ σ y
    · simp only [H, hM, Qres, suffix, mem_filter, mem_univ, hix, hy, Q_apply, and_self, ite_true]
      ring
    · simp [H, hy, hM, Qres, suffix]

/-- The record functional with running minimum `m` and current state `x`. -/
noncomputable def recU (a b : ℝ) (σ : Equiv.Perm (Fin n)) (m x : Fin n) : ℝ :=
  ∑ i, if σ i ≤ σ m then N.dualY a b σ i * N.descent b σ i x else 0

theorem recU_diag (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    N.recU a b σ x x = N.dualF a b σ x := by
  simp only [recU, dualF, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [N.H_eq_descent hb0 hb1 σ h]; ring
  · rw [N.H_eq_zero σ (not_le.1 h)]; simp

/-- **The record equation**: the dual solution satisfies the infinite-horizon score recursion. -/
theorem recU_rec (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (m x : Fin n) :
    N.recU a b σ m x = ∑ y, N.P x y *
      (if σ y ≤ σ m then 1 + (b - a) * N.recU a b σ y y else b * N.recU a b σ m y) := by
  have h1 : ∀ y, ∑ i, (if σ i ≤ σ m then N.dualY a b σ i * N.H b σ i y else 0)
      = if σ y ≤ σ m then N.dualF a b σ y else N.recU a b σ m y := by
    intro y
    split_ifs with hy
    · simp only [dualF, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · ring
      · rw [N.H_eq_zero σ (hy.trans_lt (not_le.1 hi))]; simp
    · refine sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [N.H_eq_descent hb0 hb1 σ (hi.trans (not_le.1 hy).le)]
      · rfl
  have h2 : N.recU a b σ m x = ∑ y, (N.P x y * (if σ y ≤ σ m then N.dualY a b σ y else 0)
      + b * (N.P x y * ∑ i, (if σ i ≤ σ m then N.dualY a b σ i * N.H b σ i y else 0))) := by
    rw [sum_add_distrib, ← mul_sum]
    simp only [mul_sum (s := univ) (f := fun i => ite _ _ _)]
    rw [sum_comm, mul_sum, ← sum_add_distrib, recU]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [descent, mul_add, mul_sum, mul_sum, mul_sum, mul_comm (N.P x i)]
      congr 1
      exact sum_congr rfl fun y _ => by ring
    · simp
  rw [h2]
  refine sum_congr rfl fun y _ => ?_
  rw [h1]
  split_ifs with hy
  · rw [N.dualY_eq ha hb0 hb1, N.recU_diag hb0 hb1]; ring
  · ring

/-! ### Finite-horizon limits and bounds -/

theorem val_bounds (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (T : ℕ) (m x : Fin n) :
    0 ≤ N.val a b σ T m x ∧ a * N.val a b σ T m x ≤ 1 := by
  induction T generalizing m x with
  | zero => simp [val]
  | succ T ih =>
    have key : ∀ y, 0 ≤ (if σ y ≤ σ m then 1 + (b - a) * N.val a b σ T y y
        else b * N.val a b σ T m y) ∧ a * (if σ y ≤ σ m then 1 + (b - a) * N.val a b σ T y y
        else b * N.val a b σ T m y) ≤ 1 := by
      intro y
      split_ifs
      · obtain ⟨h1, h2⟩ := ih y y
        have h3 := mul_nonneg hb0 h1
        have h4 := mul_nonneg ha0 h1
        refine ⟨by linarith, ?_⟩
        rcases le_total a b with h | h <;> nlinarith
      · obtain ⟨h1, h2⟩ := ih m y
        refine ⟨mul_nonneg hb0 h1, ?_⟩
        nlinarith [mul_nonneg ha0 h1]
    rw [val]
    refine ⟨sum_nonneg fun y _ => mul_nonneg (N.P_nonneg x y) (key y).1, ?_⟩
    rw [mul_sum]
    refine (sum_le_sum fun y _ => ?_).trans (N.P_row_le x)
    have := mul_le_mul_of_nonneg_left (key y).2 (N.P_nonneg x y)
    linarith

/-- Finite-horizon scores converge to the dual solution. -/
theorem tendsto_val (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (m x : Fin n) :
    Tendsto (fun T => N.val a b σ T m x) atTop (𝓝 (N.recU a b σ m x)) := by
  rcases hb0.eq_or_lt with hb | hb
  · -- `b = 0`: only strictly descending runs count
    subst hb
    have hdiag : ∀ k : ℕ, ∀ x, (σ x : ℕ) = k →
        Tendsto (fun T => N.val a 0 σ T x x) atTop (𝓝 (N.recU a 0 σ x x)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x hx
        rw [← tendsto_add_atTop_iff_nat 1, N.recU_rec ha0 hb0 hb1]
        simp only [val]
        refine tendsto_finsetSum _ fun y _ => ?_
        by_cases hyx : y = x
        · subst hyx; simp [N.P_diag]
        · split_ifs with h
          · have hlt : σ y < σ x := lt_of_le_of_ne h fun h => hyx (σ.injective h)
            exact ((ih _ (by rw [← hx]; exact hlt) y rfl).const_mul _ |>.const_add _).const_mul _
          · simp
    rw [← tendsto_add_atTop_iff_nat 1, N.recU_rec ha0 hb0 hb1]
    simp only [val]
    refine tendsto_finsetSum _ fun y _ => ?_
    split_ifs with h
    · exact ((hdiag _ y rfl).const_mul _ |>.const_add _).const_mul _
    · simp
  · -- `0 < b < 1`: contraction
    set ρ := max b (1 - b) with hρ
    have hρ0 : 0 ≤ ρ := hb0.trans (le_max_left _ _)
    have hρ1 : ρ < 1 := max_lt hb1 (by linarith)
    set C := ∑ m, ∑ x, |N.recU a b σ m x| with hC
    have hC0 : ∀ m x, |N.recU a b σ m x| ≤ C := fun m x =>
      (single_le_sum (f := fun x => |N.recU a b σ m x|) (fun _ _ => abs_nonneg _)
        (mem_univ x)).trans (single_le_sum (f := fun m => ∑ x, |N.recU a b σ m x|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ m))
    have hCn : 0 ≤ C := (abs_nonneg _).trans (hC0 m x)
    have hr : |b - a| ≤ ρ := abs_le.2 ⟨by linarith [le_max_right b (1 - b)],
      by linarith [le_max_left b (1 - b)]⟩
    have herr : ∀ T m x, |N.val a b σ T m x - N.recU a b σ m x| ≤ ρ ^ T * C := by
      intro T
      induction T with
      | zero => intro m x; simpa [val] using hC0 m x
      | succ T ih =>
        intro m x
        rw [N.recU_rec ha0 hb0 hb1, val, ← sum_sub_distrib]
        have hB : 0 ≤ ρ ^ (T + 1) * C := mul_nonneg (pow_nonneg hρ0 _) hCn
        have hstep : ∀ y, |N.P x y * (if σ y ≤ σ m then 1 + (b - a) * N.val a b σ T y y
              else b * N.val a b σ T m y) - N.P x y * (if σ y ≤ σ m then
              1 + (b - a) * N.recU a b σ y y else b * N.recU a b σ m y)|
            ≤ N.P x y * (ρ ^ (T + 1) * C) := by
          intro y
          rw [← mul_sub, abs_mul, abs_of_nonneg (N.P_nonneg x y)]
          refine mul_le_mul_of_nonneg_left ?_ (N.P_nonneg x y)
          rw [pow_succ', mul_assoc]
          split_ifs
          · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
            exact mul_le_mul hr (ih y y) (abs_nonneg _) hρ0
          · rw [← mul_sub, abs_mul, abs_of_nonneg hb0]
            exact mul_le_mul (le_max_left _ _) (ih m y) (abs_nonneg _) hρ0
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => hstep y).trans ?_)
        rw [← sum_mul]
        exact mul_le_of_le_one_left hB (N.P_row_le x)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun T => herr T m x) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const C

theorem dualF_nonneg (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (x : Fin n) : 0 ≤ N.dualF a b σ x := by
  rw [← N.recU_diag hb0 hb1]
  exact ge_of_tendsto' (N.tendsto_val ha0 ha1 hb0 hb1 σ x x)
    fun T => (N.val_bounds ha0 ha1 hb0 hb1 σ T x x).1

/-- Dual feasibility: `y = 1 - a f ≥ 0`. -/
theorem dualY_nonneg (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (x : Fin n) : 0 ≤ N.dualY a b σ x := by
  rw [N.dualY_eq ha0 hb0 hb1, ← N.recU_diag hb0 hb1, sub_nonneg]
  exact le_of_tendsto' ((N.tendsto_val ha0 ha1 hb0 hb1 σ x x).const_mul a)
    fun T => (N.val_bounds ha0 ha1 hb0 hb1 σ T x x).2

/-- The cost formula `B_σ = (1 - b) ∑ O f`. -/
theorem orderCost_eq (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    N.orderCost a b σ = (1 - b) * ∑ i, N.O i * N.dualF a b σ i := by
  have h1 : N.orderCost a b σ = (fun _ => (1 : ℝ)) ⬝ᵥ N.sStar a b σ := by
    simp [orderCost, dotProduct]
  rw [h1, ← N.At_dualY ha hb0 hb1 σ, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    N.A_sStar ha hb0 hb1, h, dotProduct_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← dualF, dotProduct_comm]
  rfl

/-- **LP optimality** of the equality solution. -/
theorem isLeast_orderCost (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) :
    IsLeast {t : ℝ | ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧
      (∀ i, N.h b σ i ≤ (N.A a b σ *ᵥ s) i) ∧ ∑ i, s i = t} (N.orderCost a b σ) := by
  refine ⟨⟨N.sStar a b σ, N.sStar_nonneg ha0 ha1 hb0 hb1 σ,
    fun i => (congrFun (N.A_sStar ha0 hb0 hb1 σ) i).ge, rfl⟩, ?_⟩
  rintro t ⟨s, -, hs, rfl⟩
  have key : ∀ u : Fin n → ℝ, ∑ i, u i = N.dualY a b σ ⬝ᵥ (N.A a b σ *ᵥ u) := fun u => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, N.At_dualY ha0 hb0 hb1]
    simp [dotProduct]
  rw [orderCost, key, key, N.A_sStar ha0 hb0 hb1]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (N.dualY_nonneg ha0 ha1 hb0 hb1 σ i)

theorem orderCost_div_W (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    N.orderCost a b σ / N.W = (1 - b) * ∑ i, N.mu i * N.dualF a b σ i := by
  rw [N.orderCost_eq ha hb0 hb1, mul_div_assoc, sum_div]
  congr 1
  exact sum_congr rfl fun i _ => by rw [mu]; ring

/-- **Record formula**: `B_σ / W = (1 - b) lim_T E_T[score]`. -/
theorem tendsto_pathE_score (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) :
    Tendsto (fun T => (1 - b) * N.pathE T (score a b σ)) atTop (𝓝 (N.orderCost a b σ / N.W)) := by
  rw [N.orderCost_div_W ha0 hb0 hb1]
  simp only [pathE_score, ← N.recU_diag hb0 hb1]
  exact (tendsto_finsetSum _ fun x _ =>
    (N.tendsto_val ha0 ha1 hb0 hb1 σ x x).const_mul _).const_mul _

/-! ### The matrix form of the record identity -/

/-- `P` with transitions restricted to targets strictly above `j`. -/
noncomputable def Pabove (σ : Equiv.Perm (Fin n)) (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun x y => if σ j < σ y then N.P x y else 0

/-- First-record kernel: start at `j`, make an excursion strictly above `j`, then step to `i ≤ j`.
Each excursion step is discounted by `b`. -/
noncomputable def recK (b : ℝ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun j i => if σ i ≤ σ j then ((1 - b • N.Pabove σ j)⁻¹ * N.P) j i else 0

theorem isUnit_Pabove (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    IsUnit (1 - b • N.Pabove σ j) := by
  have h1 : IsUnit (1 - b • (N.Pabove σ j)ᵀ) := isUnit_one_sub
    (fun x y => by simp only [Matrix.transpose_apply, Pabove]; split_ifs; exacts [N.P_nonneg _ _, le_rfl])
    (fun x => (sum_le_sum fun y _ => by
      simp only [Matrix.transpose_apply, Pabove]; split_ifs
      exacts [le_rfl, N.P_nonneg _ _]).trans (N.P_row_le x)) hb0 hb1
  rw [Matrix.isUnit_iff_isUnit_det] at h1 ⊢
  rwa [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]

/-- First-record decomposition `Hᵀ = K + b K Hᵀ`. -/
theorem H_transpose_rec (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    (N.H b σ)ᵀ = N.recK b σ + b • (N.recK b σ * (N.H b σ)ᵀ) := by
  ext j i
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply (M := N.recK b σ),
    Matrix.transpose_apply, smul_eq_mul]
  by_cases hij : σ i ≤ σ j
  · set R := (1 - b • N.Pabove σ j)⁻¹ with hR
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 (N.isUnit_Pabove hb0 hb1 σ j)
    set g : Fin n → ℝ := fun y => N.P y i
      + b * ∑ z, N.P y z * (if σ z ≤ σ j then N.H b σ i z else 0) with hg
    have h1 : (1 - b • N.Pabove σ j) *ᵥ (N.descent b σ i) = g := by
      funext y
      rw [one_sub_mulVec, hg, descent]
      have : ∑ z, N.P y z * N.H b σ i z = ∑ z, N.P y z * (if σ z ≤ σ j then N.H b σ i z else 0)
          + ∑ z, N.Pabove σ j y z * N.descent b σ i z := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun z _ => ?_
        by_cases hz : σ z ≤ σ j
        · simp [Pabove, hz, not_lt.2 hz]
        · have hz' := not_le.1 hz
          simp [Pabove, hz, hz', N.H_eq_descent hb0 hb1 σ (hij.trans hz'.le)]
      rw [this]; ring
    have h2 : N.descent b σ i = R *ᵥ g := by
      rw [← h1, hR, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    have h3 : (R *ᵥ g) j = (R * N.P) j i
        + b * ∑ z, (R * N.P) j z * (if σ z ≤ σ j then N.H b σ i z else 0) := by
      have : g = (fun y => N.P y i) + b • (N.P *ᵥ fun z => if σ z ≤ σ j then N.H b σ i z else 0) := by
        funext y; rfl
      rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      rfl
    rw [N.H_eq_descent hb0 hb1 σ hij, h2, h3]
    simp only [recK, ite_eq_left hij, ← hR]
    congr 2
    refine sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  · have hlt := not_le.1 hij
    rw [N.H_eq_zero σ hlt]
    simp only [recK, ite_eq_right hij, zero_add]
    rw [sum_eq_zero, mul_zero]
    intro z _
    by_cases hz : σ z ≤ σ j
    · rw [N.H_eq_zero σ (hz.trans_lt hlt), mul_zero]
    · rw [ite_eq_right hz, zero_mul]

/-- **Matrix record identity** `Hᵀ = K (I - b K)⁻¹`. -/
theorem H_transpose_eq (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    IsUnit (1 - b • N.recK b σ) ∧ (N.H b σ)ᵀ = N.recK b σ * (1 - b • N.recK b σ)⁻¹ := by
  have h1 := N.H_transpose_rec hb0 hb1 σ
  set K := N.recK b σ
  set G := (N.H b σ)ᵀ
  have h2 : (1 - b • K) * (1 + b • G) = 1 := by
    have : (1 - b • K) * (1 + b • G) = 1 + b • (G - (K + b • (K * G))) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_sub, smul_add]
      abel
    rw [this, ← h1, sub_self, smul_zero, add_zero]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det]
    exact Matrix.isUnit_det_of_right_inverse h2
  · rw [Matrix.inv_eq_right_inv h2, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    exact h1

/-! ### Reverse pairs -/

/-- Case `a ≤ b`: average the pathwise bound. -/
theorem record_sum_le_of_le (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    ∑ x, N.mu x * (N.dualF a b σ x + N.dualF a b (revOrder σ) x)
      ≤ (1 + b) / (1 - b * (b - a)) := by
  have hb0 := ha0.trans hab
  have ha1 := hab.trans hb1.le
  have hT : ∀ T, ∑ x, N.mu x * (N.val a b σ T x x + N.val a b (revOrder σ) T x x)
      ≤ (1 + b) / (1 - b * (b - a)) := by
    intro T
    simp only [mul_add, sum_add_distrib, ← pathE_score]
    rw [pathE, pathE, ← sum_add_distrib]
    have h1 := N.pathE_one T
    simp only [pathE, mul_one] at h1
    calc _ ≤ ∑ w : Fin (T + 1) → Fin n, N.pathWeight w * ((1 + b) / (1 - b * (b - a))) := by
          refine sum_le_sum fun w _ => ?_
          rw [← mul_add]
          by_cases hw : ∀ t : Fin T, w t.succ ≠ w t.castSucc
          · exact mul_le_mul_of_nonneg_left (score_add_score_rev_le ha0 hab hb1 σ w hw)
              (N.pathWeight_nonneg w)
          · push Not at hw
            obtain ⟨t, ht⟩ := hw
            have : N.pathWeight w = 0 := by
              rw [pathWeight, prod_eq_zero (mem_univ t) (by rw [ht, N.P_diag]), mul_zero]
            rw [this, zero_mul, zero_mul]
      _ = _ := by rw [← sum_mul, h1, one_mul]
  simp only [← N.recU_diag hb0 hb1]
  have hlim : Tendsto (fun T => ∑ x, N.mu x * (N.val a b σ T x x + N.val a b (revOrder σ) T x x))
      atTop (𝓝 (∑ x, N.mu x * (N.recU a b σ x x + N.recU a b (revOrder σ) x x))) :=
    tendsto_finsetSum _ fun x _ => ((N.tendsto_val ha0 ha1 hb0 hb1 σ x x).add
      (N.tendsto_val ha0 ha1 hb0 hb1 (revOrder σ) x x)).const_mul _
  exact le_of_tendsto' hlim hT

theorem val_le_one (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hba : b ≤ a) (σ : Equiv.Perm (Fin n)) (T : ℕ)
    (m x : Fin n) : 0 ≤ N.val a b σ T m x ∧ N.val a b σ T m x ≤ 1 := by
  induction T generalizing m x with
  | zero => simp [val]
  | succ T ih =>
    have key : ∀ y, 0 ≤ (if σ y ≤ σ m then 1 + (b - a) * N.val a b σ T y y
        else b * N.val a b σ T m y) ∧ (if σ y ≤ σ m then 1 + (b - a) * N.val a b σ T y y
        else b * N.val a b σ T m y) ≤ 1 := by
      intro y
      split_ifs
      · obtain ⟨h1, h2⟩ := ih y y
        constructor <;> nlinarith
      · obtain ⟨h1, h2⟩ := ih m y
        constructor <;> nlinarith
    rw [val]
    refine ⟨sum_nonneg fun y _ => mul_nonneg (N.P_nonneg x y) (key y).1, ?_⟩
    refine (sum_le_sum fun y _ => ?_).trans (N.P_row_le x)
    exact mul_le_of_le_one_right (N.P_nonneg x y) (key y).2

/-- An easier threshold has a larger score. -/
theorem val_mono (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hba : b ≤ a) (σ : Equiv.Perm (Fin n)) (T : ℕ)
    {m m' : Fin n} (hm : σ m ≤ σ m') (x : Fin n) : N.val a b σ T m x ≤ N.val a b σ T m' x := by
  induction T generalizing x with
  | zero => simp [val]
  | succ T ih =>
    rw [val, val]
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (N.P_nonneg x y)
    by_cases h1 : σ y ≤ σ m
    · rw [ite_eq_left h1, ite_eq_left (h1.trans hm)]
    · rw [ite_eq_right h1]
      split_ifs
      · obtain ⟨h2, h3⟩ := N.val_le_one ha1 hb0 hba σ T m y
        obtain ⟨h4, h5⟩ := N.val_le_one ha1 hb0 hba σ T y y
        nlinarith
      · exact mul_le_mul_of_nonneg_left (ih y) hb0

/-- Expectation of an edge functional over a stationary step. -/
noncomputable def edgeE (φ : Fin n → Fin n → ℝ) : ℝ := ∑ x, ∑ y, N.mu x * N.P x y * φ x y

theorem edgeE_add (φ ψ : Fin n → Fin n → ℝ) :
    N.edgeE (fun x y => φ x y + ψ x y) = N.edgeE φ + N.edgeE ψ := by
  simp only [edgeE, mul_add, sum_add_distrib]

theorem edgeE_mul (c : ℝ) (φ : Fin n → Fin n → ℝ) :
    N.edgeE (fun x y => c * φ x y) = c * N.edgeE φ := by
  simp only [edgeE, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem edgeE_one : N.edgeE (fun _ _ => 1) = 1 := by
  simp only [edgeE, mul_one, ← mul_sum, N.mu_row, N.mu_sum]

theorem edgeE_mono {φ ψ : Fin n → Fin n → ℝ} (h : ∀ x y, y ≠ x → φ x y ≤ ψ x y) :
    N.edgeE φ ≤ N.edgeE ψ := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hxy : y = x
  · subst hxy; simp [N.P_diag]
  · exact mul_le_mul_of_nonneg_left (h x y hxy) (mul_nonneg (N.mu_nonneg x) (N.P_nonneg x y))

/-- Stationarity for functionals of the end point. -/
theorem edgeE_snd (g : Fin n → ℝ) : N.edgeE (fun _ y => g y) = ∑ y, N.mu y * g y := by
  simp only [edgeE]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← sum_mul, N.mu_stationary]

theorem edgeE_row (φ : Fin n → Fin n → ℝ) :
    N.edgeE φ = ∑ x, N.mu x * ∑ y, N.P x y * φ x y := by
  simp only [edgeE, mul_sum, mul_assoc]

/-- Case `b ≤ a`: the stationary recurrence. Here `X` is the expected restarted score in the
direction of the previous step, `Y` the one in the opposite direction, and `C` the expected score
in the direction opposite to the current step. -/
theorem record_sum_le_of_ge (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hba : b ≤ a) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) :
    ∑ x, N.mu x * (N.dualF a b σ x + N.dualF a b (revOrder σ) x)
      ≤ (1 + b) / (1 - b * (b - a)) := by
  have ha0 := hb0.trans hba
  have hbd : ∀ (τ : Equiv.Perm (Fin n)) (m x), 0 ≤ N.recU a b τ m x ∧ N.recU a b τ m x ≤ 1 :=
    fun τ m x => ⟨ge_of_tendsto' (N.tendsto_val ha0 ha1 hb0 hb1 τ m x)
      fun T => (N.val_le_one ha1 hb0 hba τ T m x).1,
      le_of_tendsto' (N.tendsto_val ha0 ha1 hb0 hb1 τ m x)
      fun T => (N.val_le_one ha1 hb0 hba τ T m x).2⟩
  have hmono : ∀ (τ : Equiv.Perm (Fin n)) {m m'} (x), τ m ≤ τ m' →
      N.recU a b τ m x ≤ N.recU a b τ m' x := fun τ m m' x h =>
    le_of_tendsto_of_tendsto' (N.tendsto_val ha0 ha1 hb0 hb1 τ m x)
      (N.tendsto_val ha0 ha1 hb0 hb1 τ m' x) fun T => N.val_mono ha1 hb0 hba τ T h x
  simp only [← N.recU_diag hb0 hb1]
  set τ := revOrder σ with hτ
  set f := N.recU a b σ
  set g := N.recU a b τ
  let same : Fin n → Fin n → ℝ := fun x y => if σ y ≤ σ x then f y y else g y y
  let opp : Fin n → Fin n → ℝ := fun x y => if σ y ≤ σ x then g y y else f y y
  let cc : Fin n → Fin n → ℝ := fun x y => if σ y ≤ σ x then b * g x y else b * f x y
  set S := ∑ x, N.mu x * (f x x + g x x) with hS
  -- `S = A + C`
  have hcases : ∀ {x y : Fin n}, y ≠ x → ¬ σ y ≤ σ x → σ x ≤ σ y := fun _ h => (not_le.1 h).le
  have hstrict : ∀ {x y : Fin n}, y ≠ x → σ y ≤ σ x → ¬ σ x ≤ σ y := fun hxy h h' =>
    hxy (σ.injective (le_antisymm h h'))
  have hS1 : S = 1 + (b - a) * N.edgeE same + N.edgeE cc := by
    rw [← N.edgeE_one, ← N.edgeE_mul, ← N.edgeE_add, ← N.edgeE_add, N.edgeE_row, hS]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    have e1 : f x x = _ := N.recU_rec ha0 hb0 hb1 σ x x
    have e2 : g x x = _ := N.recU_rec ha0 hb0 hb1 τ x x
    rw [e1, e2, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hxy : y = x
    · subst hxy; simp [N.P_diag]
    · rw [← mul_add]
      congr 1
      by_cases h : σ y ≤ σ x
      · simp only [same, cc, hτ, revOrder_le, h, hstrict hxy h, ite_true, ite_false]; rfl
      · simp only [same, cc, hτ, revOrder_le, h, hcases hxy h, ite_true, ite_false]
        simp only [f, g, hτ]; ring
  -- stationarity: `X + Y = S`
  have hS2 : N.edgeE same + N.edgeE opp = S := by
    rw [← N.edgeE_add, hS, ← N.edgeE_snd]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [same, opp]; split_ifs <;> ring
  -- `C ≤ b Y`
  have hCY : N.edgeE cc ≤ b * N.edgeE opp := by
    rw [← N.edgeE_mul]
    refine N.edgeE_mono fun x y hxy => ?_
    simp only [cc, opp]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hmono τ y ((revOrder_le σ x y).2 h)) hb0
    · exact mul_le_mul_of_nonneg_left (hmono σ y (hcases hxy h)) hb0
  -- `C ≤ X`
  have hCX : N.edgeE cc ≤ N.edgeE same := by
    have hrow : ∀ y, ∑ z, N.P y z * cc y z ≤ f y y ∧ ∑ z, N.P y z * cc y z ≤ g y y := by
      intro y
      constructor
      · rw [show f y y = _ from N.recU_rec ha0 hb0 hb1 σ y y]
        refine sum_le_sum fun z _ => ?_
        by_cases hz : z = y
        · subst hz; simp [N.P_diag]
        · refine mul_le_mul_of_nonneg_left ?_ (N.P_nonneg y z)
          simp only [cc]
          split_ifs with h
          · have h1 := hbd τ y z
            have h2 := hbd σ z z
            change b * N.recU a b τ y z ≤ _
            nlinarith
          · exact le_rfl
      · rw [show g y y = _ from N.recU_rec ha0 hb0 hb1 τ y y]
        refine sum_le_sum fun z _ => ?_
        by_cases hz : z = y
        · subst hz; simp [N.P_diag]
        · refine mul_le_mul_of_nonneg_left ?_ (N.P_nonneg y z)
          simp only [cc, hτ, revOrder_le]
          by_cases h : σ z ≤ σ y
          · rw [ite_eq_left h, ite_eq_right (hstrict hz h)]
          · rw [ite_eq_right h, ite_eq_left (hcases hz h)]
            have h1 := hbd σ y z
            have h2 := hbd (revOrder σ) z z
            change b * N.recU a b σ y z ≤ _
            nlinarith
    calc N.edgeE cc = N.edgeE (fun _ y => ∑ z, N.P y z * cc y z) := by
          rw [N.edgeE_row, N.edgeE_snd]
      _ ≤ N.edgeE same := N.edgeE_mono fun x y _ => by
          simp only [same]; split_ifs
          exacts [(hrow y).1, (hrow y).2]
  have hden : 0 < 1 - b * (b - a) := by nlinarith
  rw [le_div_iff₀ hden]
  set X := N.edgeE same
  set Y := N.edgeE opp
  set C := N.edgeE cc
  have hY : Y = S - X := by linarith
  rw [hY] at hCY
  have hE : 0 ≤ X - C := sub_nonneg.2 hCX
  have h1 : (1 + b * (a - b)) * C ≤ b - b * (1 + (a - b)) * (X - C) := by
    rw [hS1] at hCY; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - (a - b) by linarith)
  have h3 : 0 ≤ (b + (a - b)) * (X - C) := mul_nonneg (by linarith) hE
  rw [hS1]
  nlinarith

/-- `E[F⁻ + F⁺] ≤ (1 + b) / (1 - b (b - a))` in both cases. -/
theorem record_sum_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) :
    ∑ x, N.mu x * (N.dualF a b σ x + N.dualF a b (revOrder σ) x)
      ≤ (1 + b) / (1 - b * (b - a)) := by
  rcases le_total a b with h | h
  exacts [N.record_sum_le_of_le ha0 h hb1 σ, N.record_sum_le_of_ge ha1 hb0 h hb1 σ]

/-- **Reverse-pair inequality.** -/
theorem reverse_pair_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) :
    N.orderCost a b σ + N.orderCost a b (revOrder σ)
      ≤ N.W * ((1 - b ^ 2) / (1 - b ^ 2 + a * b)) := by
  have hW := N.W_pos
  have h1 := N.orderCost_div_W ha0 hb0 hb1 σ
  have h2 := N.orderCost_div_W ha0 hb0 hb1 (revOrder σ)
  have h3 := mul_le_mul_of_nonneg_left (N.record_sum_le ha0 ha1 hb0 hb1 σ) (sub_nonneg.2 hb1.le)
  simp only [mul_add, sum_add_distrib] at h3
  rw [← h1, ← h2, ← add_div, div_le_iff₀ hW] at h3
  refine h3.trans (le_of_eq ?_)
  have hd := den_pos ha0 hb0 hb1
  have hd' : 1 - b * (b - a) = 1 - b ^ 2 + a * b := by ring
  rw [hd']; field_simp; ring

/-- For every order, the cheaper of it and its reverse costs at most `cConst a b * W`. -/
theorem min_reverse_pair_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) :
    min (N.orderCost a b σ) (N.orderCost a b (revOrder σ)) ≤ cConst a b * N.W := by
  have h := N.reverse_pair_le ha0 ha1 hb0 hb1 σ
  have h1 : 2 * (cConst a b * N.W) = N.W * ((1 - b ^ 2) / (1 - b ^ 2 + a * b)) := by
    have hd := den_pos ha0 hb0 hb1
    rw [cConst]; field_simp
  have h2 := min_le_left (N.orderCost a b σ) (N.orderCost a b (revOrder σ))
  have h3 := min_le_right (N.orderCost a b σ) (N.orderCost a b (revOrder σ))
  linarith

/-! ### The minimum bailout -/

theorem exists_orderCost_le {t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (ht : t ∈ N.clearingCosts a b) : ∃ σ, N.orderCost a b σ ≤ t := by
  obtain ⟨s, hs, hc, rfl⟩ := ht
  obtain ⟨σ, hσ⟩ := N.exists_order_of_clearing ha0 ha1 hb0 hb1 hs hc
  exact ⟨σ, (N.isLeast_orderCost ha0 ha1 hb0 hb1 σ).2 ⟨s, hs, hσ, rfl⟩⟩

theorem orderCost_mem (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) : N.orderCost a b σ ∈ N.clearingCosts a b :=
  ⟨N.sStar a b σ, N.sStar_nonneg ha0 ha1 hb0 hb1 σ, N.sStar_clearing ha0 ha1 hb0 hb1 σ, rfl⟩

/-- `B = min_σ B_σ`: the minimum over orders is the least cost of a clearing bailout. -/
theorem exists_isLeast_orderCost (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∃ σ, (∀ τ, N.orderCost a b σ ≤ N.orderCost a b τ) ∧
      IsLeast (N.clearingCosts a b) (N.orderCost a b σ) := by
  obtain ⟨σ, hσ⟩ := Finite.exists_min (N.orderCost a b)
  exact ⟨σ, hσ, N.orderCost_mem ha0 ha1 hb0 hb1 σ, fun t ht =>
    let ⟨τ, hτ⟩ := N.exists_orderCost_le ha0 ha1 hb0 hb1 ht
    (hσ τ).trans hτ⟩

/-- The infimum defining the bailout cost is attained. -/
theorem isLeast_bailoutCost (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    IsLeast (N.clearingCosts a b) (N.bailoutCost a b) := by
  obtain ⟨σ, -, h⟩ := N.exists_isLeast_orderCost ha0 ha1 hb0 hb1
  rwa [bailoutCost, h.csInf_eq]

/-- `B = ⨅_σ B_σ`. -/
theorem bailoutCost_eq_iInf (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    N.bailoutCost a b = ⨅ σ, N.orderCost a b σ := by
  obtain ⟨σ, hσ, h⟩ := N.exists_isLeast_orderCost ha0 ha1 hb0 hb1
  rw [bailoutCost, h.csInf_eq]
  exact le_antisymm (le_ciInf hσ) (ciInf_le (Set.finite_range _).bddBelow σ)

/-- **Main upper bound**: some nonnegative clearing bailout costs at most `cConst a b * W`. -/
theorem exists_clearing_bailout_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ N.IsClearing a b s ∧ ∑ i, s i ≤ cConst a b * N.W := by
  rcases min_le_iff.1 (N.min_reverse_pair_le ha0 ha1 hb0 hb1 1) with h | h
  exacts [⟨_, N.sStar_nonneg ha0 ha1 hb0 hb1 _, N.sStar_clearing ha0 ha1 hb0 hb1 _, h⟩,
    ⟨_, N.sStar_nonneg ha0 ha1 hb0 hb1 _, N.sStar_clearing ha0 ha1 hb0 hb1 _, h⟩]

theorem bailoutCost_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    N.bailoutCost a b ≤ cConst a b * N.W := by
  obtain ⟨s, hs, hc, h⟩ := N.exists_clearing_bailout_le ha0 ha1 hb0 hb1
  exact ((N.isLeast_bailoutCost ha0 ha1 hb0 hb1).2 ⟨s, hs, hc, rfl⟩).trans h

end Network

end RogersVeraart
