module

public import RogersVeraart.RecordDuality
public import RogersVeraart.Boundary

/-!
# Sharpness: the reciprocal pair and the directed triangle

* `isLeast_K2`: the exact cost of the reciprocal pair is `cConst a b * W` for `b < 1`.
* `isLeast_C3`: the exact cost of the directed triangle, a bilaterally netted network.
* `K2_boundary_zero`, `C3_boundary_zero`: the ratios `1/2` and `1/3` at `b = 1`, `a = 0`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace RogersVeraart

/-- The two-bank reciprocal pair with unit debts. -/
def K2 : Network 2 where
  L i j := if i = j then 0 else 1
  nonneg i j := by split_ifs <;> norm_num
  diag i := by simp
  balanced i := by fin_cases i <;> simp
  total_pos := by simp [Fin.sum_univ_two]

/-- The directed triangle with unit debts. -/
def C3 : Network 3 where
  L i j := if j = i + 1 then 1 else 0
  nonneg i j := by split_ifs <;> norm_num
  diag i := by fin_cases i <;> simp
  balanced i := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> simp
  total_pos := by simp

namespace Network

variable {n : ℕ} (N : Network n) {a b : ℝ}

/-- An all-default solution that keeps every bank insolvent shows that `s` does not clear. -/
theorem not_clearing_of_default (ha1 : a ≤ 1) (hb1 : b ≤ 1) {s p : Fin n → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hp0 : ∀ i, 0 ≤ p i) (hp : ∀ i, p i = a * s i + b * N.inflow p i)
    (hlt : ∀ i, s i + N.inflow p i < N.O i) (i : Fin n) : ¬ N.IsClearing a b s := by
  intro hc
  have hlt' : ∀ i, p i < N.O i := fun i => by
    have h1 := N.inflow_nonneg hp0 i
    rw [hp i]; nlinarith [hlt i, hs i]
  have h1 := hc p hp0 (fun i => (hlt' i).le) (by
    funext i; unfold Phi; rw [ite_eq_right (not_le.2 (hlt i))]; exact (hp i).symm)
  exact (hlt' i).ne (congrFun h1 i)

/-- With unit debts, a clearing bailout costs at least one at `b = 1`, `a = 0`. -/
theorem one_le_of_unit (hO : ∀ i, N.O i = 1) (i : Fin n) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hc : N.IsClearing 0 1 s) : 1 ≤ ∑ i, s i := by
  obtain ⟨j, -, hj⟩ := N.boundary_zero_seed hs hc (N.comp i)
  rw [hO] at hj
  exact hj.trans (single_le_sum (fun k _ => hs k) (mem_univ j))

end Network

/-! ### The reciprocal pair -/

theorem K2_O (i : Fin 2) : K2.O i = 1 := by
  fin_cases i <;> simp [Network.O, K2]

theorem K2_W : K2.W = 2 := by simp [Network.W, K2_O]

theorem K2_inflow_zero (p : Fin 2 → ℝ) : K2.inflow p 0 = p 1 := by
  simp [Network.inflow, Network.Q_apply, Network.P, K2_O, Fin.sum_univ_two]; simp [K2]

theorem K2_inflow_one (p : Fin 2 → ℝ) : K2.inflow p 1 = p 0 := by
  simp [Network.inflow, Network.Q_apply, Network.P, K2_O, Fin.sum_univ_two]; simp [K2]

variable {a b : ℝ}

/-- Lower bound for the reciprocal pair. -/
theorem K2_lower (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) {s : Fin 2 → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hc : K2.IsClearing a b s) :
    (1 - b ^ 2) / (1 - b ^ 2 + a * b) ≤ ∑ i, s i := by
  have hd := den_pos ha0 hb0 hb1
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith
  by_contra hcon
  rw [not_le, lt_div_iff₀ hd, Fin.sum_univ_two] at hcon
  have h0 := hs 0
  have h1 := hs 1
  have hcoef : a ≤ 1 - b ^ 2 + a * b := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1.le), mul_nonneg hb0 (sub_nonneg.2 hb1.le)]
  have hab := mul_nonneg ha0 hb0
  refine K2.not_clearing_of_default ha1 hb1.le hs
    (p := ![(a * s 0 + a * b * s 1) / (1 - b ^ 2), (a * s 1 + a * b * s 0) / (1 - b ^ 2)])
    ?_ ?_ ?_ 0 hc
  · intro i; fin_cases i
    · exact div_nonneg (by positivity) hb2.le
    · exact div_nonneg (by positivity) hb2.le
  · rw [Fin.forall_fin_two, K2_inflow_zero, K2_inflow_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> · field_simp; ring
  · rw [Fin.forall_fin_two, K2_inflow_zero, K2_inflow_one, K2_O, K2_O]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hb2]
      nlinarith [mul_nonneg h1 (sub_nonneg.2 hcoef)]
    · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hb2]
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hcoef)]

theorem cConst_mul_K2_W : cConst a b * K2.W = (1 - b ^ 2) / (1 - b ^ 2 + a * b) := by
  rw [K2_W, cConst, mul_comm (2 : ℝ) (1 - b ^ 2 + a * b), ← div_div]; ring

/-- **Exact cost of the reciprocal pair**: `(1 - b²) / (1 - b² + a b) = cConst a b * W`. -/
theorem isLeast_K2 (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    IsLeast (K2.clearingCosts a b) ((1 - b ^ 2) / (1 - b ^ 2 + a * b)) := by
  constructor
  · obtain ⟨s, hs, hc, hle⟩ := K2.exists_clearing_bailout_le ha0 ha1 hb0 hb1
    rw [cConst_mul_K2_W] at hle
    exact ⟨s, hs, hc, le_antisymm hle (K2_lower ha0 ha1 hb0 hb1 hs hc)⟩
  · rintro t ⟨s, hs, hc, rfl⟩
    exact K2_lower ha0 ha1 hb0 hb1 hs hc

theorem bailoutCost_K2 (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    K2.bailoutCost a b = (1 - b ^ 2) / (1 - b ^ 2 + a * b) ∧
      K2.bailoutCost a b = cConst a b * K2.W := by
  have h : K2.bailoutCost a b = (1 - b ^ 2) / (1 - b ^ 2 + a * b) :=
    (isLeast_K2 ha0 ha1 hb0 hb1).csInf_eq
  exact ⟨h, by rw [cConst_mul_K2_W, h]⟩

/-! ### The directed triangle -/

theorem C3_netted : C3.IsNetted := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [C3]

theorem C3_O (i : Fin 3) : C3.O i = 1 := by simp [Network.O, C3]

theorem C3_W : C3.W = 3 := by simp [Network.W, C3_O]

theorem C3_inflow (p : Fin 3 → ℝ) :
    C3.inflow p 0 = p 2 ∧ C3.inflow p 1 = p 0 ∧ C3.inflow p 2 = p 1 := by
  simp only [Network.inflow, Network.Q_apply, Network.P, C3_O, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩ <;> simp [C3]

theorem C3_den_pos (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    0 < 1 - b ^ 3 ∧ 0 < 1 - b ^ 3 + a * b ^ 2 := by
  have h1 : b ^ 3 < 1 := pow_lt_one₀ hb0 hb1 (by norm_num)
  have h2 : 0 ≤ a * b ^ 2 := by positivity
  constructor <;> linarith

/-- Lower bound for the directed triangle. -/
theorem C3_lower (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) {s : Fin 3 → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hc : C3.IsClearing a b s) :
    (1 - b ^ 3) / (1 - b ^ 3 + a * b ^ 2) ≤ ∑ i, s i := by
  obtain ⟨hb3, hd⟩ := C3_den_pos ha0 hb0 hb1
  by_contra hcon
  rw [not_le, lt_div_iff₀ hd, Fin.sum_univ_three] at hcon
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have hb2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hcoef : a ≤ 1 - b ^ 3 + a * b ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) hb2, mul_nonneg (sq_nonneg b) (sub_nonneg.2 hb1.le)]
  have hcoef' : a * b ≤ 1 - b ^ 3 + a * b ^ 2 := by nlinarith
  refine C3.not_clearing_of_default ha1 hb1.le hs
    (p := ![(a * s 0 + a * b * s 2 + a * b ^ 2 * s 1) / (1 - b ^ 3),
      (a * s 1 + a * b * s 0 + a * b ^ 2 * s 2) / (1 - b ^ 3),
      (a * s 2 + a * b * s 1 + a * b ^ 2 * s 0) / (1 - b ^ 3)]) ?_ ?_ ?_ 0 hc
  · intro i
    fin_cases i
    · exact div_nonneg (by positivity) hb3.le
    · exact div_nonneg (by positivity) hb3.le
    · exact div_nonneg (by positivity) hb3.le
  · obtain ⟨e0, e1, e2⟩ := C3_inflow ![(a * s 0 + a * b * s 2 + a * b ^ 2 * s 1) / (1 - b ^ 3),
      (a * s 1 + a * b * s 0 + a * b ^ 2 * s 2) / (1 - b ^ 3),
      (a * s 2 + a * b * s 1 + a * b ^ 2 * s 0) / (1 - b ^ 3)]
    intro i
    fin_cases i
    · change _ = _ + b * C3.inflow _ 0
      rw [e0]; simp; field_simp; ring
    · change _ = _ + b * C3.inflow _ 1
      rw [e1]; simp; field_simp; ring
    · change _ = _ + b * C3.inflow _ 2
      rw [e2]; simp; field_simp; ring
  · obtain ⟨e0, e1, e2⟩ := C3_inflow ![(a * s 0 + a * b * s 2 + a * b ^ 2 * s 1) / (1 - b ^ 3),
      (a * s 1 + a * b * s 0 + a * b ^ 2 * s 2) / (1 - b ^ 3),
      (a * s 2 + a * b * s 1 + a * b ^ 2 * s 0) / (1 - b ^ 3)]
    have p0 := mul_nonneg h0 (sub_nonneg.2 hcoef)
    have p1 := mul_nonneg h1 (sub_nonneg.2 hcoef)
    have p2 := mul_nonneg h2 (sub_nonneg.2 hcoef)
    have q0 := mul_nonneg h0 (sub_nonneg.2 hcoef')
    have q1 := mul_nonneg h1 (sub_nonneg.2 hcoef')
    have q2 := mul_nonneg h2 (sub_nonneg.2 hcoef')
    intro i
    rw [C3_O]
    fin_cases i
    · change s 0 + C3.inflow _ 0 < 1
      rw [e0, ← lt_sub_iff_add_lt']
      change _ / _ < _
      rw [div_lt_iff₀ hb3]; nlinarith
    · change s 1 + C3.inflow _ 1 < 1
      rw [e1, ← lt_sub_iff_add_lt']
      change _ / _ < _
      rw [div_lt_iff₀ hb3]; nlinarith
    · change s 2 + C3.inflow _ 2 < 1
      rw [e2, ← lt_sub_iff_add_lt']
      change _ / _ < _
      rw [div_lt_iff₀ hb3]; nlinarith

/-- Seeding one bank of the triangle clears it. -/
theorem C3_seed_clearing (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    C3.IsClearing a b ![(1 - b ^ 3) / (1 - b ^ 3 + a * b ^ 2), 0, 0] := by
  obtain ⟨hb3, hd⟩ := C3_den_pos ha0 hb0 hb1
  intro p hp0 hp1 hf
  set κ := (1 - b ^ 3) / (1 - b ^ 3 + a * b ^ 2) with hκ
  have hκ0 : 0 ≤ κ := (div_pos hb3 hd).le
  have hκe : κ * (1 - b ^ 3 + a * b ^ 2) = 1 - b ^ 3 := div_mul_cancel₀ _ hd.ne'
  obtain ⟨e0, e1, e2⟩ := C3_inflow p
  have f0 := congrFun hf 0
  have f1 := congrFun hf 1
  have f2 := congrFun hf 2
  simp only [Network.Phi, C3_O, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zero_add, mul_zero] at f0 f1 f2
  have g0 := hp1 0
  have g1 := hp1 1
  have g2 := hp1 2
  rw [C3_O] at g0 g1 g2
  have hp00 := hp0 0
  have hp2 := hp0 2
  -- bank `0` is solvent
  have h0 : p 0 = 1 := by
    by_cases hsol : 1 ≤ κ + p 2
    · rw [ite_eq_left hsol] at f0; exact f0.symm
    · exfalso
      rw [ite_eq_right hsol] at f0
      have hlt := not_le.1 hsol
      by_cases h1 : 1 ≤ p 0
      · have hp0' : p 0 = 1 := le_antisymm g0 h1
        rw [ite_eq_left h1] at f1
        rw [ite_eq_left f1.le] at f2
        linarith
      · rw [ite_eq_right h1] at f1
        have h1' : p 1 < 1 := by
          rw [← f1]; nlinarith
        rw [ite_eq_right (not_le.2 h1')] at f2
        have h2 : p 2 = b ^ 2 * p 0 := by rw [← f2, ← f1]; ring
        have h3 : p 0 * (1 - b ^ 3) = a * κ := by
          rw [h2] at f0; linarith
        have h4 : (κ + p 2) * (1 - b ^ 3) = 1 - b ^ 3 := by
          rw [h2]; linear_combination hκe + b ^ 2 * h3
        nlinarith
  have h1 : p 1 = 1 := by rw [ite_eq_left h0.ge] at f1; exact f1.symm
  have h2 : p 2 = 1 := by rw [ite_eq_left h1.ge] at f2; exact f2.symm
  funext i
  rw [C3_O]
  fin_cases i
  exacts [h0, h1, h2]

/-- **Exact cost of the directed triangle.** -/
theorem isLeast_C3 (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    IsLeast (C3.clearingCosts a b) ((1 - b ^ 3) / (1 - b ^ 3 + a * b ^ 2)) := by
  constructor
  · obtain ⟨hb3, hd⟩ := C3_den_pos ha0 hb0 hb1
    refine ⟨_, ?_, C3_seed_clearing ha0 hb0 hb1, by simp [Fin.sum_univ_three]⟩
    intro i
    fin_cases i
    · exact (div_pos hb3 hd).le
    · exact le_rfl
    · exact le_rfl
  · rintro t ⟨s, hs, hc, rfl⟩
    exact C3_lower ha0 ha1 hb0 hb1 hs hc

/-- `B(C₃) / W = (1 - b³) / (3 (1 - b³ + a b²))`. -/
theorem bailoutCost_C3 (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    C3.bailoutCost a b / C3.W = (1 - b ^ 3) / (3 * (1 - b ^ 3 + a * b ^ 2)) := by
  rw [Network.bailoutCost, (isLeast_C3 ha0 ha1 hb0 hb1).csInf_eq, C3_W, div_div, mul_comm]

/-! ### The corner `b = 1`, `a = 0` -/

theorem K2_boundary_zero : K2.bailoutCost 0 1 = 1 ∧ K2.bailoutCost 0 1 / K2.W = 1 / 2 := by
  have h1 := K2.bailoutCost_boundary_zero_le
  obtain ⟨s, hs, hc, h⟩ := K2.isLeast_boundary_zero.1
  have h2 := K2.one_le_of_unit K2_O 0 hs hc
  rw [h, ← Network.bailoutCost_boundary_zero] at h2
  rw [K2_W] at h1 ⊢
  have h3 : K2.bailoutCost 0 1 = 1 := by linarith
  exact ⟨h3, by rw [h3]⟩

theorem C3_boundary_zero : C3.bailoutCost 0 1 = 1 ∧ C3.bailoutCost 0 1 / C3.W = 1 / 3 := by
  have h1 := C3.bailoutCost_boundary_zero_netted_le C3_netted
  obtain ⟨s, hs, hc, h⟩ := C3.isLeast_boundary_zero.1
  have h2 := C3.one_le_of_unit C3_O 0 hs hc
  rw [h, ← Network.bailoutCost_boundary_zero] at h2
  rw [C3_W] at h1 ⊢
  have h3 : C3.bailoutCost 0 1 = 1 := by linarith
  exact ⟨h3, by rw [h3]⟩

end RogersVeraart
