module

public import RogersVeraart.SharpnessAndBoundary

/-!
# Solvent networks with outside assets and outside creditors

An `OpenNetwork` has interbank debts `L`, outside assets `e ≥ 0` and outside creditors `d ≥ 0`.
Bank `i` owes `c i = ∑ j, L i j + d i` in total, has claims `r i = ∑ j, L j i`, and is solvent when
everybody pays: `c i ≤ e i + r i`. The size of a bailout is measured against the total shortfall
`S = ∑ i, (c i - e i)⁺`, which is at most the interbank debt `W`.

* `exists_reduced` (Lemma 1): removing all surplus changes neither `c` nor `S` and does not make
  clearing easier.
* `isLeast_orderCost`, `orderCost_eq`, `tendsto_orderCost`, `bailoutCost_eq_iInf` (Lemma 2):
  equality solutions of the order programs, their cost, and `B = min_σ B_σ`.
* `pair_le_of_ge` (Theorem 1, `b ≤ a`) and `pair_le_of_le` (Theorem 2, `a ≤ b`): reverse pairs.
* `bailoutCost_two`, `isLUB_two_bank`: the exact three-phase constant for two banks.
* `isGreatest_phaseOne`, `balanced_survives_iff`: where the balanced constant is still exact.
* `phaseTwoThree_bounds`, `isLUB_boundary`: networks of every size in phases II and III and at `b =
  1`.

A finite-horizon score `val` is defined by its one-step recursion for the walk with transition
matrix
`P`, which is killed with probability `1 - ∑ j, P i j`.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped BigOperators

namespace RogersVeraart

/-- A zero-diagonal interbank network with outside assets `e` and outside creditors `d` in which
every bank is solvent if all debts are paid. -/
structure OpenNetwork (n : ℕ) where
  /-- `L i j` is the nominal debt from `i` to `j`. -/
  L : Fin n → Fin n → ℝ
  /-- Outside assets. -/
  e : Fin n → ℝ
  /-- Debts to outside creditors. -/
  d : Fin n → ℝ
  nonneg : ∀ i j, 0 ≤ L i j
  e_nonneg : ∀ i, 0 ≤ e i
  d_nonneg : ∀ i, 0 ≤ d i
  diag : ∀ i, L i i = 0
  solvent : ∀ i, ∑ j, L i j + d i ≤ e i + ∑ j, L j i

namespace OpenNetwork

variable {n : ℕ} (U : OpenNetwork n) {a b : ℝ}

/-- Total debt of a bank. -/
def c (i : Fin n) : ℝ := ∑ j, U.L i j + U.d i

/-- Interbank claims of a bank. -/
def r (i : Fin n) : ℝ := ∑ j, U.L j i

/-- Interbank debt of the whole network. -/
def W : ℝ := ∑ i, ∑ j, U.L i j

/-- Total shortfall `∑ (c i - e i)⁺`. -/
noncomputable def S : ℝ := ∑ i, max (U.c i - U.e i) 0

/-- Relative liabilities. Rows of banks without debts vanish. -/
noncomputable def P : Matrix (Fin n) (Fin n) ℝ := fun i j => U.L i j / U.c i

/-- The transpose of `P`. -/
noncomputable def Q : Matrix (Fin n) (Fin n) ℝ := U.Pᵀ

/-- Interbank funds received by `i` under payments `p`. -/
noncomputable def inflow (p : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, U.Q i j * p j

/-- The clearing operator. The haircut `a` applies to outside assets including the injection. -/
noncomputable def Phi (a b : ℝ) (s p : Fin n → ℝ) (i : Fin n) : ℝ :=
  if U.c i ≤ U.e i + s i + U.inflow p i then U.c i else a * (U.e i + s i) + b * U.inflow p i

/-- `s` clears: full payment is the only fixed point in the payment box. -/
def IsClearing (a b : ℝ) (s : Fin n → ℝ) : Prop :=
  ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ U.c i) → U.Phi a b s p = p → p = U.c

/-- The costs of nonnegative clearing injections. -/
def clearingCosts (a b : ℝ) : Set ℝ :=
  {t | ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ U.IsClearing a b s ∧ ∑ i, s i = t}

/-- The bailout cost. -/
noncomputable def bailoutCost (a b : ℝ) : ℝ := sInf (U.clearingCosts a b)

/-- No bank has a surplus when all debts are paid. -/
def IsReduced : Prop := ∀ i, U.e i + U.r i = U.c i

/-! ### Elementary facts -/

theorem c_nonneg (i : Fin n) : 0 ≤ U.c i :=
  add_nonneg (sum_nonneg fun j _ => U.nonneg i j) (U.d_nonneg i)

theorem r_nonneg (i : Fin n) : 0 ≤ U.r i := sum_nonneg fun j _ => U.nonneg j i

theorem L_le_c (i j : Fin n) : U.L i j ≤ U.c i :=
  (single_le_sum (f := fun j => U.L i j) (fun j _ => U.nonneg i j) (mem_univ j)).trans
    (le_add_of_nonneg_right (U.d_nonneg i))

theorem P_nonneg (i j : Fin n) : 0 ≤ U.P i j := div_nonneg (U.nonneg i j) (U.c_nonneg i)

theorem Q_apply (i j : Fin n) : U.Q i j = U.P j i := rfl

theorem Q_nonneg (i j : Fin n) : 0 ≤ U.Q i j := U.P_nonneg j i

theorem P_diag (i : Fin n) : U.P i i = 0 := by simp [P, U.diag]

theorem c_mul_P (i j : Fin n) : U.c i * U.P i j = U.L i j := by
  by_cases hi : U.c i = 0
  · have : U.L i j = 0 := le_antisymm (hi ▸ U.L_le_c i j) (U.nonneg i j)
    simp [hi, this]
  · simp only [P]; field_simp

theorem P_row_le (i : Fin n) : ∑ j, U.P i j ≤ 1 := by
  simp only [P, ← sum_div]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (U.d_nonneg i)) (U.c_nonneg i)

theorem Q_col_le (j : Fin n) : ∑ i, U.Q i j ≤ 1 := U.P_row_le j

/-- One step of the walk from the measure `c` gives the claims: `c P = r`. -/
theorem c_step (j : Fin n) : ∑ i, U.c i * U.P i j = U.r j :=
  sum_congr rfl fun i _ => U.c_mul_P i j

theorem inflow_c (i : Fin n) : U.inflow U.c i = U.r i := by
  rw [← U.c_step]; exact sum_congr rfl fun j _ => by rw [Q_apply, mul_comm]

theorem inflow_nonneg {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (i : Fin n) : 0 ≤ U.inflow p i :=
  sum_nonneg fun j _ => mul_nonneg (U.Q_nonneg i j) (hp j)

theorem inflow_mono {p q : Fin n → ℝ} (hpq : ∀ i, p i ≤ q i) (i : Fin n) :
    U.inflow p i ≤ U.inflow q i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpq j) (U.Q_nonneg i j)

theorem inflow_sub (p q : Fin n → ℝ) (i : Fin n) :
    U.inflow (fun j => p j - q j) i = U.inflow p i - U.inflow q i := by
  simp [inflow, mul_sub, sum_sub_distrib]

theorem inflow_add (p q : Fin n → ℝ) (i : Fin n) :
    U.inflow (fun j => p j + q j) i = U.inflow p i + U.inflow q i := by
  simp [inflow, mul_add, sum_add_distrib]

theorem inflow_smul (t : ℝ) (p : Fin n → ℝ) (i : Fin n) :
    U.inflow (fun j => t * p j) i = t * U.inflow p i := by
  simp only [inflow, mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem S_nonneg : 0 ≤ U.S := sum_nonneg fun _ _ => le_max_right _ _

/-- The shortfall is at most the interbank debt. -/
theorem S_le_W : U.S ≤ U.W := by
  rw [W, sum_comm]
  exact sum_le_sum fun i _ => max_le (by have := U.solvent i; rw [c]; linarith) (U.r_nonneg i)

theorem bddBelow_clearingCosts (a b : ℝ) : BddBelow (U.clearingCosts a b) :=
  ⟨0, by rintro t ⟨s, hs, -, rfl⟩; exact sum_nonneg fun i _ => hs i⟩

/-! ### Monotonicity and fixed points -/

/-- Raising recovery rates, receipts and payments raises the clearing operator. The second network
may have larger relative claims, larger outside assets, and the same total debts. -/
theorem Phi_mono {U V : OpenNetwork n} {a b a' b' : ℝ} (haa : a ≤ a') (ha1 : a' ≤ 1)
    (hb0 : 0 ≤ b) (hbb : b ≤ b') (hb1 : b' ≤ 1) {s p q : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hp : ∀ i, 0 ≤ p i) (hc : ∀ i, U.c i = V.c i) (he : ∀ i, U.e i = V.e i)
    (hf : ∀ i, U.inflow p i ≤ V.inflow q i) (i : Fin n) : U.Phi a b s p i ≤ V.Phi a' b' s q i := by
  have h1 := hf i
  have h0 := U.inflow_nonneg hp i
  have h3 := add_nonneg (U.e_nonneg i) (hs i)
  have h4 := mul_le_mul_of_nonneg_right haa h3
  have h5 := mul_le_mul hbb h1 h0 (hb0.trans hbb)
  have h6 := mul_le_mul_of_nonneg_right (haa.trans ha1) h3
  have h7 := mul_le_mul_of_nonneg_right (hbb.trans hb1) h0
  unfold Phi
  rw [← hc i, ← he i]
  split_ifs with h2 h3 h3
  · exact le_rfl
  · linarith
  · linarith
  · linarith

theorem Phi_nonneg (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) {s p : Fin n → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hp : ∀ i, 0 ≤ p i) (i : Fin n) : 0 ≤ U.Phi a b s p i := by
  unfold Phi; split_ifs
  exacts [U.c_nonneg i, add_nonneg (mul_nonneg ha0 (add_nonneg (U.e_nonneg i) (hs i)))
    (mul_nonneg hb0 (U.inflow_nonneg hp i))]

/-- Knaster–Tarski: a super-solution has a fixed point below it. -/
theorem exists_fixed_below (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {s v : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (hv : 0 ≤ v) (hPv : U.Phi a b s v ≤ v) :
    ∃ p, 0 ≤ p ∧ p ≤ v ∧ U.Phi a b s p = p := by
  have : Fact ((0 : Fin n → ℝ) ≤ v) := ⟨hv⟩
  have hm : ∀ {p q : Fin n → ℝ}, 0 ≤ p → p ≤ q → U.Phi a b s p ≤ U.Phi a b s q := fun hp hpq i =>
    Phi_mono le_rfl ha1 hb0 le_rfl hb1 hs hp (fun _ => rfl) (fun _ => rfl)
      (U.inflow_mono hpq) i
  let F : Set.Icc (0 : Fin n → ℝ) v →o Set.Icc (0 : Fin n → ℝ) v :=
    { toFun := fun p => ⟨U.Phi a b s p.1, fun i => U.Phi_nonneg ha0 hb0 hs p.2.1 i,
        (hm p.2.1 p.2.2).trans hPv⟩
      monotone' := fun p q hpq => hm p.2.1 hpq }
  exact ⟨(OrderHom.lfp F).1, (OrderHom.lfp F).2.1, (OrderHom.lfp F).2.2,
    congrArg Subtype.val (OrderHom.map_lfp F)⟩

/-- If the clearing operator of `U` lies below that of `V`, then every injection that clears `U`
clears `V`. -/
theorem IsClearing.of_le {U V : OpenNetwork n} {a b a' b' : ℝ} (ha0 : 0 ≤ a) (haa : a ≤ a')
    (ha1 : a' ≤ 1) (hb0 : 0 ≤ b) (hbb : b ≤ b') (hb1 : b' ≤ 1) (hc : ∀ i, U.c i = V.c i)
    {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hle : ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → ∀ i, U.Phi a b s p i ≤ V.Phi a' b' s p i)
    (h : U.IsClearing a b s) : V.IsClearing a' b' s := by
  intro p hp0 hp1 hf
  obtain ⟨q, hq0, hqp, hq⟩ := U.exists_fixed_below ha0 (haa.trans ha1) hb0 (hbb.trans hb1) hs
    (v := p) hp0 fun i => (hle p hp0 i).trans (congrFun hf i).le
  have h1 := h q hq0 (fun i => (hqp i).trans ((hp1 i).trans (hc i).ge)) hq
  funext i
  refine le_antisymm (hp1 i) ?_
  rw [← hc i, ← h1]; exact hqp i

/-- Higher recovery rates make clearing easier. -/
theorem IsClearing.mono_rates {a' b' : ℝ} (ha0 : 0 ≤ a) (haa : a ≤ a') (ha1 : a' ≤ 1) (hb0 : 0 ≤ b)
    (hbb : b ≤ b') (hb1 : b' ≤ 1) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (h : U.IsClearing a b s) :
    U.IsClearing a' b' s :=
  h.of_le ha0 haa ha1 hb0 hbb hb1 (fun _ => rfl) hs fun _ hp =>
    Phi_mono haa ha1 hb0 hbb hb1 hs hp (fun _ => rfl) (fun _ => rfl) fun _ => le_rfl

/-- Full payment is a fixed point. -/
theorem Phi_c {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) : U.Phi a b s U.c = U.c := by
  funext i
  have h1 := U.solvent i
  have h2 := hs i
  unfold Phi
  rw [ite_eq_left]
  rw [inflow_c, c, r]; linarith

/-- `s` clears iff the least fixed point is full payment. -/
theorem isClearing_iff_isLeast {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) :
    U.IsClearing a b s ↔
      IsLeast {p : Fin n → ℝ | 0 ≤ p ∧ p ≤ U.c ∧ U.Phi a b s p = p} U.c := by
  constructor
  · intro h
    exact ⟨⟨U.c_nonneg, le_rfl, U.Phi_c hs⟩, fun p hp => (h p hp.1 hp.2.1 hp.2.2).ge⟩
  · intro h p h0 h1 hf
    exact le_antisymm h1 (h.2 ⟨h0, h1, hf⟩)

/-- Injecting every shortfall clears, so the infimum is over a nonempty set. -/
theorem clearingCosts_nonempty (a b : ℝ) : U.S ∈ U.clearingCosts a b := by
  refine ⟨fun i => max (U.c i - U.e i) 0, fun i => le_max_right _ _, ?_, rfl⟩
  intro p hp0 _ hf
  funext i
  have h1 := congrFun hf i
  have h2 := U.inflow_nonneg hp0 i
  have h3 := le_max_left (U.c i - U.e i) 0
  unfold Phi at h1
  rw [ite_eq_left (by linarith)] at h1
  exact h1.symm

/-! ### Lemma 1: reduction to zero surplus -/

/-- Scaling factor of the claims of bank `i` in the reduction. -/
noncomputable def scale (i : Fin n) : ℝ := max (U.c i - U.e i) 0 / U.r i

theorem scale_nonneg (i : Fin n) : 0 ≤ U.scale i := div_nonneg (le_max_right _ _) (U.r_nonneg i)

theorem excess_le_r (i : Fin n) : max (U.c i - U.e i) 0 ≤ U.r i :=
  max_le (by have := U.solvent i; rw [c, r]; linarith) (U.r_nonneg i)

theorem scale_le_one (i : Fin n) : U.scale i ≤ 1 :=
  div_le_one_of_le₀ (U.excess_le_r i) (U.r_nonneg i)

theorem scale_mul_r (i : Fin n) : U.scale i * U.r i = max (U.c i - U.e i) 0 := by
  by_cases h : U.r i = 0
  · rw [h, mul_zero]; exact le_antisymm (le_max_right _ _) (h ▸ U.excess_le_r i)
  · exact div_mul_cancel₀ _ h

/-- The reduced network: surplus assets are dropped, and claims beyond the shortfall are
reassigned to outside creditors. -/
noncomputable def reduce : OpenNetwork n where
  L i j := U.L i j * U.scale j
  e i := min (U.e i) (U.c i)
  d i := U.c i - ∑ j, U.L i j * U.scale j
  nonneg i j := mul_nonneg (U.nonneg i j) (U.scale_nonneg j)
  e_nonneg i := le_min (U.e_nonneg i) (U.c_nonneg i)
  d_nonneg i := by
    have h1 : ∑ j, U.L i j * U.scale j ≤ ∑ j, U.L i j := sum_le_sum fun j _ =>
      mul_le_of_le_one_right (U.nonneg i j) (U.scale_le_one j)
    have h2 := U.d_nonneg i
    rw [c]; linarith
  diag i := by rw [U.diag, zero_mul]
  solvent i := by
    rw [add_sub_cancel, ← sum_mul, mul_comm]
    change U.c i ≤ min (U.e i) (U.c i) + U.scale i * U.r i
    rw [scale_mul_r]
    rcases le_total (U.e i) (U.c i) with h | h
    · rw [min_eq_left h]; linarith [le_max_left (U.c i - U.e i) 0]
    · rw [min_eq_right h]; linarith [le_max_right (U.c i - U.e i) 0]

theorem reduce_c (i : Fin n) : U.reduce.c i = U.c i := by
  change ∑ j, U.L i j * U.scale j + (U.c i - ∑ j, U.L i j * U.scale j) = _; ring

theorem reduce_r (i : Fin n) : U.reduce.r i = max (U.c i - U.e i) 0 := by
  change ∑ j, U.L j i * U.scale i = _
  rw [← sum_mul, mul_comm]; exact U.scale_mul_r i

theorem reduce_isReduced : U.reduce.IsReduced := by
  intro i
  rw [reduce_c, reduce_r]
  change min (U.e i) (U.c i) + _ = _
  rcases le_total (U.e i) (U.c i) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- In a reduced network the shortfall is the interbank debt. -/
theorem IsReduced.S_eq {U : OpenNetwork n} (h : U.IsReduced) : U.S = ∑ i, U.r i :=
  sum_congr rfl fun i _ => by
    rw [← h i, add_sub_cancel_left]; exact max_eq_left (U.r_nonneg i)

theorem reduce_S : U.reduce.S = U.S := by
  rw [U.reduce_isReduced.S_eq]; exact sum_congr rfl fun i _ => U.reduce_r i

/-- **Lemma 1.** The reduced network has zero surplus, the same debts and the same shortfall, and
every injection that clears it clears the original network. -/
theorem reduce_clearing (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (h : U.reduce.IsClearing a b s) : U.IsClearing a b s := by
  refine h.of_le ha0 le_rfl ha1 hb0 le_rfl hb1 U.reduce_c hs fun p hp i => ?_
  have h1 : U.reduce.inflow p i ≤ U.inflow p i := by
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hp j)
    change U.L j i * U.scale i / U.reduce.c j ≤ U.L j i / U.c j
    rw [reduce_c]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (U.nonneg j i) (U.scale_le_one i))
      (U.c_nonneg j)
  have h0 := U.reduce.inflow_nonneg hp i
  have hi := hs i
  have he : U.reduce.e i = min (U.e i) (U.c i) := rfl
  have h2 := min_le_left (U.e i) (U.c i)
  have h3 : 0 ≤ min (U.e i) (U.c i) := le_min (U.e_nonneg i) (U.c_nonneg i)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h2 (s i)) ha0
  have h5 := mul_le_mul_of_nonneg_left h1 hb0
  have h6 := mul_le_mul_of_nonneg_right ha1 (add_nonneg h3 hi)
  have h7 := mul_le_mul_of_nonneg_right hb1 h0
  unfold Phi
  rw [he, reduce_c]
  split_ifs with h8 h9 h9
  · exact le_rfl
  · linarith
  · linarith
  · linarith

theorem bailoutCost_le_reduce (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    U.bailoutCost a b ≤ U.reduce.bailoutCost a b := by
  refine le_csInf ⟨_, U.reduce.clearingCosts_nonempty a b⟩ ?_
  rintro t ⟨s, hs, hc, rfl⟩
  exact csInf_le (U.bddBelow_clearingCosts a b) ⟨s, hs, U.reduce_clearing ha0 ha1 hb0 hb1 hs hc,
      rfl⟩

/-! ### Zero surplus: `c` is an excessive measure -/

theorem IsReduced.r_le_c {U : OpenNetwork n} (h : U.IsReduced) (i : Fin n) : U.r i ≤ U.c i := by
  rw [← h i]; exact le_add_of_nonneg_left (U.e_nonneg i)

/-- **`c P ≤ c`**: in a reduced network the measure `c` is excessive for the payment walk. -/
theorem IsReduced.excessive {U : OpenNetwork n} (h : U.IsReduced) (j : Fin n) :
    ∑ i, U.c i * U.P i j ≤ U.c j := (U.c_step j).trans_le (h.r_le_c j)

/-- Cost weights: each unit of outside assets counts `1 - a`, each unit of claims `1 - b`. -/
def k (a b : ℝ) (i : Fin n) : ℝ := (1 - a) * U.c i - (b - a) * U.r i

theorem IsReduced.k_eq {U : OpenNetwork n} (h : U.IsReduced) (a b : ℝ) (i : Fin n) :
    U.k a b i = U.c i - a * U.e i - b * U.r i := by
  rw [k, ← h i]; ring

/-! ### Order programs and equality solutions -/

/-- `Q` restricted to a set `D` of banks, padded by zero. -/
noncomputable def Qres (D : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ∈ D ∧ j ∈ D then U.Q i j else 0

/-- The suffix resolvent `(I - b Q_D)⁻¹` (identity outside `D`). -/
noncomputable def res (b : ℝ) (D : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - b • U.Qres D)⁻¹

/-- The matrix `H`, upper triangular in the order `σ`. -/
noncomputable def H (b : ℝ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if σ i ≤ σ j then
    (U.Qres (Network.suffix σ i) * U.res b (Network.suffix σ i)) i j else 0

/-- The constraint matrix `A = I + a H` of the order LP. -/
noncomputable def A (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  1 + a • U.H b σ

/-- The right-hand side `h = H k` of the order program. -/
noncomputable def h (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Fin n → ℝ := U.H b σ *ᵥ U.k a b

/-- The equality solution `s* = A⁻¹ h`. -/
noncomputable def sStar (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  (U.A a b σ)⁻¹ *ᵥ U.h a b σ

/-- The order cost `B_σ`, the total of the equality solution. -/
noncomputable def orderCost (a b : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ := ∑ i, U.sStar a b σ i

theorem Qres_nonneg (D : Finset (Fin n)) (i j : Fin n) : 0 ≤ U.Qres D i j := by
  unfold Qres; split_ifs
  exacts [U.Q_nonneg i j, le_rfl]

theorem Qres_col_le (D : Finset (Fin n)) (j : Fin n) : ∑ i, U.Qres D i j ≤ 1 := by
  refine (sum_le_sum fun i _ => ?_).trans (U.Q_col_le j)
  unfold Qres; split_ifs
  exacts [le_rfl, U.Q_nonneg i j]

/-- The suffix systems are invertible. -/
theorem isUnit_res (hb0 : 0 ≤ b) (hb1 : b < 1) (D : Finset (Fin n)) :
    IsUnit (1 - b • U.Qres D) :=
  isUnit_one_sub (U.Qres_nonneg D) (U.Qres_col_le D) hb0 hb1

/-- The suffix resolvents are nonnegative. -/
theorem res_nonneg (hb0 : 0 ≤ b) (hb1 : b < 1) (D : Finset (Fin n)) (i j : Fin n) :
    0 ≤ U.res b D i j :=
  inv_one_sub_nonneg (U.Qres_nonneg D) (U.Qres_col_le D) hb0 hb1 i j

theorem H_nonneg (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    0 ≤ U.H b σ i j := by
  unfold H; split_ifs
  · rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (U.Qres_nonneg _ i k) (U.res_nonneg hb0 hb1 _ k j)
  · exact le_rfl

/-- `H` is upper triangular in the order `σ`. -/
theorem H_eq_zero (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : σ j < σ i) :
    U.H b σ i j = 0 := by simp [H, not_le.2 hij]

theorem A_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    U.A a b σ i j = (if i = j then 1 else 0) + a * U.H b σ i j := by
  simp [A, Matrix.one_apply]

/-- `A` is invertible: it is triangular with diagonal at least one. -/
theorem isUnit_A (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    IsUnit (U.A a b σ) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hT : ((U.A a b σ).submatrix σ.symm σ.symm).BlockTriangular id := by
    intro i j hij
    have hij' : j < i := hij
    rw [Matrix.submatrix_apply, A_apply, H_eq_zero _ _ (by simpa using hij'),
      ite_eq_right (fun h => hij'.ne (σ.symm.injective h).symm)]
    simp
  rw [← Matrix.det_submatrix_equiv_self σ.symm, Matrix.det_of_isUpperTriangular hT]
  refine (prod_pos fun i _ => ?_).ne'.isUnit
  rw [Matrix.submatrix_apply, A_apply, ite_eq_left rfl]
  linarith [mul_nonneg ha (U.H_nonneg hb0 hb1 σ (σ.symm i) (σ.symm i))]

/-! ### Hypothetical Network.suffix shortfalls -/

/-- The shortfall vector when all banks in `D` default and all others pay in full. -/
noncomputable def short (a b : ℝ) (D : Finset (Fin n)) (s : Fin n → ℝ) : Fin n → ℝ :=
  U.res b D *ᵥ fun j => if j ∈ D then U.k a b j - a * s j else 0

theorem short_eq (hb0 : 0 ≤ b) (hb1 : b < 1) (D : Finset (Fin n)) (s : Fin n → ℝ) (j : Fin n) :
    U.short a b D s j = (if j ∈ D then U.k a b j - a * s j else 0)
      + b * ∑ l, U.Qres D j l * U.short a b D s l := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (U.isUnit_res hb0 hb1 D)
  have h1 : (1 - b • U.Qres D) *ᵥ U.short a b D s
      = fun j => if j ∈ D then U.k a b j - a * s j else 0 := by
    rw [short, res, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h2 := congrFun h1 j
  rw [one_sub_mulVec] at h2
  linarith

theorem short_off (hb0 : 0 ≤ b) (hb1 : b < 1) {D : Finset (Fin n)} (s : Fin n → ℝ) {j : Fin n}
    (hj : j ∉ D) : U.short a b D s j = 0 := by
  rw [U.short_eq hb0 hb1]; simp [Qres, hj]

theorem Qres_sum {D : Finset (Fin n)} {x : Fin n → ℝ} (hx : ∀ j, j ∉ D → x j = 0) {i : Fin n}
    (hi : i ∈ D) : ∑ l, U.Qres D i l * x l = U.inflow x i := by
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ D
  · simp [Qres, hi, hl]
  · simp [hx l hl]

theorem short_on (hb0 : 0 ≤ b) (hb1 : b < 1) {D : Finset (Fin n)} (s : Fin n → ℝ) {j : Fin n}
    (hj : j ∈ D) : U.short a b D s j = U.k a b j - a * s j
      + b * U.inflow (U.short a b D s) j := by
  have := U.short_eq (a := a) hb0 hb1 D s j
  rwa [U.Qres_sum (fun j hj => U.short_off hb0 hb1 s hj) hj, ite_eq_left hj] at this

/-- The solvency test at `i` against the suffix `D_i` is the LP row of `i`. -/
theorem inflow_short (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
    (i : Fin n) : U.inflow (U.short a b (Network.suffix σ i) s) i
        = U.h a b σ i - a * (U.H b σ *ᵥ s) i := by
  have hi : i ∈ Network.suffix σ i := by simp [Network.suffix]
  rw [← U.Qres_sum (fun j hj => U.short_off hb0 hb1 s hj) hi]
  have h1 : ∑ l, U.Qres (Network.suffix σ i) i l * U.short a b (Network.suffix σ i) s l
      = ((U.Qres (Network.suffix σ i) * U.res b (Network.suffix σ i)) *ᵥ
          fun j => if j ∈ Network.suffix σ i then U.k a b j - a * s j else 0) i := by
    rw [← Matrix.mulVec_mulVec]; rfl
  rw [h1]
  simp only [h, Matrix.mulVec, dotProduct, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : σ i ≤ σ j
  · simp only [H, Network.suffix, mem_filter, mem_univ, true_and, hj, ite_true]; ring
  · simp [H, Network.suffix, hj]

theorem A_mulVec (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) (i : Fin n) :
    (U.A a b σ *ᵥ s) i = s i + a * (U.H b σ *ᵥ s) i := by
  simp [A, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- LP feasibility at row `i` is the solvency test of bank `i`. -/
theorem row_iff (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) (i : Fin n) :
    U.h a b σ i ≤ (U.A a b σ *ᵥ s) i ↔ U.inflow (U.short a b (Network.suffix σ i) s) i ≤ s i := by
  rw [U.inflow_short hb0 hb1, A_mulVec]
  constructor <;> intro h <;> linarith

theorem A_sStar (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    U.A a b σ *ᵥ U.sStar a b σ = U.h a b σ := by
  rw [sStar, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 (U.isUnit_A ha hb0 hb1 σ)), Matrix.one_mulVec]

theorem sStar_eq (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    U.sStar a b σ i = U.inflow (U.short a b (Network.suffix σ i) (U.sStar a b σ)) i := by
  have h1 := congrFun (U.A_sStar ha hb0 hb1 σ) i
  rw [A_mulVec] at h1
  rw [U.inflow_short hb0 hb1]; linarith

/-! ### Backward induction -/

/-- One backward step: adding bank `i` to a suffix `D'` with shortfalls in `[0, c]`, at equality in
the
solvency test of `i`, keeps the shortfalls in `[0, c]` and the injection nonnegative. -/
theorem backward_step (hU : U.IsReduced) (hb0 : 0 ≤ b) (hb1 : b < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {D D' : Finset (Fin n)} {i : Fin n} (hi : i ∉ D') (hD : ∀ j, j ∈ D ↔ j = i ∨ j ∈ D')
    {s : Fin n → ℝ} (hs' : ∀ j ∈ D', 0 ≤ s j)
    (hx' : ∀ j, 0 ≤ U.short a b D' s j ∧ U.short a b D' s j ≤ U.c j)
    (hsi : s i = U.inflow (U.short a b D s) i) :
    0 ≤ s i ∧ ∀ j, 0 ≤ U.short a b D s j ∧ U.short a b D s j ≤ U.c j := by
  classical
  set x := U.short a b D s with hxdef
  set x' := U.short a b D' s with hx'def
  have hiD : i ∈ D := (hD i).2 (Or.inl rfl)
  -- response of the later shortfalls to a unit shortfall of `i`
  obtain ⟨z, hzi, hzon, hzoff⟩ : ∃ z : Fin n → ℝ, z i = 1 ∧
      (∀ j ∈ D', z j = b * U.inflow z j) ∧ ∀ j, j ≠ i → j ∉ D' → z j = 0 := by
    set g : Fin n → ℝ := fun j => if j ∈ D' then b * U.Q j i else 0
    set y := U.res b D' *ᵥ g with hy
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 (U.isUnit_res hb0 hb1 D')
    have h1 : (1 - b • U.Qres D') *ᵥ y = g := by
      rw [hy, res, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    have h2 : ∀ j, y j = g j + b * ∑ l, U.Qres D' j l * y l := fun j => by
      have := congrFun h1 j
      rw [one_sub_mulVec] at this; linarith
    have hyoff : ∀ j, j ∉ D' → y j = 0 := fun j hj => by rw [h2]; simp [g, Qres, hj]
    refine ⟨fun j => (if j = i then 1 else 0) + y j, by simp [hyoff i hi], fun j hj => ?_,
      fun j hj hj' => by simp [hj, hyoff j hj']⟩
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    have h3 := h2 j
    rw [U.Qres_sum hyoff hj] at h3
    have h4 : U.inflow (fun l => if l = i then (1 : ℝ) else 0) j = U.Q j i := by simp [inflow]
    simp only [ite_eq_right hji]
    rw [U.inflow_add, h4, zero_add, h3]
    simp only [g, ite_eq_left hj]; ring
  have hz0 : ∀ j, 0 ≤ z j := nonneg_of_super U.Q_nonneg U.Q_col_le hb0 hb1 z fun j => by
    by_cases hj : j ∈ D'
    · exact Or.inr (hzon j hj).ge
    · by_cases hji : j = i
      · left; rw [hji, hzi]; exact zero_le_one
      · left; rw [hzoff j hji hj]
  have hx'off : ∀ j, j ∉ D' → x' j = 0 := fun j hj => U.short_off hb0 hb1 s hj
  have hx'on : ∀ j ∈ D', x' j = U.k a b j - a * s j + b * U.inflow x' j :=
    fun j hj => U.short_on hb0 hb1 s hj
  have hxoff : ∀ j, j ∉ D → x j = 0 := fun j hj => U.short_off hb0 hb1 s hj
  have hxon : ∀ j ∈ D, x j = U.k a b j - a * s j + b * U.inflow x j :=
    fun j hj => U.short_on hb0 hb1 s hj
  -- decomposition `x = x' + x i • z`
  have hdec : ∀ j, x j = x' j + x i * z j := by
    have hE : ∀ j, (x j - (x' j + x i * z j) = 0) ∨
        x j - (x' j + x i * z j) = b * U.inflow (fun l => x l - (x' l + x i * z l)) j := by
      intro j
      by_cases hj : j ∈ D'
      · right
        rw [U.inflow_sub, U.inflow_add, U.inflow_smul, hxon j ((hD j).2 (Or.inr hj)),
          hx'on j hj, hzon j hj]
        ring
      · left
        by_cases hji : j = i
        · subst hji; rw [hzi, hx'off _ hj]; ring
        · rw [hxoff j (fun h => ((hD j).1 h).elim hji hj), hx'off j hj, hzoff j hji hj]; ring
    have h1 := nonneg_of_super U.Q_nonneg U.Q_col_le hb0 hb1
      (fun j => x j - (x' j + x i * z j))
      fun j => (hE j).elim (fun h => Or.inl h.ge) (fun h => Or.inr h.ge)
    have h2 := nonneg_of_super U.Q_nonneg U.Q_col_le hb0 hb1
      (fun j => (x' j + x i * z j) - x j) fun j => by
        rcases hE j with h | h
        · left; linarith
        · right
          have := U.inflow_sub (fun l => x' l + x i * z l) x j
          have h' := U.inflow_sub x (fun l => x' l + x i * z l) j
          change b * U.inflow (fun l => x' l + x i * z l - x l) j ≤ _
          rw [this]; rw [h'] at h; linarith
    intro j; linarith [h1 j, h2 j]
  -- even with zero payment of `i` the later payments are nonnegative
  have hstar : ∀ j, x' j + U.c i * z j ≤ U.c j := by
    have := nonneg_of_super U.Q_nonneg U.Q_col_le hb0 hb1
      (fun j => U.c j - (x' j + U.c i * z j)) fun j => by
        by_cases hj : j ∈ D'
        · right
          change b * U.inflow (fun l => U.c l - (x' l + U.c i * z l)) j ≤ _
          rw [U.inflow_sub, U.inflow_add, U.inflow_smul, U.inflow_c, hx'on j hj, hzon j hj]
          have h1 := mul_nonneg ha0 (hs' j hj)
          have h2 := mul_nonneg ha0 (U.e_nonneg j)
          rw [hU.k_eq]; linarith
        · left
          by_cases hji : j = i
          · subst hji; rw [hzi, hx'off _ hj]; simp
          · rw [hx'off j hj, hzoff j hji hj]; simpa using U.c_nonneg j
    intro j; linarith [this j]
  set α := U.inflow x' i with hα
  set γ := U.inflow z i with hγ
  have hα0 : 0 ≤ α := U.inflow_nonneg (fun j => (hx' j).1) i
  have hγ0 : 0 ≤ γ := U.inflow_nonneg hz0 i
  have hαγ : α + U.c i * γ ≤ U.r i := by
    have := U.inflow_mono hstar i
    rwa [U.inflow_add, U.inflow_smul, U.inflow_c] at this
  -- mass balance: `γ ≤ 1`
  have hγ1 : γ ≤ 1 := by
    have h1 : ∑ j, U.inflow z j ≤ ∑ j, z j := by
      simp only [inflow]
      rw [sum_comm]
      refine sum_le_sum fun l _ => ?_
      rw [← sum_mul]; exact mul_le_of_le_one_left (hz0 l) (U.Q_col_le l)
    have h2 : ∀ j, z j + (if j = i then γ else 0) ≤ U.inflow z j + if j = i then 1 else 0 := by
      intro j
      have h0 := U.inflow_nonneg hz0 j
      by_cases hji : j = i
      · subst hji; simp [hzi, add_comm, ← hγ]
      · simp only [ite_eq_right hji, add_zero]
        by_cases hj : j ∈ D'
        · rw [hzon j hj]; nlinarith
        · rw [hzoff j hji hj]; exact h0
    have h3 := sum_le_sum fun j (_ : j ∈ univ) => h2 j
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h3
    linarith
  have hQx : U.inflow x i = α + x i * γ := by
    have : U.inflow x i = U.inflow (fun j => x' j + x i * z j) i := by
      congr 1; funext j; exact hdec j
    rw [this, U.inflow_add, U.inflow_smul]
  have hxi : x i = U.k a b i + (b - a) * (α + x i * γ) := by
    have := hxon i hiD
    rw [hsi, hQx] at this
    linarith
  have hO := U.c_nonneg i
  have hden : 0 < 1 - (b - a) * γ := by
    rcases le_total a b with h | h
    · nlinarith
    · nlinarith
  have hxi' : x i * (1 - (b - a) * γ) = U.k a b i + (b - a) * α := by linarith
  have hOγ : 0 ≤ U.c i * γ := mul_nonneg hO hγ0
  have hαr : α ≤ U.r i := by linarith
  have hrc := hU.r_le_c i
  have hr0 := U.r_nonneg i
  have hx0 : 0 ≤ x i := by
    refine nonneg_of_mul_nonneg_left ?_ hden
    rw [hxi', k]
    rcases le_total a b with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h) hα0, mul_nonneg (sub_nonneg.2 hb1.le) hO,
        mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hrc)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hαr), mul_nonneg (sub_nonneg.2 ha1) hO]
  have hx1 : x i ≤ U.c i := by
    refine le_of_mul_le_mul_right ?_ hden
    rw [hxi', k]
    rcases le_total a b with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hαγ), mul_nonneg ha0 hO]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg hα0 hOγ), mul_nonneg hb0 hO,
        mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hrc)]
  refine ⟨?_, fun j => ⟨?_, ?_⟩⟩
  · rw [hsi, hQx]; positivity
  · rw [hdec j]; exact add_nonneg (hx' j).1 (mul_nonneg hx0 (hz0 j))
  · rw [hdec j]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hx1 (hz0 j)) _).trans (hstar j)

theorem sStar_backward (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (m k : ℕ) (hk : n ≤ k + m) :
    (∀ j ∈ Network.tail σ k, 0 ≤ U.sStar a b σ j) ∧
    ∀ j, 0 ≤ U.short a b (Network.tail σ k) (U.sStar a b σ) j ∧
      U.short a b (Network.tail σ k) (U.sStar a b σ) j ≤ U.c j := by
  induction m generalizing k with
  | zero =>
    have hE : ∀ j, j ∉ Network.tail σ k := fun j => by
      simp only [Network.tail, mem_filter, mem_univ, true_and]; have := (σ j).isLt; omega
    refine ⟨fun j hj => absurd hj (hE j), fun j => ?_⟩
    rw [U.short_off hb0 hb1 _ (hE j)]; exact ⟨le_rfl, U.c_nonneg j⟩
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (k + 1) (by omega)
    by_cases hkn : k < n
    · set i := σ.symm ⟨k, hkn⟩ with hidef
      have hσi : (σ i : ℕ) = k := by simp [hidef]
      have hD : ∀ j, j ∈ Network.tail σ k ↔ j = i ∨ j ∈ Network.tail σ (k + 1) := by
        intro j
        have : j = i ↔ (σ j : ℕ) = k := by
          rw [← hσi, ← Fin.ext_iff, σ.injective.eq_iff]
        rw [this]; simp only [Network.tail, mem_filter, mem_univ, true_and]; omega
      have hi : i ∉ Network.tail σ (k + 1) := by simp [Network.tail, hσi]
      have hst := U.sStar_eq ha0 hb0 hb1 σ i
      rw [← Network.tail_eq_suffix, hσi] at hst
      obtain ⟨h1, h2⟩ := U.backward_step hU hb0 hb1 ha0 ha1 hi hD ih1 ih2 hst
      exact ⟨fun j hj => ((hD j).1 hj).elim (fun h => h ▸ h1) (ih1 j), h2⟩
    · have hE : Network.tail σ k = Network.tail σ (k + 1) := by
        ext j; simp only [Network.tail, mem_filter, mem_univ, true_and]; have := (σ j).isLt; omega
      rw [hE]; exact ⟨ih1, ih2⟩

/-- The equality solution is nonnegative. -/
theorem sStar_nonneg (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : 0 ≤ U.sStar a b σ i :=
  (U.sStar_backward hU ha0 ha1 hb0 hb1 σ n 0 (by omega)).1 i (by simp [Network.tail])

/-- Suffix shortfalls lie in `[0, c]`; equivalently, the hypothetical suffix payments
`c - short` lie in `[0, c]`. -/
theorem short_sStar_bounds (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    0 ≤ U.short a b (Network.suffix σ i) (U.sStar a b σ) j ∧
      U.short a b (Network.suffix σ i) (U.sStar a b σ) j ≤ U.c j := by
  rw [← Network.tail_eq_suffix]
  exact (U.sStar_backward hU ha0 ha1 hb0 hb1 σ n _ (by omega)).2 j

/-- **The equality solution clears**: every fixed point in the payment box is full. -/
theorem sStar_clearing (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) : U.IsClearing a b (U.sStar a b σ) := by
  intro p _ hp1 hfix
  set s := U.sStar a b σ
  have hcase : ∀ j, p j = U.c j ∨ p j = a * (U.e j + s j) + b * U.inflow p j := fun j => by
    have := congrFun hfix j
    unfold Phi at this
    split_ifs at this
    exacts [Or.inl this.symm, Or.inr this.symm]
  have key : ∀ k : ℕ, ∀ i, (σ i : ℕ) = k → p i = U.c i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      set x := U.short a b (Network.suffix σ i) s with hx
      have hb := U.short_sStar_bounds hU ha0 ha1 hb0 hb1 σ i
      have hu : ∀ j, 0 ≤ p j - (U.c j - x j) :=
        nonneg_of_super U.Q_nonneg U.Q_col_le hb0 hb1 _ fun j => by
          by_cases hj : j ∈ Network.suffix σ i
          · rcases hcase j with h | h
            · left; rw [h]; linarith [(hb j).1]
            · right
              change b * U.inflow (fun l => p l - (U.c l - x l)) j ≤ _
              rw [U.inflow_sub, U.inflow_sub, U.inflow_c]
              have := U.short_on (a := a) hb0 hb1 s hj
              rw [← hx, hU.k_eq] at this
              linarith
          · left
            have hlt : (σ j : ℕ) < k := by
              rw [← hik]; simpa [Network.suffix] using hj
            rw [ih _ hlt j rfl, hx, U.short_off hb0 hb1 s hj]; simp
      have h1 : U.r i - U.inflow x i ≤ U.inflow p i := by
        have := U.inflow_mono (p := fun j => U.c j - x j) (q := p)
          (fun j => by linarith [hu j]) i
        rwa [U.inflow_sub, U.inflow_c] at this
      have h2 := U.sStar_eq ha0 hb0 hb1 σ i
      have h4 := hU i
      have h3 := congrFun hfix i
      unfold Phi at h3
      rw [ite_eq_left (by linarith)] at h3
      exact h3.symm
  funext i; exact key _ i rfl

/-- If `s` clears, then in every nonempty set `D` some bank passes the solvency test against the
all-default system on `D`. -/
theorem exists_test (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (hc : U.IsClearing a b s) (D : Finset (Fin n))
    (hD : D.Nonempty) : ∃ i ∈ D, U.inflow (U.short a b D s) i ≤ s i := by
  by_contra hcon
  push Not at hcon
  set x := U.short a b D s with hx
  set p : Fin n → ℝ := fun j => U.c j - x j with hp
  have hon : ∀ j ∈ D, p j = a * (U.e j + s j) + b * U.inflow p j := fun j hj => by
    have := U.short_on (a := a) hb0 hb1 s hj
    rw [← hx, hU.k_eq] at this
    rw [hp, U.inflow_sub, U.inflow_c]; linarith
  have hoff : ∀ j, j ∉ D → p j = U.c j := fun j hj => by
    simp [hp, hx, U.short_off hb0 hb1 s hj]
  have hp0 : ∀ j, 0 ≤ p j := nonneg_of_super U.Q_nonneg U.Q_col_le hb0 hb1 p fun j => by
    by_cases hj : j ∈ D
    · right
      change b * U.inflow p j ≤ p j
      rw [hon j hj]; linarith [mul_nonneg ha0 (add_nonneg (U.e_nonneg j) (hs j))]
    · left; rw [hoff j hj]; exact U.c_nonneg j
  have hfail : ∀ j ∈ D, U.e j + s j + U.inflow p j < U.c j := fun j hj => by
    rw [hp, U.inflow_sub, U.inflow_c]; linarith [hcon j hj, hU j]
  have hlt : ∀ j ∈ D, p j < U.c j := fun j hj => by
    have h1 := hfail j hj
    have h2 := U.inflow_nonneg hp0 j
    have h3 := mul_le_mul_of_nonneg_right ha1 (add_nonneg (U.e_nonneg j) (hs j))
    have h4 := mul_le_mul_of_nonneg_right hb1.le h2
    rw [hon j hj]; linarith
  have hle : ∀ j, p j ≤ U.c j := fun j => by
    by_cases hj : j ∈ D
    exacts [(hlt j hj).le, (hoff j hj).le]
  have hPhi : U.Phi a b s p ≤ p := fun j => by
    by_cases hj : j ∈ D
    · unfold Phi; rw [ite_eq_right (not_le.2 (hfail j hj))]; exact (hon j hj).ge
    · rw [hoff j hj]
      calc U.Phi a b s p j ≤ U.Phi a b s U.c j := Phi_mono le_rfl ha1 hb0 le_rfl hb1.le hs
            hp0 (fun _ => rfl) (fun _ => rfl) (U.inflow_mono hle) j
        _ = U.c j := congrFun (U.Phi_c hs) j
  obtain ⟨q, hq0, hqp, hqf⟩ := U.exists_fixed_below ha0 ha1 hb0 hb1.le hs hp0 hPhi
  have hqO := hc q hq0 (fun j => (hqp j).trans (hle j)) hqf
  obtain ⟨j, hj⟩ := hD
  have := hqp j
  rw [hqO] at this
  exact absurd this (not_le.2 (hlt j hj))

/-- **Converse**: every nonnegative clearing bailout is feasible for the LP of some order. -/
theorem exists_order_of_clearing (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1)
    {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (hc : U.IsClearing a b s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, U.h a b σ i ≤ (U.A a b σ *ᵥ s) i := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, fun i => i.elim0⟩
  have hex : ∀ D : Finset (Fin n), ∃ i, D.Nonempty → i ∈ D ∧ U.inflow (U.short a b D s) i ≤ s i :=
      by
    intro D
    by_cases hD : D.Nonempty
    · obtain ⟨i, hi⟩ := U.exists_test hU ha0 ha1 hb0 hb1 hs hc D hD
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
    · exact hgone l k h (by have :=
        (hnxt _ (hne k)).1; rwa [show nxt (D l) = nxt (D k) from hkl.symm])
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj)
  have hπ : ∀ k, π k = nxt (D k) := fun k => rfl
  refine ⟨π.symm, fun i => ?_⟩
  rw [U.row_iff hb0 hb1]
  obtain ⟨k, rfl⟩ := π.surjective i
  have hsuf : Network.suffix π.symm (π k) = D k := by
    symm
    refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨l, rfl⟩ := π.surjective j
      simp only [Network.suffix, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      by_contra hlt
      exact hgone l k (not_le.1 hlt) (hπ l ▸ hj)
    · rw [hcard k k.isLt.le]
      have : Network.suffix π.symm (π k) = (univ.filter fun l => k ≤ l).map π.toEmbedding := by
        ext j; obtain ⟨l, rfl⟩ := π.surjective j; simp [Network.suffix]
      rw [this, card_map]
      have : (univ.filter fun l => k ≤ l) = Finset.Ici k := by ext; simp
      rw [this, Fin.card_Ici]
  rw [hsuf, hπ]
  exact (hnxt _ (hne k)).2

/-! ### The dual certificate -/

/-- The dual vector `y = (Aᵀ)⁻¹ 1`. -/
noncomputable def dualY (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  (U.A a b σ)ᵀ⁻¹ *ᵥ fun _ => 1

/-- The record functional `f = Hᵀ y`. -/
noncomputable def dualF (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  (U.H b σ)ᵀ *ᵥ U.dualY a b σ

theorem At_dualY (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    (U.A a b σ)ᵀ *ᵥ U.dualY a b σ = fun _ => 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (U.isUnit_A ha hb0 hb1 σ)
  rw [dualY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (by rwa [Matrix.det_transpose]),
    Matrix.one_mulVec]

/-- `y = 1 - a f`. -/
theorem dualY_eq (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    U.dualY a b σ i = 1 - a * U.dualF a b σ i := by
  have h1 := congrFun (U.At_dualY ha hb0 hb1 σ) i
  have h2 : (U.A a b σ)ᵀ = 1 + a • (U.H b σ)ᵀ := by simp [A]
  rw [h2, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  rw [dualF]; linarith

/-- `f = (I + a Hᵀ)⁻¹ Hᵀ 1`. -/
theorem dualF_eq (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    U.dualF a b σ = (1 + a • (U.H b σ)ᵀ)⁻¹ *ᵥ ((U.H b σ)ᵀ *ᵥ fun _ => 1) := by
  have h2 : (U.A a b σ)ᵀ = 1 + a • (U.H b σ)ᵀ := by simp [A]
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (U.isUnit_A ha hb0 hb1 σ)
  rw [← Matrix.det_transpose, h2] at hu
  have h3 : (1 + a • (U.H b σ)ᵀ) *ᵥ U.dualF a b σ = (U.H b σ)ᵀ *ᵥ fun _ => 1 := by
    have h4 : (fun _ => (1 : ℝ)) = U.dualY a b σ + a • U.dualF a b σ := by
      funext i; simp [U.dualY_eq ha hb0 hb1]
    rw [h4, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, ← dualF]
  rw [← h3, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-- Discounted weight of paths `x → i` staying weakly above `i` after leaving `x`. -/
noncomputable def descent (b : ℝ) (σ : Equiv.Perm (Fin n)) (i x : Fin n) : ℝ :=
  U.P x i + b * ∑ y, U.P x y * U.H b σ i y

theorem H_eq_descent (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) {i x : Fin n}
    (hix : σ i ≤ σ x) : U.H b σ i x = U.descent b σ i x := by
  set M := U.Qres (Network.suffix σ i) with hM
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (U.isUnit_res hb0 hb1 (Network.suffix σ i))
  have h1 : M * U.res b (Network.suffix σ i) = M + b • (M * U.res b (Network.suffix σ i) * M) := by
    have h2 : U.res b (Network.suffix σ i) * (1 - b • M) = 1 := Matrix.nonsing_inv_mul _ hu
    have h3 : M * (U.res b (Network.suffix σ i) * (1 - b • M)) = M := by rw [h2, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc, sub_eq_iff_eq_add] at h3
    exact h3
  have h4 := congrFun (congrFun h1 i) x
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply (M := M * _)] at h4
  have h5 : U.H b σ i x = (M * U.res b (Network.suffix σ i)) i x := by
      simp only [H, ite_eq_left hix, hM]
  rw [h5, h4, descent, smul_eq_mul]
  congr 1
  · simp [hM, Qres, Network.suffix, hix, Q_apply]
  · congr 1
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : σ i ≤ σ y
    · simp only [H, hM, Qres, Network.suffix, mem_filter, mem_univ, hix, hy, Q_apply, and_self,
        ite_true]
      ring
    · simp [H, hy, hM, Qres, Network.suffix]

/-- The record functional with running minimum `m` and current state `x`. -/
noncomputable def recU (a b : ℝ) (σ : Equiv.Perm (Fin n)) (m x : Fin n) : ℝ :=
  ∑ i, if σ i ≤ σ m then U.dualY a b σ i * U.descent b σ i x else 0

theorem recU_diag (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    U.recU a b σ x x = U.dualF a b σ x := by
  simp only [recU, dualF, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [U.H_eq_descent hb0 hb1 σ h]; ring
  · rw [U.H_eq_zero σ (not_le.1 h)]; simp

/-- **The record equation**: the dual solution satisfies the infinite-horizon score recursion. -/
theorem recU_rec (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (m x : Fin n) :
    U.recU a b σ m x = ∑ y, U.P x y *
      (if σ y ≤ σ m then 1 + (b - a) * U.recU a b σ y y else b * U.recU a b σ m y) := by
  have h1 : ∀ y, ∑ i, (if σ i ≤ σ m then U.dualY a b σ i * U.H b σ i y else 0)
      = if σ y ≤ σ m then U.dualF a b σ y else U.recU a b σ m y := by
    intro y
    split_ifs with hy
    · simp only [dualF, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · ring
      · rw [U.H_eq_zero σ (hy.trans_lt (not_le.1 hi))]; simp
    · refine sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [U.H_eq_descent hb0 hb1 σ (hi.trans (not_le.1 hy).le)]
      · rfl
  have h2 : U.recU a b σ m x = ∑ y, (U.P x y * (if σ y ≤ σ m then U.dualY a b σ y else 0)
      + b * (U.P x y * ∑ i, (if σ i ≤ σ m then U.dualY a b σ i * U.H b σ i y else 0))) := by
    rw [sum_add_distrib, ← mul_sum]
    simp only [mul_sum (s := univ) (f := fun i => ite _ _ _)]
    rw [sum_comm, mul_sum, ← sum_add_distrib, recU]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [descent, mul_add, mul_sum, mul_sum, mul_sum, mul_comm (U.P x i)]
      congr 1
      exact sum_congr rfl fun y _ => by ring
    · simp
  rw [h2]
  refine sum_congr rfl fun y _ => ?_
  rw [h1]
  split_ifs with hy
  · rw [U.dualY_eq ha hb0 hb1, U.recU_diag hb0 hb1]; ring
  · ring

/-! ### Finite-horizon limits and bounds -/

/-- Expected record score of `T` steps of the killed walk from state `x`, where `m` holds the
running
minimum in the order `σ`. A step to `y` with `σ y ≤ σ m` is a record: it scores one, and later
scores
are multiplied by `b - a`. Other steps multiply later scores by `b`. -/
noncomputable def val (a b : ℝ) (σ : Equiv.Perm (Fin n)) : ℕ → Fin n → Fin n → ℝ
  | 0, _, _ => 0
  | T + 1, m, x => ∑ y, U.P x y *
      (if σ y ≤ σ m then 1 + (b - a) * val a b σ T y y else b * val a b σ T m y)

theorem val_bounds (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (T : ℕ) (m x : Fin n) :
    0 ≤ U.val a b σ T m x ∧ a * U.val a b σ T m x ≤ 1 := by
  induction T generalizing m x with
  | zero => simp [val]
  | succ T ih =>
    have key : ∀ y, 0 ≤ (if σ y ≤ σ m then 1 + (b - a) * U.val a b σ T y y
        else b * U.val a b σ T m y) ∧ a * (if σ y ≤ σ m then 1 + (b - a) * U.val a b σ T y y
        else b * U.val a b σ T m y) ≤ 1 := by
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
    refine ⟨sum_nonneg fun y _ => mul_nonneg (U.P_nonneg x y) (key y).1, ?_⟩
    rw [mul_sum]
    refine (sum_le_sum fun y _ => ?_).trans (U.P_row_le x)
    have := mul_le_mul_of_nonneg_left (key y).2 (U.P_nonneg x y)
    linarith

/-- Finite-horizon scores converge to the dual solution. -/
theorem tendsto_val (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (m x : Fin n) :
    Tendsto (fun T => U.val a b σ T m x) atTop (𝓝 (U.recU a b σ m x)) := by
  rcases hb0.eq_or_lt with hb | hb
  · -- `b = 0`: only strictly descending runs count
    subst hb
    have hdiag : ∀ k : ℕ, ∀ x, (σ x : ℕ) = k →
        Tendsto (fun T => U.val a 0 σ T x x) atTop (𝓝 (U.recU a 0 σ x x)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x hx
        rw [← tendsto_add_atTop_iff_nat 1, U.recU_rec ha0 hb0 hb1]
        simp only [val]
        refine tendsto_finsetSum _ fun y _ => ?_
        by_cases hyx : y = x
        · subst hyx; simp [U.P_diag]
        · split_ifs with h
          · have hlt : σ y < σ x := lt_of_le_of_ne h fun h => hyx (σ.injective h)
            exact ((ih _ (by rw [← hx]; exact hlt) y rfl).const_mul _ |>.const_add _).const_mul _
          · simp
    rw [← tendsto_add_atTop_iff_nat 1, U.recU_rec ha0 hb0 hb1]
    simp only [val]
    refine tendsto_finsetSum _ fun y _ => ?_
    split_ifs with h
    · exact ((hdiag _ y rfl).const_mul _ |>.const_add _).const_mul _
    · simp
  · -- `0 < b < 1`: contraction
    set ρ := max b (1 - b) with hρ
    have hρ0 : 0 ≤ ρ := hb0.trans (le_max_left _ _)
    have hρ1 : ρ < 1 := max_lt hb1 (by linarith)
    set C := ∑ m, ∑ x, |U.recU a b σ m x| with hC
    have hC0 : ∀ m x, |U.recU a b σ m x| ≤ C := fun m x =>
      (single_le_sum (f := fun x => |U.recU a b σ m x|) (fun _ _ => abs_nonneg _)
        (mem_univ x)).trans (single_le_sum (f := fun m => ∑ x, |U.recU a b σ m x|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ m))
    have hCn : 0 ≤ C := (abs_nonneg _).trans (hC0 m x)
    have hr : |b - a| ≤ ρ := abs_le.2 ⟨by linarith [le_max_right b (1 - b)],
      by linarith [le_max_left b (1 - b)]⟩
    have herr : ∀ T m x, |U.val a b σ T m x - U.recU a b σ m x| ≤ ρ ^ T * C := by
      intro T
      induction T with
      | zero => intro m x; simpa [val] using hC0 m x
      | succ T ih =>
        intro m x
        rw [U.recU_rec ha0 hb0 hb1, val, ← sum_sub_distrib]
        have hB : 0 ≤ ρ ^ (T + 1) * C := mul_nonneg (pow_nonneg hρ0 _) hCn
        have hstep : ∀ y, |U.P x y * (if σ y ≤ σ m then 1 + (b - a) * U.val a b σ T y y
              else b * U.val a b σ T m y) - U.P x y * (if σ y ≤ σ m then
              1 + (b - a) * U.recU a b σ y y else b * U.recU a b σ m y)|
            ≤ U.P x y * (ρ ^ (T + 1) * C) := by
          intro y
          rw [← mul_sub, abs_mul, abs_of_nonneg (U.P_nonneg x y)]
          refine mul_le_mul_of_nonneg_left ?_ (U.P_nonneg x y)
          rw [pow_succ', mul_assoc]
          split_ifs
          · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
            exact mul_le_mul hr (ih y y) (abs_nonneg _) hρ0
          · rw [← mul_sub, abs_mul, abs_of_nonneg hb0]
            exact mul_le_mul (le_max_left _ _) (ih m y) (abs_nonneg _) hρ0
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => hstep y).trans ?_)
        rw [← sum_mul]
        exact mul_le_of_le_one_left hB (U.P_row_le x)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun T => herr T m x) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const C

theorem dualF_nonneg (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (x : Fin n) : 0 ≤ U.dualF a b σ x := by
  rw [← U.recU_diag hb0 hb1]
  exact ge_of_tendsto' (U.tendsto_val ha0 ha1 hb0 hb1 σ x x)
    fun T => (U.val_bounds ha0 ha1 hb0 hb1 σ T x x).1

/-- Dual feasibility: `y = 1 - a f ≥ 0`. -/
theorem dualY_nonneg (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) (x : Fin n) : 0 ≤ U.dualY a b σ x := by
  rw [U.dualY_eq ha0 hb0 hb1, ← U.recU_diag hb0 hb1, sub_nonneg]
  exact le_of_tendsto' ((U.tendsto_val ha0 ha1 hb0 hb1 σ x x).const_mul a)
    fun T => (U.val_bounds ha0 ha1 hb0 hb1 σ T x x).2

/-- **Lemma 2, cost formula**: `B_σ = ∑ i, k i * f i`. -/
theorem orderCost_eq (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) :
    U.orderCost a b σ = ∑ i, U.k a b i * U.dualF a b σ i := by
  have h1 : U.orderCost a b σ = (fun _ => (1 : ℝ)) ⬝ᵥ U.sStar a b σ := by
    simp [orderCost, dotProduct]
  rw [h1, ← U.At_dualY ha hb0 hb1 σ, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    U.A_sStar ha hb0 hb1, h, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← dualF, dotProduct_comm]
  rfl

/-- **Lemma 2, record form**: `B_σ` is the limit of the expected record scores of the killed walk,
weighted by `k`. -/
theorem tendsto_orderCost (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) :
    Tendsto (fun T => ∑ x, U.k a b x * U.val a b σ T x x) atTop (𝓝 (U.orderCost a b σ)) := by
  rw [U.orderCost_eq ha0 hb0 hb1]
  simp only [← U.recU_diag hb0 hb1]
  exact tendsto_finsetSum _ fun x _ => (U.tendsto_val ha0 ha1 hb0 hb1 σ x x).const_mul _

/-- **LP optimality** of the equality solution. -/
theorem isLeast_orderCost (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) :
    IsLeast {t : ℝ | ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧
      (∀ i, U.h a b σ i ≤ (U.A a b σ *ᵥ s) i) ∧ ∑ i, s i = t} (U.orderCost a b σ) := by
  refine ⟨⟨U.sStar a b σ, U.sStar_nonneg hU ha0 ha1 hb0 hb1 σ,
    fun i => (congrFun (U.A_sStar ha0 hb0 hb1 σ) i).ge, rfl⟩, ?_⟩
  rintro t ⟨s, -, hs, rfl⟩
  have key : ∀ u : Fin n → ℝ, ∑ i, u i = U.dualY a b σ ⬝ᵥ (U.A a b σ *ᵥ u) := fun u => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, U.At_dualY ha0 hb0 hb1]
    simp [dotProduct]
  rw [orderCost, key, key, U.A_sStar ha0 hb0 hb1]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (U.dualY_nonneg ha0 ha1 hb0 hb1 σ i)

theorem val_le_one (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hba : b ≤ a) (σ : Equiv.Perm (Fin n)) (T : ℕ)
    (m x : Fin n) : 0 ≤ U.val a b σ T m x ∧ U.val a b σ T m x ≤ 1 := by
  induction T generalizing m x with
  | zero => simp [val]
  | succ T ih =>
    have key : ∀ y, 0 ≤ (if σ y ≤ σ m then 1 + (b - a) * U.val a b σ T y y
        else b * U.val a b σ T m y) ∧ (if σ y ≤ σ m then 1 + (b - a) * U.val a b σ T y y
        else b * U.val a b σ T m y) ≤ 1 := by
      intro y
      split_ifs
      · obtain ⟨h1, h2⟩ := ih y y
        constructor <;> nlinarith
      · obtain ⟨h1, h2⟩ := ih m y
        constructor <;> nlinarith
    rw [val]
    refine ⟨sum_nonneg fun y _ => mul_nonneg (U.P_nonneg x y) (key y).1, ?_⟩
    refine (sum_le_sum fun y _ => ?_).trans (U.P_row_le x)
    exact mul_le_of_le_one_right (U.P_nonneg x y) (key y).2

/-- An easier threshold has a larger score. -/
theorem val_mono (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hba : b ≤ a) (σ : Equiv.Perm (Fin n)) (T : ℕ)
    {m m' : Fin n} (hm : σ m ≤ σ m') (x : Fin n) : U.val a b σ T m x ≤ U.val a b σ T m' x := by
  induction T generalizing x with
  | zero => simp [val]
  | succ T ih =>
    rw [val, val]
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (U.P_nonneg x y)
    by_cases h1 : σ y ≤ σ m
    · rw [ite_eq_left h1, ite_eq_left (h1.trans hm)]
    · rw [ite_eq_right h1]
      split_ifs
      · obtain ⟨h2, h3⟩ := U.val_le_one ha1 hb0 hba σ T m y
        obtain ⟨h4, h5⟩ := U.val_le_one ha1 hb0 hba σ T y y
        nlinarith
      · exact mul_le_mul_of_nonneg_left (ih y) hb0

/-! ### `B = min_σ B_σ` -/

theorem exists_orderCost_le {t : ℝ} (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1)
    (ht : t ∈ U.clearingCosts a b) : ∃ σ, U.orderCost a b σ ≤ t := by
  obtain ⟨s, hs, hc, rfl⟩ := ht
  obtain ⟨σ, hσ⟩ := U.exists_order_of_clearing hU ha0 ha1 hb0 hb1 hs hc
  exact ⟨σ, (U.isLeast_orderCost hU ha0 ha1 hb0 hb1 σ).2 ⟨s, hs, hσ, rfl⟩⟩

theorem orderCost_mem (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) : U.orderCost a b σ ∈ U.clearingCosts a b :=
  ⟨U.sStar a b σ, U.sStar_nonneg hU ha0 ha1 hb0 hb1 σ, U.sStar_clearing hU ha0 ha1 hb0 hb1 σ, rfl⟩

/-- `B = min_σ B_σ`: the minimum over orders is the least cost of a clearing bailout. -/
theorem exists_isLeast_orderCost (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    ∃ σ, (∀ τ, U.orderCost a b σ ≤ U.orderCost a b τ) ∧
      IsLeast (U.clearingCosts a b) (U.orderCost a b σ) := by
  obtain ⟨σ, hσ⟩ := Finite.exists_min (U.orderCost a b)
  exact ⟨σ, hσ, U.orderCost_mem hU ha0 ha1 hb0 hb1 σ, fun t ht =>
    let ⟨τ, hτ⟩ := U.exists_orderCost_le hU ha0 ha1 hb0 hb1 ht
    (hσ τ).trans hτ⟩

/-- The infimum defining the bailout cost is attained. -/
theorem isLeast_bailoutCost (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    IsLeast (U.clearingCosts a b) (U.bailoutCost a b) := by
  obtain ⟨σ, -, h⟩ := U.exists_isLeast_orderCost hU ha0 ha1 hb0 hb1
  rwa [bailoutCost, h.csInf_eq]

/-- `B = ⨅_σ B_σ`. -/
theorem bailoutCost_eq_iInf (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    U.bailoutCost a b = ⨅ σ, U.orderCost a b σ := by
  obtain ⟨σ, hσ, h⟩ := U.exists_isLeast_orderCost hU ha0 ha1 hb0 hb1
  rw [bailoutCost, h.csInf_eq]
  exact le_antisymm (le_ciInf hσ) (ciInf_le (Set.finite_range _).bddBelow σ)

/-! ### Theorem 1: reverse pairs for `b ≤ a` -/

theorem IsReduced.S_eq_edges {U : OpenNetwork n} (h : U.IsReduced) : U.S = ∑ x, ∑ y, U.L x y := by
  rw [h.S_eq, sum_comm]; rfl

theorem val_le_one_limit (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hba : b ≤ a) (hb1 : b < 1)
    (τ : Equiv.Perm (Fin n)) (m x : Fin n) : 0 ≤ U.recU a b τ m x ∧ U.recU a b τ m x ≤ 1 :=
  ⟨ge_of_tendsto' (U.tendsto_val (hb0.trans hba) ha1 hb0 hb1 τ m x)
    fun T => (U.val_le_one ha1 hb0 hba τ T m x).1,
    le_of_tendsto' (U.tendsto_val (hb0.trans hba) ha1 hb0 hb1 τ m x)
    fun T => (U.val_le_one ha1 hb0 hba τ T m x).2⟩

/-- **Theorem 1.** For `b ≤ a`, `b < 1` and every order of a reduced network,
`B_σ + B_σrev ≤ S (1 - b²) / (1 - b² + a b)`. Stationarity is replaced by `c P ≤ c`. -/
theorem pair_le_of_ge (hU : U.IsReduced) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hba : b ≤ a) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) :
    U.orderCost a b σ + U.orderCost a b (revOrder σ)
      ≤ U.S * ((1 - b ^ 2) / (1 - b ^ 2 + a * b)) := by
  have ha0 := hb0.trans hba
  have hbd := U.val_le_one_limit ha1 hb0 hba hb1
  have hmono : ∀ (τ : Equiv.Perm (Fin n)) {m m'} (x), τ m ≤ τ m' →
      U.recU a b τ m x ≤ U.recU a b τ m' x := fun τ m m' x h =>
    le_of_tendsto_of_tendsto' (U.tendsto_val ha0 ha1 hb0 hb1 τ m x)
      (U.tendsto_val ha0 ha1 hb0 hb1 τ m' x) fun T => U.val_mono ha1 hb0 hba τ T h x
  rw [U.orderCost_eq ha0 hb0 hb1, U.orderCost_eq ha0 hb0 hb1, ← sum_add_distrib]
  simp only [← U.recU_diag hb0 hb1, ← mul_add]
  set τ := revOrder σ with hτ
  set f := U.recU a b σ
  set g := U.recU a b τ
  let same : Fin n → Fin n → ℝ := fun x y => if σ y ≤ σ x then f y y else g y y
  let opp : Fin n → Fin n → ℝ := fun x y => if σ y ≤ σ x then g y y else f y y
  let cc : Fin n → Fin n → ℝ := fun x y => if σ y ≤ σ x then b * g x y else b * f x y
  let E : (Fin n → Fin n → ℝ) → ℝ := fun φ => ∑ x, ∑ y, U.L x y * φ x y
  have hcases : ∀ {x y : Fin n}, ¬ σ y ≤ σ x → σ x ≤ σ y := fun h => (not_le.1 h).le
  have hstrict : ∀ {x y : Fin n}, y ≠ x → σ y ≤ σ x → ¬ σ x ≤ σ y := fun hxy h h' =>
    hxy (σ.injective (le_antisymm h h'))
  -- split of the score sum by the direction of the first step
  let A' : Fin n → ℝ := fun x => ∑ y, U.P x y * (1 + (b - a) * same x y)
  let C' : Fin n → ℝ := fun x => ∑ y, U.P x y * cc x y
  have hsplit : ∀ x, f x x + g x x = A' x + C' x := by
    intro x
    rw [show f x x = _ from U.recU_rec ha0 hb0 hb1 σ x x,
      show g x x = _ from U.recU_rec ha0 hb0 hb1 τ x x]
    simp only [A', C']
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hxy : y = x
    · subst hxy; simp [U.P_diag]
    · rw [← mul_add, ← mul_add]
      congr 1
      by_cases h : σ y ≤ σ x
      · simp only [same, cc, hτ, revOrder_le, h, hstrict hxy h, ite_true, ite_false]; rfl
      · simp only [same, cc, hτ, revOrder_le, h, hcases h, ite_true, ite_false]
        simp only [f, g, hτ]; ring
  have hsame : ∀ x y, 0 ≤ same x y ∧ same x y ≤ 1 := fun x y => by
    simp only [same]; split_ifs
    exacts [hbd σ y y, hbd τ y y]
  have hcc : ∀ x y, 0 ≤ cc x y := fun x y => by
    simp only [cc]; split_ifs
    exacts [mul_nonneg hb0 (hbd τ x y).1, mul_nonneg hb0 (hbd σ x y).1]
  have hA' : ∀ x, 0 ≤ A' x := fun x => sum_nonneg fun y _ =>
    mul_nonneg (U.P_nonneg x y) (by nlinarith [hsame x y])
  have hC' : ∀ x, 0 ≤ C' x := fun x => sum_nonneg fun y _ => mul_nonneg (U.P_nonneg x y) (hcc x y)
  have hEc : ∀ φ : Fin n → Fin n → ℝ, ∑ x, U.c x * ∑ y, U.P x y * φ x y = E φ := fun φ =>
    sum_congr rfl fun x _ => by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by rw [← mul_assoc, U.c_mul_P]
  have hEr : ∀ φ : Fin n → ℝ, ∑ y, U.r y * φ y = E fun _ y => φ y := fun φ => by
    simp only [E]
    rw [sum_comm]; exact sum_congr rfl fun y _ => by rw [← sum_mul]; rfl
  have hEmono : ∀ φ ψ : Fin n → Fin n → ℝ, (∀ x y, y ≠ x → φ x y ≤ ψ x y) → E φ ≤ E ψ :=
    fun φ ψ h => sum_le_sum fun x _ => sum_le_sum fun y _ => by
      by_cases hxy : y = x
      · subst hxy; simp [U.diag]
      · exact mul_le_mul_of_nonneg_left (h x y hxy) (U.nonneg x y)
  have hEadd : ∀ φ ψ : Fin n → Fin n → ℝ, E (fun x y => φ x y + ψ x y) = E φ + E ψ := fun φ ψ => by
    simp only [E, mul_add, sum_add_distrib]
  have hEmul : ∀ (t : ℝ) (φ : Fin n → Fin n → ℝ), E (fun x y => t * φ x y) = t * E φ :=
      fun t φ => by
    simp only [E, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have hE1 : E (fun _ _ => 1) = U.S := by rw [hU.S_eq_edges]; simp only [E, mul_one]
  -- the integrals of the note
  have hAc : ∑ x, U.c x * A' x = U.S + (b - a) * E same := by
    rw [hEc, hEadd, hE1, hEmul]
  have hCc : ∑ x, U.c x * C' x = E cc := hEc cc
  have hAr : ∑ x, U.r x * A' x ≤ ∑ x, U.c x * A' x :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hU.r_le_c x) (hA' x)
  have hCr : ∑ x, U.r x * C' x ≤ ∑ x, U.c x * C' x :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hU.r_le_c x) (hC' x)
  have hUV : E same + E opp = ∑ x, U.r x * A' x + ∑ x, U.r x * C' x := by
    rw [← hEadd, ← sum_add_distrib]
    simp only [← mul_add, ← hsplit]
    rw [hEr]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [same, opp]; split_ifs <;> ring
  have hCb : E cc ≤ b * E opp := by
    rw [← hEmul]
    refine hEmono _ _ fun x y _ => ?_
    simp only [cc, opp]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hmono τ y ((revOrder_le σ x y).2 h)) hb0
    · exact mul_le_mul_of_nonneg_left (hmono σ y (hcases h)) hb0
  have hG : ∑ x, U.r x * C' x ≤ E same := by
    rw [hEr]
    have hrow : ∀ y, C' y ≤ f y y ∧ C' y ≤ g y y := by
      intro y
      constructor
      · rw [show f y y = _ from U.recU_rec ha0 hb0 hb1 σ y y]
        refine sum_le_sum fun z _ => ?_
        by_cases hz : z = y
        · subst hz; simp [U.P_diag]
        · refine mul_le_mul_of_nonneg_left ?_ (U.P_nonneg y z)
          simp only [cc]
          split_ifs with h
          · have h1 := hbd τ y z
            have h2 := hbd σ z z
            change b * U.recU a b τ y z ≤ _
            nlinarith
          · exact le_rfl
      · rw [show g y y = _ from U.recU_rec ha0 hb0 hb1 τ y y]
        refine sum_le_sum fun z _ => ?_
        by_cases hz : z = y
        · subst hz; simp [U.P_diag]
        · refine mul_le_mul_of_nonneg_left ?_ (U.P_nonneg y z)
          simp only [cc, hτ, revOrder_le]
          by_cases h : σ z ≤ σ y
          · rw [ite_eq_left h, ite_eq_right (hstrict hz h)]
          · rw [ite_eq_right h, ite_eq_left (hcases h)]
            have h1 := hbd σ y z
            have h2 := hbd (revOrder σ) z z
            change b * U.recU a b σ y z ≤ _
            nlinarith
    refine hEmono _ _ fun x y _ => ?_
    simp only [same]; split_ifs
    exacts [(hrow y).1, (hrow y).2]
  have hcost : ∑ x, U.k a b x * (f x x + g x x)
      = (1 - a) * (∑ x, U.c x * A' x + ∑ x, U.c x * C' x)
        - (b - a) * (∑ x, U.r x * A' x + ∑ x, U.r x * C' x) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [hsplit, k]; ring
  have hden := den_pos ha0 hb0 hb1
  rw [hcost, ← hUV, hAc, hCc, mul_div_assoc', le_div_iff₀ hden]
  rw [hAc] at hAr
  rw [hCc] at hCr
  set X := E same
  set V := E opp
  set G := X - ∑ x, U.r x * C' x with hGdef
  have hG0 : 0 ≤ G := sub_nonneg.2 hG
  have h1 : V + (a - b) * X ≤ U.S - G := by rw [hGdef]; linarith
  have h2 : X - b * V ≤ G := by rw [hGdef]; linarith
  have hd0 : 0 ≤ a - b := sub_nonneg.2 hba
  have hbd0 : 0 ≤ b * (a - b) := mul_nonneg hb0 hd0
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - b + b * (a - b) by linarith)
  have h4 := mul_le_mul_of_nonneg_left h2 hbd0
  have h5 : (1 + b * (a - b)) * ((a - b) * X + (1 - b) * V) ≤ (1 - b + b * (a - b)) * U.S := by
    have := mul_nonneg (sub_nonneg.2 hb1.le) hG0
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 ha0
  have h7 := mul_le_mul_of_nonneg_left hCb
    (mul_nonneg (sub_nonneg.2 ha1) (show 0 ≤ 1 + b * (a - b) by linarith))
  nlinarith

/-! ### Theorem 2: reverse pairs for `a ≤ b` -/

/-- Largest score sum of a walk with exactly `N` steps when the second list of rewards lags `δ`
records behind the first. Here `r = b - a`. -/
noncomputable def capF (r b : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | N + 1, 0 => 1 + b * capF r b N 1
  | N + 1, δ + 1 => 1 + r * capF r b N δ

theorem capF_step {q : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) :
    ∀ δ, q ^ δ + b * capF (b * q) b N (δ + 1) ≤ capF (b * q) b (N + 1) δ ∧
      b * capF (b * q) b N δ ≤ capF (b * q) b (N + 1) δ := by
  have hbq := mul_nonneg hb0 hq0
  induction N with
  | zero =>
    intro δ
    cases δ with
    | zero => simp [capF]
    | succ δ => simpa [capF] using pow_le_one₀ hq0 hq1
  | succ N ih =>
    intro δ
    cases δ with
    | zero =>
      refine ⟨by simp [capF], ?_⟩
      have h := mul_le_mul_of_nonneg_left (ih 1).2 hb0
      rw [capF, capF]; linarith
    | succ δ =>
      have h1 := mul_le_mul_of_nonneg_left (ih δ).1 hbq
      have h2 := mul_le_mul_of_nonneg_left (ih δ).2 hbq
      have h3 : q ^ (δ + 1) ≤ 1 := pow_le_one₀ hq0 hq1
      have h4 : b * q * q ^ δ = b * q ^ (δ + 1) := by ring
      have h5 := mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 h3)
      refine ⟨?_, ?_⟩
      · rw [capF, capF]; nlinarith
      · rw [capF, capF]; nlinarith

/-- Probability that the killed walk from `x` survives `T` steps. -/
noncomputable def surv : ℕ → Fin n → ℝ
  | 0, _ => 1
  | T + 1, x => ∑ y, U.P x y * surv T y

/-- Expectation of `φ (min T life)` for the killed walk from `x`. -/
noncomputable def lifeE : ℕ → (ℕ → ℝ) → Fin n → ℝ
  | 0, φ, _ => φ 0
  | T + 1, φ, x => (1 - ∑ y, U.P x y) * φ 0 + ∑ y, U.P x y * lifeE T (fun m => φ (m + 1)) y

theorem lifeE_mono (T : ℕ) {φ ψ : ℕ → ℝ} (h : ∀ m, φ m ≤ ψ m) (x : Fin n) :
    U.lifeE T φ x ≤ U.lifeE T ψ x := by
  induction T generalizing φ ψ x with
  | zero => exact h 0
  | succ T ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h 0) (sub_nonneg.2 (U.P_row_le x)))
      (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih (fun m => h (m + 1)) y) (U.P_nonneg x y))

theorem lifeE_affine (T : ℕ) (t s : ℝ) (φ : ℕ → ℝ) (x : Fin n) :
    U.lifeE T (fun m => t + s * φ m) x = t + s * U.lifeE T φ x := by
  induction T generalizing φ x with
  | zero => rfl
  | succ T ih =>
    simp only [lifeE, ih, mul_add, sum_add_distrib, ← sum_mul]
    have : ∑ y, U.P x y * (s * U.lifeE T (fun m => φ (m + 1)) y)
        = s * ∑ y, U.P x y * U.lifeE T (fun m => φ (m + 1)) y := by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [this]; ring

theorem lifeE_eq (T : ℕ) (φ : ℕ → ℝ) (x : Fin n) :
    U.lifeE T φ x = φ 0 + ∑ i ∈ range T, (φ (i + 1) - φ i) * U.surv (i + 1) x := by
  induction T generalizing φ x with
  | zero => simp [lifeE]
  | succ T ih =>
    have h1 : ∑ y, U.P x y * ∑ i ∈ range T, (φ (i + 1 + 1) - φ (i + 1)) * U.surv (i + 1) y
        = ∑ i ∈ range T, (φ (i + 1 + 1) - φ (i + 1)) * U.surv (i + 1 + 1) x := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [surv, mul_sum]; exact sum_congr rfl fun y _ => by ring
    simp only [lifeE, ih, mul_add, sum_add_distrib, h1, ← sum_mul]
    rw [sum_range_succ']
    simp only [surv, mul_one]; ring

theorem pair_val_step {t s X : ℝ} (hs : 0 ≤ s) {φ ψ : ℕ → ℝ} {T : ℕ} {y : Fin n}
    (hX : X ≤ U.lifeE T φ y) (h : ∀ N, t + s * φ N ≤ ψ N) :
    t + s * X ≤ U.lifeE T ψ y :=
  calc t + s * X ≤ t + s * U.lifeE T φ y := by linarith [mul_le_mul_of_nonneg_left hX hs]
    _ = U.lifeE T (fun N => t + s * φ N) y := (U.lifeE_affine T t s φ y).symm
    _ ≤ _ := U.lifeE_mono T h y

theorem pair_val {q : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : b - a = b * q) (σ : Equiv.Perm (Fin n)) (T : ℕ) :
    ∀ (m M : Fin n) (δ : ℕ) (x : Fin n), σ m < σ M →
      U.val a b σ T m x + q ^ δ * U.val a b (revOrder σ) T M x
        ≤ U.lifeE T (fun N => capF (b * q) b N δ) x ∧
      q ^ δ * U.val a b σ T m x + U.val a b (revOrder σ) T M x
        ≤ U.lifeE T (fun N => capF (b * q) b N δ) x := by
  have hbq := mul_nonneg hb0 hq0
  induction T with
  | zero => intro m M δ x _; simp [val, lifeE, capF]
  | succ T ih =>
    intro m M δ x hmM
    have hstep := fun N δ => capF_step hb0 hb1 hq0 hq1 N δ
    have key : ∀ y,
        (if σ y ≤ σ m then 1 + (b - a) * U.val a b σ T y y else b * U.val a b σ T m y)
          + q ^ δ * (if revOrder σ y ≤ revOrder σ M then 1 + (b - a) * U.val a b (revOrder σ) T y y
            else b * U.val a b (revOrder σ) T M y)
          ≤ U.lifeE T (fun N => capF (b * q) b (N + 1) δ) y ∧
        q ^ δ * (if σ y ≤ σ m then 1 + (b - a) * U.val a b σ T y y else b * U.val a b σ T m y)
          + (if revOrder σ y ≤ revOrder σ M then 1 + (b - a) * U.val a b (revOrder σ) T y y
            else b * U.val a b (revOrder σ) T M y)
          ≤ U.lifeE T (fun N => capF (b * q) b (N + 1) δ) y := by
      intro y
      simp only [revOrder_le, hr]
      by_cases h1 : σ y ≤ σ m
      · have hyM : σ y < σ M := h1.trans_lt hmM
        rw [ite_eq_left h1, ite_eq_right (not_le.2 hyM)]
        constructor
        · cases δ with
          | zero =>
            refine le_trans (le_of_eq ?_)
              (U.pair_val_step hb0 (ih y M 1 y hyM).2 (t := 1) fun N => le_rfl)
            ring
          | succ δ =>
            refine le_trans (le_of_eq ?_)
              (U.pair_val_step hbq (ih y M δ y hyM).1 (t := 1) fun N => le_rfl)
            ring
        · refine le_trans (le_of_eq ?_)
            (U.pair_val_step hb0 (ih y M (δ + 1) y hyM).2 (t := q ^ δ) fun N => (hstep N δ).1)
          ring
      · rw [ite_eq_right h1]
        by_cases h2 : σ M ≤ σ y
        · have hmy : σ m < σ y := hmM.trans_le h2
          rw [ite_eq_left h2]
          constructor
          · refine le_trans (le_of_eq ?_)
              (U.pair_val_step hb0 (ih m y (δ + 1) y hmy).1 (t := q ^ δ) fun N => (hstep N δ).1)
            ring
          · cases δ with
            | zero =>
              refine le_trans (le_of_eq ?_)
                (U.pair_val_step hb0 (ih m y 1 y hmy).1 (t := 1) fun N => le_rfl)
              ring
            | succ δ =>
              refine le_trans (le_of_eq ?_)
                (U.pair_val_step hbq (ih m y δ y hmy).2 (t := 1) fun N => le_rfl)
              ring
        · rw [ite_eq_right h2]
          have h0 : ∀ N, 0 + b * capF (b * q) b N δ ≤ capF (b * q) b (N + 1) δ := fun N => by
            rw [zero_add]; exact (hstep N δ).2
          constructor
          · refine le_trans (le_of_eq ?_) (U.pair_val_step hb0 (ih m M δ y hmM).1 h0)
            ring
          · refine le_trans (le_of_eq ?_) (U.pair_val_step hb0 (ih m M δ y hmM).2 h0)
            ring
    simp only [val, lifeE, capF, mul_zero, zero_add, mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    constructor
    · refine sum_le_sum fun y _ => ?_
      have := mul_le_mul_of_nonneg_left (key y).1 (U.P_nonneg x y)
      linarith
    · refine sum_le_sum fun y _ => ?_
      have := mul_le_mul_of_nonneg_left (key y).2 (U.P_nonneg x y)
      linarith

/-- The two scores of a walk with `N` steps sum to at most `1 + b + q + q b + q² + ⋯` (`N` terms).
-/
theorem pair_val_diag (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (σ : Equiv.Perm (Fin n)) (T : ℕ)
    (x : Fin n) : U.val a b σ T x x + U.val a b (revOrder σ) T x x
      ≤ U.lifeE T (fun N => capF (b - a) b N 0) x := by
  have hb0 : 0 ≤ b := ha0.trans hab
  obtain ⟨q, hq0, hq1, hr⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ b - a = b * q := by
    refine ⟨(b - a) / b, div_nonneg (sub_nonneg.2 hab) hb0, div_le_one_of_le₀ (by linarith) hb0, ?_⟩
    rcases hb0.eq_or_lt with h | h
    · have : a = 0 := by linarith
      rw [← h, this]; simp
    · field_simp
  cases T with
  | zero => simp [val, lifeE, capF]
  | succ T =>
    rw [hr]
    simp only [val, lifeE, capF, mul_zero, zero_add]
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases hxy : y = x
    · subst hxy; simp [U.P_diag]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (U.P_nonneg x y)
    simp only [revOrder_le, hr]
    have hstep : ∀ N, 1 + b * capF (b * q) b N 1 ≤ capF (b * q) b (N + 1) 0 := fun N => le_rfl
    rcases lt_or_gt_of_ne (fun h => hxy (σ.injective h)) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (not_le.2 h)]
      refine le_trans (le_of_eq ?_)
        (U.pair_val_step hb0 (U.pair_val hb0 hb1 hq0 hq1 hr σ T y x 1 y h).2 hstep)
      ring
    · rw [ite_eq_right (not_le.2 h), ite_eq_left h.le]
      refine le_trans (le_of_eq ?_)
        (U.pair_val_step hb0 (U.pair_val hb0 hb1 hq0 hq1 hr σ T x y 1 y h).1 hstep)
      ring

theorem capF_even (r b : ℝ) (m : ℕ) :
    capF r b (2 * m + 1) 0 - capF r b (2 * m) 0 = (b * r) ^ m ∧
      capF r b (2 * m + 1 + 1) 0 - capF r b (2 * m + 1) 0 = b * (b * r) ^ m := by
  have hrec : ∀ N, capF r b (N + 2) 0 = 1 + b + b * r * capF r b N 0 := fun N => by
    rw [capF, capF]; ring
  induction m with
  | zero => simp [capF]
  | succ m ih =>
    have e1 : 2 * (m + 1) = 2 * m + 2 := by ring
    have e2 : 2 * m + 2 + 1 = 2 * m + 1 + 2 := by ring
    have e3 : 2 * m + 2 + 1 + 1 = 2 * m + 1 + 1 + 2 := by ring
    rw [e1, e3, e2, hrec, hrec, hrec]
    constructor
    · rw [pow_succ, ← ih.1]; ring
    · have := ih.2
      rw [pow_succ]
      linear_combination b * r * this

/-- Mass of the walks from `c` that are alive after `N` steps. -/
noncomputable def alive (N : ℕ) : ℝ := ∑ x, U.c x * U.surv N x

theorem surv_nonneg (N : ℕ) (x : Fin n) : 0 ≤ U.surv N x := by
  induction N generalizing x with
  | zero => exact zero_le_one
  | succ N ih => exact sum_nonneg fun y _ => mul_nonneg (U.P_nonneg x y) (ih y)

theorem surv_succ_le (N : ℕ) (x : Fin n) : U.surv (N + 1) x ≤ U.surv N x := by
  induction N generalizing x with
  | zero => simpa [surv] using U.P_row_le x
  | succ N ih => exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (U.P_nonneg x y)

theorem alive_succ (N : ℕ) : U.alive (N + 1) = ∑ x, U.r x * U.surv N x := by
  simp only [alive, surv, mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← sum_mul, U.c_step]

theorem alive_nonneg (N : ℕ) : 0 ≤ U.alive N :=
  sum_nonneg fun x _ => mul_nonneg (U.c_nonneg x) (U.surv_nonneg N x)

theorem IsReduced.alive_one {U : OpenNetwork n} (h : U.IsReduced) : U.alive 1 = U.S := by
  rw [alive_succ, h.S_eq]; simp [surv]

/-- The masses `alive N` are nonincreasing. -/
theorem IsReduced.alive_anti {U : OpenNetwork n} (h : U.IsReduced) (N : ℕ) :
    U.alive (N + 1) ≤ U.alive N := by
  rw [alive_succ]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h.r_le_c x) (U.surv_nonneg N x)

/-- The masses `alive N` are convex in `N`. -/
theorem IsReduced.alive_convex {U : OpenNetwork n} (h : U.IsReduced) (N : ℕ) :
    2 * U.alive (N + 1) ≤ U.alive N + U.alive (N + 2) := by
  have h1 : U.alive N - U.alive (N + 1) = ∑ x, (U.c x - U.r x) * U.surv N x := by
    rw [alive_succ, alive, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  have h2 : U.alive (N + 1) - U.alive (N + 2) = ∑ x, (U.c x - U.r x) * U.surv (N + 1) x := by
    rw [alive_succ (N := N + 1), alive, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  have h3 := sum_le_sum fun x (_ : x ∈ univ) =>
    mul_le_mul_of_nonneg_left (U.surv_succ_le N x) (sub_nonneg.2 (h.r_le_c x))
  linarith

/-- The universal pair constant: the balanced value and `(2 - a - a b) / 2`. -/
noncomputable def pairConst (a b : ℝ) : ℝ :=
  max ((1 - b ^ 2) / (1 - b ^ 2 + a * b)) ((2 - a - a * b) / 2)

/-- The telescoping bound behind Theorem 2. -/
theorem telescope_le {a b κ : ℝ} (hq0 : 0 ≤ b * (b - a)) (hβ : 0 ≤ a * (1 - b))
    (h1 : 1 - b ^ 2 ≤ κ * (1 - b ^ 2 + a * b)) (h2 : (2 - a - a * b) / 2 ≤ κ) {α : ℕ → ℝ}
    (hanti : ∀ N, α (N + 1) ≤ α N) (h0 : ∀ N, 0 ≤ α N)
    (hconv : ∀ N, 2 * α (N + 1) ≤ α N + α (N + 2)) (M : ℕ) :
    ∑ m ∈ range M, (b * (b - a)) ^ m * ((1 - a) * α (2 * m + 1) + a * (1 - b) * α (2 * m + 2)
      - b * (b - a) * α (2 * m + 3)) ≤ κ * α 1 - κ * (b * (b - a)) ^ M * α (2 * M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have hx : α (2 * M + 3) ≤ α (2 * M + 1) := (hanti _).trans (hanti _)
    have hy := mul_le_mul_of_nonneg_left (hconv (2 * M + 1)) hβ
    have hstep : (1 - a) * α (2 * M + 1) + a * (1 - b) * α (2 * M + 2)
        - b * (b - a) * α (2 * M + 3) ≤ κ * α (2 * M + 1) - κ * (b * (b - a)) * α (2 * M + 3) := by
      have h3 := mul_le_mul_of_nonneg_left hx (sub_nonneg.2 h2)
      have h4 := mul_nonneg (sub_nonneg.2 h1) (h0 (2 * M + 3))
      have e1 : 2 * M + 1 + 1 = 2 * M + 2 := by ring
      have e2 : 2 * M + 1 + 2 = 2 * M + 3 := by ring
      rw [e1, e2] at hy
      linarith
    have h5 := mul_le_mul_of_nonneg_left hstep (pow_nonneg hq0 M)
    have e3 : 2 * (M + 1) + 1 = 2 * M + 3 := by ring
    rw [e3, pow_succ]
    linarith

/-- **Theorem 2.** For `a ≤ b < 1` and every order of a reduced network,
`B_σ + B_σrev ≤ S max((1 - b²)/(1 - b² + a b), (2 - a - a b)/2)`. -/
theorem pair_le_of_le (hU : U.IsReduced) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) :
    U.orderCost a b σ + U.orderCost a b (revOrder σ) ≤ U.S * pairConst a b := by
  have hb0 : 0 ≤ b := ha0.trans hab
  have ha1 : a ≤ 1 := hab.trans hb1.le
  have hd := den_pos ha0 hb0 hb1
  have hκ1 : 1 - b ^ 2 ≤ pairConst a b * (1 - b ^ 2 + a * b) :=
    (div_le_iff₀ hd).1 (le_max_left _ _)
  have hκ2 : (2 - a - a * b) / 2 ≤ pairConst a b := le_max_right _ _
  have hκ0 : 0 ≤ pairConst a b := (div_nonneg (by nlinarith) hd.le).trans (le_max_left _ _)
  have hq0 : 0 ≤ b * (b - a) := mul_nonneg hb0 (sub_nonneg.2 hab)
  have hk : ∀ x, 0 ≤ U.k a b x := fun x => by
    rw [k]
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 (hU.r_le_c x)),
      mul_nonneg (sub_nonneg.2 hb1.le) (U.c_nonneg x)]
  have hfin : ∀ M : ℕ, ∑ x, U.k a b x * U.val a b σ (2 * M) x x
      + ∑ x, U.k a b x * U.val a b (revOrder σ) (2 * M) x x ≤ U.S * pairConst a b := by
    intro M
    have hlife : ∀ x, U.lifeE (2 * M) (fun N => capF (b - a) b N 0) x
        = ∑ m ∈ range M, (b * (b - a)) ^ m * (U.surv (2 * m + 1) x + b * U.surv (2 * m + 2) x) := by
      intro x
      rw [lifeE_eq]
      simp only [show capF (b - a) b 0 0 = 0 from rfl, zero_add]
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
          sum_range_succ, (capF_even (b - a) b M).1, (capF_even (b - a) b M).2]
        ring
    have hkα : ∀ N, ∑ x, U.k a b x * U.surv N x
        = (1 - a) * U.alive N - (b - a) * U.alive (N + 1) := by
      intro N
      rw [alive_succ, alive, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by rw [k]; ring
    calc _ = ∑ x, U.k a b x * (U.val a b σ (2 * M) x x + U.val a b (revOrder σ) (2 * M) x x) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x, U.k a b x * ∑ m ∈ range M,
            (b * (b - a)) ^ m * (U.surv (2 * m + 1) x + b * U.surv (2 * m + 2) x) := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hk x)
          rw [← hlife]; exact U.pair_val_diag ha0 hab hb1.le σ (2 * M) x
      _ = ∑ m ∈ range M, (b * (b - a)) ^ m * (∑ x, U.k a b x * U.surv (2 * m + 1) x
            + b * ∑ x, U.k a b x * U.surv (2 * m + 2) x) := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun m _ => ?_
          rw [← sum_add_distrib, mul_sum]
          exact sum_congr rfl fun x _ => by ring
      _ = ∑ m ∈ range M, (b * (b - a)) ^ m * ((1 - a) * U.alive (2 * m + 1)
            + a * (1 - b) * U.alive (2 * m + 2) - b * (b - a) * U.alive (2 * m + 3)) := by
          refine sum_congr rfl fun m _ => ?_
          rw [hkα, hkα]; ring
      _ ≤ pairConst a b * U.alive 1
            - pairConst a b * (b * (b - a)) ^ M * U.alive (2 * M + 1) :=
          telescope_le hq0 (mul_nonneg ha0 (sub_nonneg.2 hb1.le)) hκ1 hκ2 hU.alive_anti
            U.alive_nonneg hU.alive_convex M
      _ ≤ U.S * pairConst a b := by
          rw [hU.alive_one]
          have := mul_nonneg (mul_nonneg hκ0 (pow_nonneg hq0 M)) (U.alive_nonneg (2 * M + 1))
          linarith
  have h2 : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
    tendsto_atTop_mono (fun M => Nat.le_mul_of_pos_left M two_pos) tendsto_id
  exact le_of_tendsto' (((U.tendsto_orderCost ha0 ha1 hb0 hb1 σ).comp h2).add
    ((U.tendsto_orderCost ha0 ha1 hb0 hb1 (revOrder σ)).comp h2)) hfin

/-! ### Upper bounds for every network -/

theorem pair_le (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) :
    U.orderCost a b σ + U.orderCost a b (revOrder σ) ≤ U.S * pairConst a b := by
  rcases le_total a b with h | h
  · exact U.pair_le_of_le hU ha0 h hb1 σ
  · exact (U.pair_le_of_ge hU ha1 hb0 h hb1 σ).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) U.S_nonneg)

/-- `B ≤ S max((1 - b²)/(1 - b² + a b), (2 - a - a b)/2) / 2` for every solvent network. -/
theorem bailoutCost_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    U.bailoutCost a b ≤ U.S * (pairConst a b / 2) := by
  have hred := U.reduce_isReduced
  have h := U.reduce.pair_le hred ha0 ha1 hb0 hb1 1
  have h1 := U.bailoutCost_le_reduce ha0 ha1 hb0 hb1.le
  have h2 := fun σ => (U.reduce.isLeast_bailoutCost hred ha0 ha1 hb0 hb1).2
    (U.reduce.orderCost_mem hred ha0 ha1 hb0 hb1 σ)
  rw [reduce_S] at h
  linarith [h2 1, h2 (revOrder 1)]

/-- Comparison of the two entries: the balanced value is the larger one if and only if `a = 0` or
`b (1 + b) (b - a) ≤ 1 - b`. -/
theorem phaseOne_iff (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    (2 - a - a * b) / 2 ≤ (1 - b ^ 2) / (1 - b ^ 2 + a * b) ↔
      a = 0 ∨ b * (1 + b) * (b - a) ≤ 1 - b := by
  have hd := den_pos ha0 hb0 hb1
  rw [le_div_iff₀ hd]
  have key : (1 - b ^ 2) - (2 - a - a * b) / 2 * (1 - b ^ 2 + a * b)
      = a / 2 * ((1 - b) - b * (1 + b) * (b - a)) := by ring
  constructor
  · intro h
    rcases ha0.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · right
      have h1 : 0 ≤ a / 2 * ((1 - b) - b * (1 + b) * (b - a)) := by rw [← key]; linarith
      have := nonneg_of_mul_nonneg_right h1 (by linarith)
      linarith
  · rintro (h | h)
    · subst h; nlinarith
    · have := mul_nonneg (show 0 ≤ a / 2 by linarith) (sub_nonneg.2 h)
      linarith

theorem pairConst_phaseOne (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (h : a = 0 ∨ b * (1 + b) * (b - a) ≤ 1 - b) : pairConst a b / 2 = cConst a b := by
  have hd := den_pos ha0 hb0 hb1
  rw [pairConst, max_eq_left ((phaseOne_iff ha0 hb0 hb1).2 h), cConst, div_div, mul_comm (2 : ℝ)]

theorem pairConst_phaseTwoThree (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (h : 1 - b < b * (1 + b) * (b - a)) : pairConst a b / 2 = (2 - a - a * b) / 4 := by
  rw [pairConst]
  rcases ha0.eq_or_lt with h0 | h0
  · subst h0
    have hd := den_pos le_rfl hb0 hb1
    have : (1 - b ^ 2) / (1 - b ^ 2 + 0 * b) = 1 := by
      rw [zero_mul, add_zero] at hd ⊢; exact div_self hd.ne'
    rw [this]; norm_num
  · have h1 := mt (phaseOne_iff ha0 hb0 hb1).1 (by push Not; exact ⟨h0.ne', h⟩)
    rw [max_eq_right (not_le.1 h1).le]; ring

/-! ### Balanced networks as a special case -/

/-- A balanced network is an open network without outside assets and outside creditors. -/
def _root_.RogersVeraart.Network.toOpen (N : Network n) : OpenNetwork n where
  L := N.L
  e _ := 0
  d _ := 0
  nonneg := N.nonneg
  e_nonneg _ := le_rfl
  d_nonneg _ := le_rfl
  diag := N.diag
  solvent i := by rw [add_zero, zero_add]; exact (N.balanced i).le

theorem toOpen_c (N : Network n) : N.toOpen.c = N.O := funext fun _ => add_zero _

theorem toOpen_isReduced (N : Network n) : N.toOpen.IsReduced := fun i => by
  rw [toOpen_c, N.O_eq_in]; exact zero_add _

theorem toOpen_S (N : Network n) : N.toOpen.S = N.W := by
  rw [(toOpen_isReduced N).S_eq]; exact sum_congr rfl fun i _ => (N.O_eq_in i).symm

/-- The bailout cost of a balanced network is the one of `Network.bailoutCost`. -/
theorem toOpen_bailoutCost (N : Network n) (a b : ℝ) :
    N.toOpen.bailoutCost a b = N.bailoutCost a b := by
  have hinf : ∀ p i, N.toOpen.inflow p i = N.inflow p i := fun p i => by
    simp only [inflow, Network.inflow, Q_apply, Network.Q_apply, P, Network.P, toOpen_c]; rfl
  have hPhi : N.toOpen.Phi a b = N.Phi a b := by
    funext s p i
    simp only [Phi, Network.Phi, hinf, toOpen_c, show N.toOpen.e i = 0 from rfl, zero_add]
  simp only [bailoutCost, Network.bailoutCost, clearingCosts, Network.clearingCosts, IsClearing,
    Network.IsClearing, hPhi, toOpen_c]

/-! ### Two banks: exact cost -/

/-- Outside-book ratio `z i = r i / c i`. -/
noncomputable def z (i : Fin n) : ℝ := U.r i / U.c i

theorem IsReduced.z_mem {U : OpenNetwork n} (h : U.IsReduced) (i : Fin n) : 0 ≤ U.z i ∧ U.z i ≤ 1 :=
  ⟨div_nonneg (U.r_nonneg i) (U.c_nonneg i), div_le_one_of_le₀ (h.r_le_c i) (U.c_nonneg i)⟩

/-- Cost per unit of debt owed to the bank that is rescued first. -/
noncomputable def ell (a b u v : ℝ) : ℝ :=
  (1 - a + a * (1 - b) * v - b * (b - a) * (u * v)) / (1 - b * (b - a) * (u * v))

theorem two_den_pos {a b u v : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) : 0 < 1 - b * (b - a) * (u * v) := by
  have h1 : 0 ≤ u * v := mul_nonneg hu.1 hv.1
  have h2 : u * v ≤ 1 := (mul_le_of_le_one_left hv.1 hu.2).trans hv.2
  have h3 : b * (b - a) ≤ b * b := mul_le_mul_of_nonneg_left (by linarith) hb0
  have h4 := mul_le_mul_of_nonneg_right h3 h1
  have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hb0 hb0)
  nlinarith

/-- Cost of the order that rescues bank `i` before bank `j` in a two-bank network. -/
theorem two_orderCost (U : OpenNetwork 2) (hU : U.IsReduced) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hb1 : b < 1) {i j : Fin 2} (hij : i ≠ j) {σ : Equiv.Perm (Fin 2)}
    (hσ : σ i < σ j) : U.orderCost a b σ = U.r i * ell a b (U.z i) (U.z j) := by
  have hsum : ∀ g : Fin 2 → ℝ, ∑ x, g x = g i + g j := fun g => by
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp_all [add_comm]
  have hri : U.r i = U.L j i := by rw [r, hsum, U.diag, zero_add]
  have hrj : U.r j = U.L i j := by rw [r, hsum, U.diag, add_zero]
  have h1 : U.c i * U.P i j = U.r j := by rw [U.c_mul_P, hrj]
  have h2 : U.c j * U.P j i = U.r i := by rw [U.c_mul_P, hri]
  have h3 : U.P i j * U.P j i = U.z i * U.z j := by
    rw [P, P, z, z, hri, hrj]; ring
  have h4 : U.r j * U.P j i = U.r i * U.z j := by rw [P, z, ← hri]; ring
  have h5 : U.r i * U.P i j = U.r j * U.z i := by rw [P, z, ← hrj]; ring
  have e1 := U.recU_rec ha0 hb0 hb1 σ i i
  have e2 := U.recU_rec ha0 hb0 hb1 σ i j
  have e3 := U.recU_rec ha0 hb0 hb1 σ j j
  rw [hsum] at e1 e2 e3
  simp only [U.P_diag, zero_mul, zero_add, add_zero, le_refl, hσ.le, not_le.2 hσ, ite_true,
    ite_false] at e1 e2 e3
  have hd := two_den_pos ha0 hb0 hb1 (hU.z_mem i) (hU.z_mem j)
  rw [U.orderCost_eq ha0 hb0 hb1, hsum, ← U.recU_diag hb0 hb1, ← U.recU_diag hb0 hb1, ell,
    mul_div_assoc', eq_div_iff hd.ne', k, k]
  set F := U.recU a b σ j j
  rw [← e3] at e2
  rw [e2] at e1
  rw [e1] at e3 ⊢
  have h6 : F * (1 - b * (b - a) * (U.z i * U.z j)) = U.P j i := by
    rw [← h3]; linear_combination e3
  linear_combination (((1 - a) * U.c i - (b - a) * U.r i) * (U.P i j * b)
      + ((1 - a) * U.c j - (b - a) * U.r j)) * h6
    + (1 - a) * b * U.P j i * h1 - (b - a) * b * U.P j i * h5 + (1 - a) * h2
    + ((1 - a) * b - (b - a) - (b - a) * b * U.z i) * h4

/-- **Two banks.** The bailout cost is the cheaper of the two orders. -/
theorem bailoutCost_two (U : OpenNetwork 2) (hU : U.IsReduced) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    U.bailoutCost a b
      = min (U.r 0 * ell a b (U.z 0) (U.z 1)) (U.r 1 * ell a b (U.z 1) (U.z 0)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have e0 := U.two_orderCost hU ha0 hb0 hb1 h01 (σ := 1) (by decide)
  have e1 := U.two_orderCost hU ha0 hb0 hb1 h01.symm (σ := Equiv.swap 0 1) (by decide)
  have hle := fun σ => (U.isLeast_bailoutCost hU ha0 ha1 hb0 hb1).2
    (U.orderCost_mem hU ha0 ha1 hb0 hb1 σ)
  refine le_antisymm (le_min (e0 ▸ hle _) (e1 ▸ hle _)) ?_
  obtain ⟨σ, -, hσ⟩ := U.exists_isLeast_orderCost hU ha0 ha1 hb0 hb1
  rw [bailoutCost, hσ.csInf_eq]
  rcases lt_or_gt_of_ne (fun h => h01 (σ.injective h)) with h | h
  · rw [U.two_orderCost hU ha0 hb0 hb1 h01 h]; exact min_le_left _ _
  · rw [U.two_orderCost hU ha0 hb0 hb1 h01.symm h]; exact min_le_right _ _

/-! ### Two banks: the three-phase constant -/

/-- The exact two-bank constant for `b < 1`, in its three phases. -/
noncomputable def twoBankConst (a b : ℝ) : ℝ :=
  if b * (1 + b) * (b - a) ≤ 1 - b then cConst a b
  else if (1 - b - b * (b - a)) * (1 - a * b) ^ 2 ≤ b ^ 2 * (b - a) * (1 - a) ^ 2 then
    (1 - a) * (1 - a * b) / (2 - a - a * b)
  else (1 - b) ^ 2 * (1 + b) / (√(1 - b - b * (b - a)) + b * √(b - a)) ^ 2

/-- The identity that organizes the three phases, with `s² = b² (b - a)`, `t² = 1 - b - b (b - a)`.
-/
theorem two_identity (a b p : ℝ) :
    (1 - b) ^ 2 * (1 + b) * (1 - b * (b - a) * p)
      = b ^ 2 * (b - a) * (1 - a + (a * (1 - b) - b * (b - a)) * p)
        + (1 - b - b * (b - a)) * (1 - a * b - b * (b - a) * p) := by ring

/-- It is enough to treat `u = 1`: one bank has no outside assets. -/
theorem two_reduce {a b κ : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1)
    (h : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (1 - a * b - b * (b - a) * p) * (1 - a + (a * (1 - b) - b * (b - a)) * p)
        ≤ κ * ((1 - b * (b - a) * p) * ((1 - a * b - b * (b - a) * p)
          + (1 - a + (a * (1 - b) - b * (b - a)) * p))))
    {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    (1 - a + a * (1 - b) * v - b * (b - a) * (u * v))
        * (1 - a + a * (1 - b) * u - b * (b - a) * (v * u))
      ≤ κ * ((1 - b * (b - a) * (u * v)) * ((1 - a + a * (1 - b) * v - b * (b - a) * (u * v))
        + (1 - a + a * (1 - b) * u - b * (b - a) * (v * u)))) := by
  have hb0 : 0 ≤ b := ha0.trans hab
  have hp0 : 0 ≤ u * v := mul_nonneg hu.1 hv.1
  have hp1 : u * v ≤ 1 := (mul_le_of_le_one_left hv.1 hu.2).trans hv.2
  have hσ : u + v ≤ 1 + u * v := by nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hv.2)]
  have hβ : 0 ≤ a * (1 - b) := mul_nonneg ha0 (sub_nonneg.2 hb1.le)
  have hq : 0 ≤ b * (b - a) := mul_nonneg hb0 (sub_nonneg.2 hab)
  have h1 := h (u * v) hp0 hp1
  rw [mul_comm v u]
  set p := u * v with hp
  set K := 1 - a - b * (b - a) * p with hK
  set D := κ * (1 - b * (b - a) * p) with hD
  have hKβ : a * (1 - b) ≤ K := by
    have h2 := mul_le_mul_of_nonneg_left hp1 hq
    have h3 := mul_nonneg (sub_nonneg.2 hb1.le) (show 0 ≤ 1 + b - 2 * a by linarith)
    rw [hK]; nlinarith
  have hsq : (a * (1 - b)) ^ 2 * p ≤ K ^ 2 := by
    have h2 := mul_le_mul hKβ hKβ hβ (hβ.trans hKβ)
    have h3 := mul_le_mul_of_nonneg_left hp1 (sq_nonneg (a * (1 - b)))
    nlinarith
  have hS0 : 0 ≤ a * (1 - b) * (u + v) := mul_nonneg hβ (add_nonneg hu.1 hv.1)
  have hK0 : 0 ≤ K := hβ.trans hKβ
  have e1 : (1 - a + a * (1 - b) * v - b * (b - a) * p) * (1 - a
      + a * (1 - b) * u - b * (b - a) * p)
      = K ^ 2 + K * (a * (1 - b) * (u + v)) + (a * (1 - b)) ^ 2 * p := by rw [hK, hp]; ring
  have e2 : κ * ((1 - b * (b - a) * p) * ((1 - a + a * (1 - b) * v - b * (b - a) * p)
        + (1 - a + a * (1 - b) * u - b * (b - a) * p))) = D * (2 * K + a * (1 - b) * (u + v)) := by
    rw [hK, hD]; ring
  have e3 : (1 - a * b - b * (b - a) * p) * (1 - a + (a * (1 - b) - b * (b - a)) * p)
      = K ^ 2 + K * (a * (1 - b) * (1 + p)) + (a * (1 - b)) ^ 2 * p := by rw [hK]; ring
  have e4 : κ * ((1 - b * (b - a) * p) * ((1 - a * b - b * (b - a) * p)
        + (1 - a + (a * (1 - b) - b * (b - a)) * p))) = D * (2 * K + a * (1 - b) * (1 + p)) := by
    rw [hK, hD]; ring
  rw [e1, e2]
  rw [e3, e4] at h1
  rcases le_total K D with hc | hc
  · have h2 := mul_le_mul_of_nonneg_right hc (add_nonneg (mul_nonneg two_pos.le hK0) hS0)
    nlinarith
  · have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ hβ) (sub_nonneg.2 hc)
    linarith

theorem not_phaseOne {a b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (h : ¬ b * (1 + b) * (b - a) ≤ 1 - b) :
    0 < b ∧ a < b := by
  rw [not_le] at h
  have h1 : 0 < b * (1 + b) * (b - a) := (sub_pos.2 hb1).trans h
  have hb : 0 < b := hb0.lt_of_ne fun h0 => by rw [← h0] at h1; simp at h1
  exact ⟨hb, sub_pos.1 (pos_of_mul_pos_right h1 (by positivity))⟩

/-- Phase III, `u = 1`. -/
theorem two_key_three {a b p : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1)
    (h : (1 - b - b * (b - a)) * (1 - a * b) ^ 2 ≤ b ^ 2 * (b - a) * (1 - a) ^ 2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - a * b - b * (b - a) * p) * (1 - a + (a * (1 - b) - b * (b - a)) * p)
      ≤ (1 - a) * (1 - a * b) / (2 - a - a * b) * ((1 - b * (b - a) * p)
        * ((1 - a * b - b * (b - a) * p) + (1 - a + (a * (1 - b) - b * (b - a)) * p))) := by
  have hb0 : 0 < b := ha0.trans_lt hab
  have hA : 0 < 1 - a := by linarith
  have hB : 0 < 1 - a * b := by nlinarith
  have hq : 0 < b * (b - a) := mul_pos hb0 (sub_pos.2 hab)
  have hκ : 0 < (1 - b) ^ 2 * (1 + b) := by have := sub_pos.2 hb1; positivity
  have hid := two_identity a b p
  have hgap : (1 - a * b) * (1 - a + (a * (1 - b) - b * (b - a)) * p)
      - (1 - a) * (1 - a * b - b * (b - a) * p) = p * (a * (1 - b) * (1 - b ^ 2)) := by ring
  have hgap0 : 0 ≤ p * (a * (1 - b) * (1 - b ^ 2)) :=
    mul_nonneg hp0 (mul_nonneg (mul_nonneg ha0 (sub_nonneg.2 hb1.le)) (by nlinarith))
  have hA1 : 0 < 1 - a * b - b * (b - a) * p := by nlinarith [mul_le_mul_of_nonneg_left hp1 hq.le]
  set A1 := 1 - a * b - b * (b - a) * p
  set A2 := 1 - a + (a * (1 - b) - b * (b - a)) * p
  set s2 := b ^ 2 * (b - a) with hs2
  set t2 := 1 - b - b * (b - a)
  set A := 1 - a
  set B := 1 - a * b
  have hs2' : 0 ≤ s2 := mul_nonneg (sq_nonneg b) (sub_nonneg.2 hab.le)
  have hA2 : 0 < A2 := pos_of_mul_pos_right (a := B) (by nlinarith [mul_pos hA hA1]) hB.le
  have h1 : 0 ≤ s2 * A * A2 - t2 * B * A1 := by
    have h2 : 0 ≤ B * (s2 * A * A2 - t2 * B * A1) := by
      have h3 := mul_nonneg (mul_nonneg hs2' hA.le) (hgap ▸ hgap0)
      have h4 := mul_nonneg (sub_nonneg.2 h) hA1.le
      nlinarith
    exact nonneg_of_mul_nonneg_right h2 hB
  have hsum : 2 - a - a * b = A + B := by simp only [A, B]; ring
  rw [hsum, div_mul_eq_mul_div, le_div_iff₀ (add_pos hA hB)]
  refine le_of_mul_le_mul_left ?_ hκ
  have h5 := mul_nonneg (hgap ▸ hgap0) h1
  have h6 : (1 - b) ^ 2 * (1 + b) * (A * B * ((1 - b * (b - a) * p) * (A1 + A2)))
      = A * B * (s2 * A2 + t2 * A1) * (A1 + A2) := by rw [← hid]; ring
  have h7 : (1 - b) ^ 2 * (1 + b) = s2 * A + t2 * B := by
    have := two_identity a b 0
    simp only [mul_zero, sub_zero, mul_one, add_zero] at this
    exact this
  rw [h6, h7]
  nlinarith

/-- Phase II, `u = 1`: a perfect square. -/
theorem two_key_two {a b p s t : ℝ} (hst : 0 < s + t) (hs : s ^ 2 = b ^ 2 * (b - a))
    (ht : t ^ 2 = 1 - b - b * (b - a)) :
    (1 - b) ^ 2 * (1 + b) / (t + s) ^ 2 * ((1 - b * (b - a) * p) * ((1 - a * b - b * (b - a) * p)
        + (1 - a + (a * (1 - b) - b * (b - a)) * p)))
      - (1 - a * b - b * (b - a) * p) * (1 - a + (a * (1 - b) - b * (b - a)) * p)
      = (s * (1 - a + (a * (1 - b) - b * (b - a)) * p) - t * (1 - a * b - b * (b - a) * p)) ^ 2
        / (t + s) ^ 2 := by
  have h0 : (t + s) ^ 2 ≠ 0 := by have : t + s ≠ 0 := by linarith
                                  positivity
  have hid := two_identity a b p
  rw [← hs, ← ht] at hid
  rw [div_mul_eq_mul_div, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, ← mul_assoc, hid]
  ring

/-- Upper bound of the ratio for two banks. -/
theorem bailoutCost_two_le (U : OpenNetwork 2) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) : U.bailoutCost a b ≤ U.S * twoBankConst a b := by
  by_cases hI : b * (1 + b) * (b - a) ≤ 1 - b
  · rw [twoBankConst, ite_eq_left hI, ← pairConst_phaseOne ha0 hb0 hb1 (Or.inr hI)]
    exact U.bailoutCost_le ha0 ha1 hb0 hb1
  obtain ⟨hb, hab⟩ := not_phaseOne hb0 hb1 hI
  have hkey : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (1 - a * b - b * (b - a) * p) * (1 - a + (a * (1 - b) - b * (b - a)) * p)
        ≤ twoBankConst a b * ((1 - b * (b - a) * p) * ((1 - a * b - b * (b - a) * p)
          + (1 - a + (a * (1 - b) - b * (b - a)) * p))) := by
    intro p hp0 hp1
    rw [twoBankConst, ite_eq_right hI]
    split_ifs with hIII
    · exact two_key_three ha0 hab hb1 hIII hp0 hp1
    · have hs : 0 < b * √(b - a) := mul_pos hb (Real.sqrt_pos.2 (sub_pos.2 hab))
      have ht0 : 0 ≤ 1 - b - b * (b - a) := by
        by_contra hneg
        exact hIII ((mul_nonpos_of_nonpos_of_nonneg (not_le.1 hneg).le (sq_nonneg _)).trans
          (mul_nonneg (mul_nonneg (sq_nonneg b) (sub_nonneg.2 hab.le)) (sq_nonneg _)))
      have := two_key_two (a := a) (b := b) (p := p) (s := b * √(b - a))
        (t := √(1 - b - b * (b - a))) (add_pos_of_pos_of_nonneg hs (Real.sqrt_nonneg _))
        (by rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hab.le)]) (Real.sq_sqrt ht0)
      rw [← sub_nonneg, this]; positivity
  have hred := U.reduce_isReduced
  refine (U.bailoutCost_le_reduce ha0 ha1 hb0 hb1.le).trans ?_
  rw [← U.reduce_S]
  set V := U.reduce
  have hV := V.bailoutCost_two hred ha0 ha1 hb0 hb1
  have h1 : V.bailoutCost a b ≤ V.r 0 * ell a b (V.z 0) (V.z 1) := hV ▸ min_le_left _ _
  have h2 : V.bailoutCost a b ≤ V.r 1 * ell a b (V.z 1) (V.z 0) := hV ▸ min_le_right _ _
  have hS : V.S = V.r 0 + V.r 1 := by rw [hred.S_eq, Fin.sum_univ_two]
  have hz0 := hred.z_mem 0
  have hz1 := hred.z_mem 1
  have h3 := two_reduce ha0 hab.le hb1 hkey hz0 hz1
  have hd := two_den_pos ha0 hb0 hb1 hz0 hz1
  rw [ell, mul_div_assoc', le_div_iff₀ hd] at h1
  rw [ell, mul_comm (V.z 1) (V.z 0), mul_div_assoc', le_div_iff₀ hd] at h2
  rw [mul_comm (V.z 1) (V.z 0)] at h3
  have hp1 : V.z 0 * V.z 1 ≤ 1 := (mul_le_of_le_one_left hz1.1 hz0.2).trans hz1.2
  have hq : 0 ≤ b * (b - a) := mul_nonneg hb0 (sub_nonneg.2 hab.le)
  have hN : 0 < 1 - a - b * (b - a) * (V.z 0 * V.z 1) := by
    have h4 := mul_le_mul_of_nonneg_left hp1 hq
    have h5 := mul_pos (sub_pos.2 hb1) (show 0 < 1 + b - a by linarith)
    nlinarith
  have hβ : 0 ≤ a * (1 - b) := mul_nonneg ha0 (sub_nonneg.2 hb1.le)
  set D := 1 - b * (b - a) * (V.z 0 * V.z 1)
  have hN1 : 0 < 1 - a + a * (1 - b) * V.z 1 - b * (b - a) * (V.z 0 * V.z 1) := by
    linarith [mul_nonneg hβ hz1.1]
  have hN2 : 0 < 1 - a + a * (1 - b) * V.z 0 - b * (b - a) * (V.z 0 * V.z 1) := by
    linarith [mul_nonneg hβ hz0.1]
  set N1 := 1 - a + a * (1 - b) * V.z 1 - b * (b - a) * (V.z 0 * V.z 1)
  set N2 := 1 - a + a * (1 - b) * V.z 0 - b * (b - a) * (V.z 0 * V.z 1)
  have h4 := mul_le_mul_of_nonneg_right h1 hN2.le
  have h5 := mul_le_mul_of_nonneg_right h2 hN1.le
  have h6 := mul_le_mul_of_nonneg_left h3 V.S_nonneg
  refine le_of_mul_le_mul_right ?_ (mul_pos hd (add_pos hN1 hN2))
  rw [hS] at h6 ⊢
  linarith

/-! ### The extremal pairs -/

/-- Two banks with `u = 1`: bank `0` has no outside assets, and `v = r 1 / c 1`. -/
noncomputable def pairNet (x y v : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hyx : v * y ≤ x) : OpenNetwork 2 where
  L := ![![0, x], ![y, 0]]
  e := ![0, x / v - x]
  d := ![y - x, x / v - y]
  nonneg i j := by
    fin_cases i <;> fin_cases j
    exacts [le_rfl, hx, hx.trans hxy, le_rfl]
  e_nonneg i := by
    fin_cases i
    · exact le_rfl
    · exact sub_nonneg.2 ((le_div_iff₀ hv0).2 (mul_le_of_le_one_right hx hv1))
  d_nonneg i := by
    fin_cases i
    · exact sub_nonneg.2 hxy
    · exact sub_nonneg.2 ((le_div_iff₀ hv0).2 (by rw [mul_comm]; exact hyx))
  diag i := by fin_cases i <;> rfl
  solvent i := by fin_cases i <;> simp [Fin.sum_univ_two]

section PairNet

variable {x y v : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hv0 : 0 < v) (hv1 : v ≤ 1) (hyx : v * y ≤ x)

theorem pairNet_c : (pairNet x y v hx hxy hv0 hv1 hyx).c 0 = y ∧
    (pairNet x y v hx hxy hv0 hv1 hyx).c 1 = x / v := by
  constructor <;> simp [c, pairNet, Fin.sum_univ_two]

theorem pairNet_r : (pairNet x y v hx hxy hv0 hv1 hyx).r 0 = y ∧
    (pairNet x y v hx hxy hv0 hv1 hyx).r 1 = x := by
  constructor <;> simp [r, pairNet, Fin.sum_univ_two]

theorem pairNet_isReduced : (pairNet x y v hx hxy hv0 hv1 hyx).IsReduced := by
  rw [IsReduced, Fin.forall_fin_two, (pairNet_c hx hxy hv0 hv1 hyx).1,
    (pairNet_c hx hxy hv0 hv1 hyx).2, (pairNet_r hx hxy hv0 hv1 hyx).1,
    (pairNet_r hx hxy hv0 hv1 hyx).2]
  constructor <;> simp [pairNet]

theorem pairNet_S : (pairNet x y v hx hxy hv0 hv1 hyx).S = x + y := by
  rw [(pairNet_isReduced hx hxy hv0 hv1 hyx).S_eq, Fin.sum_univ_two,
    (pairNet_r hx hxy hv0 hv1 hyx).1, (pairNet_r hx hxy hv0 hv1 hyx).2, add_comm]

end PairNet

/-- The ratio of the pair with equal order costs. -/
noncomputable def pairRatio (a b v : ℝ) : ℝ :=
  (1 - a * b - b * (b - a) * v) * (1 - a + (a * (1 - b) - b * (b - a)) * v)
    / ((1 - b * (b - a) * v) * ((1 - a * b - b * (b - a) * v)
      + (1 - a + (a * (1 - b) - b * (b - a)) * v)))

/-- Every ratio `pairRatio a b v` with `0 < v ≤ 1` is attained by a solvent two-bank network. -/
theorem exists_pairRatio (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) :
    ∃ U : OpenNetwork 2, 0 < U.S ∧ pairRatio a b v = U.bailoutCost a b / U.S := by
  have hβ : 0 ≤ a * (1 - b) := mul_nonneg ha0 (sub_nonneg.2 hb1.le)
  have hqA : b * (b - a) * v ≤ 1 - a := by
    have h1 : b * (b - a) ≤ 1 - a := by
      nlinarith [mul_nonneg hb0 (sub_nonneg.2 hb1.le),
          mul_nonneg (sub_nonneg.2 hb1.le) (sub_nonneg.2 ha1)]
    rcases le_total 0 (b * (b - a)) with h | h
    · exact (mul_le_of_le_one_right h hv1).trans h1
    · exact (mul_nonpos_of_nonpos_of_nonneg h hv0.le).trans (sub_nonneg.2 ha1)
  have h12 : 1 - a + (a * (1 - b) - b * (b - a)) * v ≤ 1 - a * b - b * (b - a) * v := by
    nlinarith [mul_nonneg hβ (sub_nonneg.2 hv1)]
  have hA2 : 0 ≤ 1 - a + (a * (1 - b) - b * (b - a)) * v := by nlinarith [mul_nonneg hβ hv0.le]
  have h21 : v * (1 - a * b - b * (b - a) * v) ≤ 1 - a + (a * (1 - b) - b * (b - a)) * v := by
    nlinarith [mul_nonneg (sub_nonneg.2 hv1) (sub_nonneg.2 hqA)]
  have hd := two_den_pos ha0 hb0 hb1 ⟨zero_le_one, le_rfl⟩ ⟨hv0.le, hv1⟩
  rw [one_mul] at hd
  have hA1 : 0 < 1 - a * b - b * (b - a) * v := by
    rcases ha0.eq_or_lt with h | h
    · rw [← h] at hd ⊢; linarith
    · nlinarith [mul_pos h (sub_pos.2 hb1)]
  rw [pairRatio]
  set A1 := 1 - a * b - b * (b - a) * v with hA1def
  set A2 := 1 - a + (a * (1 - b) - b * (b - a)) * v with hA2def
  refine ⟨pairNet A2 A1 v hA2 h12 hv0 hv1 h21, ?_, ?_⟩
  · rw [pairNet_S]; exact add_pos_of_nonneg_of_pos hA2 hA1
  have hred := pairNet_isReduced hA2 h12 hv0 hv1 h21
  have hz0 : (pairNet A2 A1 v hA2 h12 hv0 hv1 h21).z 0 = 1 := by
    rw [z, (pairNet_c _ _ _ _ _).1, (pairNet_r _ _ _ _ _).1, div_self hA1.ne']
  have hA2' : A2 ≠ 0 := fun h => by
    rw [h] at h21; exact absurd h21 (not_le.2 (mul_pos hv0 hA1))
  have hz1 : (pairNet A2 A1 v hA2 h12 hv0 hv1 h21).z 1 = v := by
    rw [z, (pairNet_c _ _ _ _ _).2, (pairNet_r _ _ _ _ _).2]; field_simp
  rw [bailoutCost_two _ hred ha0 ha1 hb0 hb1, hz0, hz1, (pairNet_r _ _ _ _ _).1,
    (pairNet_r _ _ _ _ _).2, pairNet_S]
  have e1 : ell a b 1 v = A2 / (1 - b * (b - a) * v) := by
    rw [ell, one_mul, hA2def]; congr 1; ring
  have e2 : ell a b v 1 = A1 / (1 - b * (b - a) * v) := by
    rw [ell, mul_one, hA1def, mul_one]; congr 1; ring
  rw [e1, e2, show A2 * (A1 / (1 - b * (b - a) * v)) = A1 * (A2 / (1 - b * (b - a) * v)) by ring,
    min_self, mul_div_assoc', div_div, add_comm A2 A1]

/-- The two-bank ratios. -/
def twoBankRatios (a b : ℝ) : Set ℝ :=
  {ρ | ∃ U : OpenNetwork 2, 0 < U.S ∧ ρ = U.bailoutCost a b / U.S}

/-- The ratios of solvent networks of every size. -/
def ratios (a b : ℝ) : Set ℝ :=
  {ρ | ∃ (n : ℕ) (U : OpenNetwork n), 0 < U.S ∧ ρ = U.bailoutCost a b / U.S}

theorem twoBankRatios_subset (a b : ℝ) : twoBankRatios a b ⊆ ratios a b :=
  fun _ ⟨U, h⟩ => ⟨2, U, h⟩

/-- **Theorem 3.** For `b < 1` the supremum of `B / S` over solvent two-bank networks is
`twoBankConst a b`. -/
theorem isLUB_two_bank (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    IsLUB (twoBankRatios a b) (twoBankConst a b) := by
  refine ⟨?_, fun M hM => ?_⟩
  · rintro _ ⟨U, hS, rfl⟩
    rw [div_le_iff₀ hS, mul_comm]; exact U.bailoutCost_two_le ha0 ha1 hb0 hb1
  have hM' : ∀ v : ℝ, 0 < v → v ≤ 1 → pairRatio a b v ≤ M := fun v h0 h1 =>
    hM (exists_pairRatio ha0 ha1 hb0 hb1 h0 h1)
  rw [twoBankConst]
  split_ifs with hI hIII
  · refine le_trans (le_of_eq ?_) (hM' 1 one_pos le_rfl)
    have hd := den_pos ha0 hb0 hb1
    have hb2 : 0 < 1 - b ^ 2 := by nlinarith
    rw [cConst, pairRatio]
    rw [show 1 - a * b - b * (b - a) * 1 = 1 - b ^ 2 by ring,
      show 1 - a + (a * (1 - b) - b * (b - a)) * 1 = 1 - b ^ 2 by ring,
      show 1 - b * (b - a) * 1 = 1 - b ^ 2 + a * b by ring]
    field_simp; ring
  · obtain ⟨hb, hab⟩ := not_phaseOne hb0 hb1 hI
    have hA : 0 < 1 - a := by linarith
    have hB : 0 < 1 - a * b := by nlinarith
    have hc : ContinuousAt (pairRatio a b) 0 := by
      have h1 : ContinuousAt (fun v : ℝ => (1 - a * b - b * (b - a) * v)
          * (1 - a + (a * (1 - b) - b * (b - a)) * v)) 0 := by fun_prop
      have h2 : ContinuousAt (fun v : ℝ => (1 - b * (b - a) * v) * ((1 - a * b - b * (b - a) * v)
          + (1 - a + (a * (1 - b) - b * (b - a)) * v))) 0 := by fun_prop
      refine h1.div h2 ?_
      simp only [mul_zero, sub_zero, add_zero, one_mul]; positivity
    have h0 : pairRatio a b 0 = (1 - a) * (1 - a * b) / (2 - a - a * b) := by
      simp only [pairRatio, mul_zero, sub_zero, add_zero, one_mul]
      congr 1 <;> ring
    rw [← h0]
    refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with v hv
    exact hM' v hv.1 hv.2
  · obtain ⟨hb, hab⟩ := not_phaseOne hb0 hb1 hI
    have ht0 : 0 ≤ 1 - b - b * (b - a) := by
      by_contra hneg
      exact hIII ((mul_nonpos_of_nonpos_of_nonneg (not_le.1 hneg).le (sq_nonneg _)).trans
        (mul_nonneg (mul_nonneg (sq_nonneg b) (sub_nonneg.2 hab.le)) (sq_nonneg _)))
    obtain ⟨s, hs, hs0, hs2⟩ : ∃ s, s = b * √(b - a) ∧ 0 < s ∧ s ^ 2 = b ^ 2 * (b - a) :=
      ⟨_, rfl, mul_pos hb (Real.sqrt_pos.2 (sub_pos.2 hab)),
        by rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hab.le)]⟩
    obtain ⟨t, ht, htn, ht2⟩ : ∃ t, t = √(1 - b - b * (b - a)) ∧ 0 ≤ t ∧
        t ^ 2 = 1 - b - b * (b - a) := ⟨_, rfl, Real.sqrt_nonneg _, Real.sq_sqrt ht0⟩
    rw [← hs, ← ht]
    have hA : 0 < 1 - a := by linarith
    have hB : 0 < 1 - a * b := by nlinarith
    have hb2 : 0 < 1 - b ^ 2 := by nlinarith
    have hts : t < s := by
      refine lt_of_pow_lt_pow_left₀ 2 hs0.le ?_
      rw [ht2, hs2]; rw [not_le] at hI; nlinarith
    have hnum : 0 < t * (1 - a * b) - s * (1 - a) := by
      rw [sub_pos]
      refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg htn hB.le) ?_
      rw [mul_pow, mul_pow, ht2, hs2]; exact not_le.1 hIII
    have hgap : s * (a * (1 - b) - b * (b - a)) + b * (b - a) * t - (t * (1 - a * b) - s * (1 - a))
        = (s - t) * (1 - b ^ 2) := by ring
    have hgap0 := mul_pos (sub_pos.2 hts) hb2
    have hden : 0 < s * (a * (1 - b) - b * (b - a)) + b * (b - a) * t := by linarith
    set v := (t * (1 - a * b) - s * (1 - a)) / (s * (a * (1 - b) - b * (b - a)) + b * (b - a) * t)
      with hv
    have hv0 : 0 < v := div_pos hnum hden
    have hv1 : v ≤ 1 := (div_le_one hden).2 (by linarith)
    have hvd : v * (s * (a * (1 - b) - b * (b - a)) + b * (b - a) * t)
        = t * (1 - a * b) - s * (1 - a) := div_mul_cancel₀ _ hden.ne'
    refine le_trans (le_of_eq ?_) (hM' v hv0 hv1)
    have hk := two_key_two (p := v) (add_pos_of_pos_of_nonneg hs0 htn) hs2 ht2
    have hz : s * (1 - a + (a * (1 - b) - b * (b - a)) * v) - t * (1 - a * b - b * (b - a) * v)
        = 0 := by linear_combination hvd
    rw [hz, zero_pow two_ne_zero, zero_div, sub_eq_zero] at hk
    have hd := two_den_pos ha0 hb0 hb1 ⟨zero_le_one, le_rfl⟩ ⟨hv0.le, hv1⟩
    rw [one_mul] at hd
    have hq : 0 < b * (b - a) := mul_pos hb (sub_pos.2 hab)
    have hA1 : 0 < 1 - a * b - b * (b - a) * v := by
      nlinarith [mul_le_mul_of_nonneg_left hv1 hq.le]
    have hA2 : 0 ≤ 1 - a + (a * (1 - b) - b * (b - a)) * v := by
      have : s * (1 - a + (a * (1 - b) - b * (b - a)) * v) = t * (1 - a * b - b * (b - a) * v) :=
        sub_eq_zero.1 hz
      exact nonneg_of_mul_nonneg_right (this ▸ mul_nonneg htn hA1.le) hs0
    rw [pairRatio, eq_div_iff (mul_pos hd (add_pos_of_pos_of_nonneg hA1 hA2)).ne']
    exact hk

/-- Outside phase I, and for `a > 0`, the two-bank constant exceeds the balanced one. -/
theorem cConst_lt_twoBankConst (ha0 : 0 < a) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hI : ¬ b * (1 + b) * (b - a) ≤ 1 - b) : cConst a b < twoBankConst a b := by
  obtain ⟨hb, hab⟩ := not_phaseOne hb0 hb1 hI
  have hd := den_pos ha0.le hb0 hb1
  have hA : 0 < 1 - a := by linarith
  have hB : 0 < 1 - a * b := by nlinarith
  have hAB : 1 - a < 1 - a * b := by nlinarith
  have h1b := sub_pos.2 hb1
  have hs2 : 0 < b ^ 2 * (b - a) := mul_pos (by positivity) (sub_pos.2 hab)
  have hκ : (1 - b) * (1 - b ^ 2 + a * b)
      = b ^ 2 * (b - a) + (1 - b - b * (b - a)) := by ring
  rw [twoBankConst, ite_eq_right hI, cConst]
  split_ifs with hIII
  · have hs : 0 < 2 - a - a * b := by linarith
    rw [div_lt_div_iff₀ (by positivity) hs]
    have h1 : 0 < b ^ 2 * (b - a) * (1 - a) - (1 - b - b * (b - a)) * (1 - a * b) := by
      refine pos_of_mul_pos_right (a := 1 - a * b) ?_ hB.le
      nlinarith [mul_pos (mul_pos hs2 hA) (sub_pos.2 hAB)]
    have h2 := mul_pos (sub_pos.2 hAB) h1
    have h3 : (1 - b) * ((1 - a) * (1 - a * b) * (2 * (1 - b ^ 2 + a * b))
        - (1 - b ^ 2) * (2 - a - a * b)) = (1 - a * b - (1 - a))
        * (b ^ 2 * (b - a) * (1 - a) - (1 - b - b * (b - a)) * (1 - a * b)) := by ring
    have h4 := pos_of_mul_pos_right (h3 ▸ h2) h1b.le
    linarith
  · have ht0 : 0 ≤ 1 - b - b * (b - a) := by
      by_contra hneg
      exact hIII ((mul_nonpos_of_nonpos_of_nonneg (not_le.1 hneg).le (sq_nonneg _)).trans
        (mul_nonneg hs2.le (sq_nonneg _)))
    obtain ⟨s, hs, hs0, hs2'⟩ : ∃ s, s = b * √(b - a) ∧ 0 < s ∧ s ^ 2 = b ^ 2 * (b - a) :=
      ⟨_, rfl, mul_pos hb (Real.sqrt_pos.2 (sub_pos.2 hab)),
        by rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hab.le)]⟩
    obtain ⟨t, ht, htn, ht2⟩ : ∃ t, t = √(1 - b - b * (b - a)) ∧ 0 ≤ t ∧
        t ^ 2 = 1 - b - b * (b - a) := ⟨_, rfl, Real.sqrt_nonneg _, Real.sq_sqrt ht0⟩
    rw [← hs, ← ht]
    have hts : t < s := by
      refine lt_of_pow_lt_pow_left₀ 2 hs0.le ?_
      rw [ht2, hs2']; rw [not_le] at hI; nlinarith
    rw [← hs2', ← ht2] at hκ
    have hpos : 0 < (t + s) ^ 2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hpos]
    have h5 : (t + s) ^ 2 < 2 * ((1 - b) * (1 - b ^ 2 + a * b)) := by
      rw [hκ]; nlinarith [mul_pos (sub_pos.2 hts) (sub_pos.2 hts)]
    have h6 := mul_lt_mul_of_pos_left h5 (show 0 < 1 - b ^ 2 by nlinarith)
    linarith

/-! ### The edge `b = 1` -/

theorem bailoutCost_anti {a' b' : ℝ} (ha0 : 0 ≤ a) (haa : a ≤ a') (ha1 : a' ≤ 1) (hb0 : 0 ≤ b)
    (hbb : b ≤ b') (hb1 : b' ≤ 1) : U.bailoutCost a' b' ≤ U.bailoutCost a b := by
  refine le_csInf ⟨_, U.clearingCosts_nonempty a b⟩ ?_
  rintro t ⟨s, hs, hc, rfl⟩
  exact csInf_le (U.bddBelow_clearingCosts a' b')
    ⟨s, hs, hc.mono_rates U ha0 haa ha1 hb0 hbb hb1 hs, rfl⟩

/-- At `b = 1` every solvent network has `B ≤ S (1 - a) / 2`. -/
theorem bailoutCost_boundary_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    U.bailoutCost a 1 ≤ U.S * ((1 - a) / 2) := by
  rcases ha0.eq_or_lt with h | h
  · subst h
    refine (U.bailoutCost_anti le_rfl le_rfl zero_le_one (b :=
        0) le_rfl zero_le_one le_rfl).trans ?_
    have := U.bailoutCost_le (a := 0) (b := 0) le_rfl zero_le_one le_rfl one_pos
    simpa [pairConst] using this
  · have hc : ContinuousAt (fun b => U.S * (pairConst a b / 2)) 1 := by
      have h1 : ContinuousAt (fun b : ℝ => 1 - b ^ 2) 1 := by fun_prop
      have h2 : ContinuousAt (fun b : ℝ => 1 - b ^ 2 + a * b) 1 := by fun_prop
      have h3 : ContinuousAt (fun b : ℝ => (2 - a - a * b) / 2) 1 := by fun_prop
      have h4 : (1 : ℝ) - 1 ^ 2 + a * 1 ≠ 0 := by norm_num; exact h.ne'
      exact continuousAt_const.mul (((h1.div h2 h4).sup h3).div_const 2)
    have h1 : U.S * (pairConst a 1 / 2) = U.S * ((1 - a) / 2) := by
      have e : (2 - a - a * 1) / 2 = 1 - a := by ring
      rw [pairConst, e]
      norm_num [ha1]
    rw [← h1]
    refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with b hb
    exact (U.bailoutCost_anti ha0 le_rfl ha1 hb.1.le hb.2.le le_rfl).trans
      (U.bailoutCost_le ha0 ha1 hb.1.le hb.2)

/-- Lower bound at `b = 1` for the unit pair in which bank `1` has a large outside book. -/
theorem pairNet_boundary_lower (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    (1 - a) * (1 - v) / (1 - v + a * v) ≤ (pairNet 1 1 v zero_le_one le_rfl hv0 hv1.le
      (by rw [mul_one]; exact hv1.le)).bailoutCost a 1 := by
  have hyx : v * 1 ≤ 1 := by rw [mul_one]; exact hv1.le
  change _ ≤ (pairNet 1 1 v zero_le_one le_rfl hv0 hv1.le hyx).bailoutCost a 1
  set U := pairNet 1 1 v zero_le_one le_rfl hv0 hv1.le hyx with hU
  obtain ⟨hc0, hc1⟩ : U.c 0 = 1 ∧ U.c 1 = 1 / v := pairNet_c _ _ _ _ _
  have he0 : U.e 0 = 0 := rfl
  have he1 : U.e 1 = 1 / v - 1 := rfl
  have hin0 : ∀ p : Fin 2 → ℝ, U.inflow p 0 = v * p 1 := fun p => by
    simp only [inflow, Q_apply, P, Fin.sum_univ_two, hc0, hc1, U.diag]
    rw [show U.L 1 0 = 1 from rfl]; simp
  have hin1 : ∀ p : Fin 2 → ℝ, U.inflow p 1 = p 0 := fun p => by
    simp only [inflow, Q_apply, P, Fin.sum_univ_two, hc0, hc1, U.diag]
    rw [show U.L 0 1 = 1 from rfl]; simp
  have h1v := sub_pos.2 hv1
  have hav := mul_nonneg ha0 hv0.le
  have hden : 0 < 1 - v + a * v := by linarith
  refine le_csInf ⟨_, U.clearingCosts_nonempty a 1⟩ ?_
  rintro _ ⟨s, hs, hc, rfl⟩
  by_contra hcon
  rw [not_le, lt_div_iff₀ hden, Fin.sum_univ_two] at hcon
  have h0 := hs 0
  have h1 := hs 1
  set P0 := a + a * (s 0 + v * s 1) / (1 - v) with hP0
  have hPe : P0 * (1 - v) = a * (1 - v) + a * (s 0 + v * s 1) := by
    rw [hP0, add_mul, div_mul_cancel₀ _ h1v.ne']
  have hvs := mul_nonneg hv0.le h1
  have hP0n : 0 ≤ P0 := by rw [hP0]; positivity
  have hvP : v * (a * (1 / v - 1 + s 1) + P0) = P0 - a * s 0 := by
    have : v * (1 / v) = 1 := mul_one_div_cancel hv0.ne'
    linear_combination a * this - hPe
  have hcoef : a ≤ 1 - v + a * v := by nlinarith [mul_nonneg (sub_nonneg.2 ha1) h1v.le]
  have t0 : (1 - a) * s 0 + P0 < 1 := by
    refine lt_of_mul_lt_mul_right (a := 1 - v) ?_ h1v.le
    have h3 := mul_nonneg h1 (show 0 ≤ 1 - v by linarith)
    nlinarith
  have t1 : s 1 + P0 < 1 := by
    refine lt_of_mul_lt_mul_right (a := 1 - v) ?_ h1v.le
    have h3 := mul_nonneg h0 (sub_nonneg.2 hcoef)
    nlinarith
  have hP1n : 0 ≤ a * (1 / v - 1 + s 1) + P0 := by
    have : 0 ≤ 1 / v - 1 := sub_nonneg.2 ((le_div_iff₀ hv0).2 (by linarith))
    positivity
  have f1 : a * (1 / v - 1 + s 1) + P0 < 1 / v := by
    have : 0 ≤ 1 / v - 1 := sub_nonneg.2 ((le_div_iff₀ hv0).2 (by linarith))
    have := mul_le_of_le_one_left (add_nonneg this h1) ha1
    linarith
  have hfix : U.Phi a 1 s ![P0, a * (1 / v - 1 + s 1) + P0] = ![P0, a * (1 / v - 1 + s 1) + P0] :=
      by
    funext i
    fin_cases i
    · have h7 : U.inflow ![P0, a * (1 / v - 1 + s 1) + P0] 0 = P0 - a * s 0 :=
        (hin0 _).trans hvP
      change U.Phi a 1 s _ 0 = P0
      unfold Phi
      rw [ite_eq_right (by rw [hc0, he0, h7]; linarith), he0, h7]; ring
    · have h7 : U.inflow ![P0, a * (1 / v - 1 + s 1) + P0] 1 = P0 := hin1 _
      change U.Phi a 1 s _ 1 = a * (1 / v - 1 + s 1) + P0
      unfold Phi
      rw [ite_eq_right (by rw [hc1, he1, h7]; linarith), he1, h7, one_mul]
  have h5 := hc _ (by rw [Fin.forall_fin_two]; exact ⟨hP0n, hP1n⟩)
    (by rw [Fin.forall_fin_two, hc0, hc1]
        exact ⟨by change P0 ≤ 1; linarith, f1.le⟩) hfix
  have h6 : P0 = 1 := (congrFun h5 0).trans hc0
  linarith

/-- **The edge `b = 1`.** The supremum of `B / S` is `(1 - a) / 2`, both for two banks and for
networks of every size. -/
theorem isLUB_boundary (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsLUB (twoBankRatios a 1) ((1 - a) / 2) ∧ IsLUB (ratios a 1) ((1 - a) / 2) := by
  have hup : (1 - a) / 2 ∈ upperBounds (ratios a 1) := by
    rintro _ ⟨n, U, hS, rfl⟩
    rw [div_le_iff₀ hS, mul_comm]; exact U.bailoutCost_boundary_le ha0 ha1
  have hlow : ∀ M ∈ upperBounds (twoBankRatios a 1), (1 - a) / 2 ≤ M := by
    intro M hM
    have hc : ContinuousAt (fun v : ℝ => (1 - a) * (1 - v) / (1 - v + a * v) / 2) 0 := by
      have h1 : ContinuousAt (fun v : ℝ => (1 - a) * (1 - v)) 0 := by fun_prop
      have h2 : ContinuousAt (fun v : ℝ => 1 - v + a * v) 0 := by fun_prop
      exact (h1.div h2 (by norm_num)).div_const 2
    have h0 : (1 - a) * (1 - 0) / (1 - 0 + a * 0) / 2 = (1 - a) / 2 := by norm_num
    rw [← h0]
    refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv
    have hS := pairNet_S zero_le_one le_rfl hv.1 hv.2.le (y := 1) (by rw [mul_one]; exact hv.2.le)
    have h2 := pairNet_boundary_lower ha0 ha1 hv.1 hv.2
    refine le_trans ?_ (hM ⟨_, by rw [hS]; norm_num, rfl⟩)
    rw [hS]; norm_num
    linarith
  exact ⟨⟨fun ρ h => hup (twoBankRatios_subset a 1 h), hlow⟩,
    ⟨hup, fun M hM => hlow M fun ρ h => hM (twoBankRatios_subset a 1 h)⟩⟩

/-! ### Networks of every size -/

/-- **Phase I and the axis `a = 0`.** The balanced constant is the exact maximum of `B / S` over all
solvent networks. -/
theorem isGreatest_phaseOne (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (h : a = 0 ∨ b * (1 + b) * (b - a) ≤ 1 - b) : IsGreatest (ratios a b) (cConst a b) := by
  constructor
  · refine ⟨2, K2.toOpen, ?_, ?_⟩
    · rw [toOpen_S]; exact K2.W_pos
    · rw [toOpen_S, toOpen_bailoutCost, (bailoutCost_K2 ha0 ha1 hb0 hb1).2,
        mul_div_cancel_right₀ _ K2.W_pos.ne']
  · rintro _ ⟨n, U, hS, rfl⟩
    rw [div_le_iff₀ hS, mul_comm, ← pairConst_phaseOne ha0 hb0 hb1 h]
    exact U.bailoutCost_le ha0 ha1 hb0 hb1

/-- **Survival of the balanced constant.** For `b < 1`, `c(a,b)` bounds `B / S` for all solvent
networks if and only if `a = 0` or `b (1 + b) (b - a) ≤ 1 - b`. -/
theorem balanced_survives_iff (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    cConst a b ∈ upperBounds (ratios a b) ↔ a = 0 ∨ b * (1 + b) * (b - a) ≤ 1 - b := by
  refine ⟨fun h => ?_, fun h => (isGreatest_phaseOne ha0 ha1 hb0 hb1 h).2⟩
  by_contra hcon
  push Not at hcon
  have h1 := (isLUB_two_bank ha0 ha1 hb0 hb1).2 fun ρ hρ => h (twoBankRatios_subset a b hρ)
  exact absurd h1 (not_le.2 (cConst_lt_twoBankConst (ha0.lt_of_ne (Ne.symm hcon.1)) hb0 hb1
    (not_le.2 hcon.2)))

/-- **Phases II and III.** The supremum over all solvent networks lies between the two-bank constant
and `(2 - a - a b) / 4`. -/
theorem phaseTwoThree_bounds (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (h : 1 - b < b * (1 + b) * (b - a)) {M : ℝ} (hM : IsLUB (ratios a b) M) :
    twoBankConst a b ≤ M ∧ M ≤ (2 - a - a * b) / 4 := by
  refine ⟨(isLUB_two_bank ha0 ha1 hb0 hb1).2 fun ρ hρ => hM.1 (twoBankRatios_subset a b hρ),
    hM.2 ?_⟩
  rintro _ ⟨n, U, hS, rfl⟩
  rw [div_le_iff₀ hS, mul_comm, ← pairConst_phaseTwoThree ha0 hb0 hb1 h]
  exact U.bailoutCost_le ha0 ha1 hb0 hb1

end OpenNetwork

end RogersVeraart
