module

public import MOTComonotone.Defs

/-!
# The sharp market and the pair-shortcut counterexample (Sections 6 and 10)

The unrestricted optimum of the sharp market is `1`, the comonotone optimum is `7/8`.
-/

@[expose] public section

namespace MOTComonotone

open Finsupp (single)

noncomputable section

/-! ### Certificates usable for every market -/

/-- `c(y) ≤ 2 y₁ + y₃` on the unit cube. -/
theorem payoff_le {y : Fin 3 → ℝ} (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    payoff y ≤ 2 * y 0 + y 2 := by
  obtain ⟨h0, h0'⟩ := hy 0
  obtain ⟨h1, h1'⟩ := hy 1
  obtain ⟨h2, h2'⟩ := hy 2
  unfold payoff
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1'), mul_nonneg h0 (sub_nonneg.mpr h2'),
    mul_nonneg h2 (sub_nonneg.mpr h1')]

theorem single_nonneg' {α : Type*} (a : α) {p : ℝ} (hp : 0 ≤ p) (x : α) : 0 ≤ single a p x := by
  classical
  rw [Finsupp.single_apply]; split_ifs <;> simp [hp]

theorem mem_support_add {α : Type*} {P Q : α →₀ ℝ} {x : α} (h : x ∈ (P + Q).support) :
    x ∈ P.support ∨ x ∈ Q.support := by
  classical
  exact Finset.mem_union.mp (Finsupp.support_add h)

theorem mem_support_single {α : Type*} {a : α} {p : ℝ} {x : α} (h : x ∈ (single a p).support) :
    x = a := by
  classical
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset h)

/-! ### The sharp market -/

/-- Date-one marginals `(δ₀+δ_½)/2, (δ_½+δ₁)/2, δ_½`. -/
def sharpInit : Fin 3 → ℝ →₀ ℝ :=
  ![single 0 (1/2) + single (1/2) (1/2), single (1/2) (1/2) + single 1 (1/2), single (1/2) 1]

/-- Date-two marginals `(3δ₀+δ₁)/4, (δ₀+3δ₁)/4, (δ₀+2δ_½+δ₁)/4`. -/
def sharpTerm : Fin 3 → ℝ →₀ ℝ :=
  ![single 0 (3/4) + single 1 (1/4), single 0 (1/4) + single 1 (3/4),
    single 0 (1/4) + single (1/2) (1/2) + single 1 (1/4)]

/-- The unrestricted optimizer. -/
def sharpFree : PathLaw 3 :=
  single (![1/2, 1/2, 1/2], ![0, 0, 0]) (1/4) + single (![1/2, 1/2, 1/2], ![1, 1, 1]) (1/4)
    + single (![0, 1, 1/2], ![0, 1, 1/2]) (1/2)

/-- The comonotone date-one optimizer. -/
def sharpUp : PathLaw 3 :=
  single (![0, 1/2, 1/2], ![0, 0, 0]) (1/4) + single (![0, 1/2, 1/2], ![0, 1, 1]) (1/4)
    + single (![1/2, 1, 1/2], ![0, 1, 1/2]) (1/4) + single (![1/2, 1, 1/2], ![1, 1, 1/2]) (1/4)

/-- Discharge `IsUnitLaw` for a sum of explicit atoms. -/
macro "unit_atoms" : tactic => `(tactic| (
  refine ⟨fun x => ?_, by norm_num, fun x hx => ?_⟩
  · repeat rw [add_apply]
    repeat' first
      | refine add_nonneg ?_ ?_
      | refine single_nonneg' _ (by norm_num) _
  · repeat' (rcases mem_support_add hx with hx | hx)
    all_goals (rw [mem_support_single hx]; norm_num)))

theorem sharpInit_unit (i : Fin 3) : IsUnitLaw (sharpInit i) := by
  fin_cases i <;> dsimp [sharpInit] <;> unit_atoms

theorem sharpTerm_unit (i : Fin 3) : IsUnitLaw (sharpTerm i) := by
  fin_cases i <;> dsimp [sharpTerm] <;> unit_atoms

theorem sharpFree_isMartingaleLaw : IsMartingaleLaw sharpInit sharpTerm sharpFree := by
  refine .of_test sharpInit_unit sharpTerm_unit (fun z => ?_) (fun i f => ?_) (fun i f => ?_)
    (fun g i => ?_)
  · simp only [sharpFree, add_apply]
    repeat' first
      | refine add_nonneg ?_ ?_
      | refine single_nonneg' _ (by norm_num) _
  · fin_cases i <;> simp [sharpFree, sharpInit] <;> ring
  · fin_cases i <;> simp [sharpFree, sharpTerm] <;> ring
  · fin_cases i <;> simp [sharpFree] <;> ring

theorem sharpUp_isMartingaleLaw : IsMartingaleLaw sharpInit sharpTerm sharpUp := by
  refine .of_test sharpInit_unit sharpTerm_unit (fun z => ?_) (fun i f => ?_) (fun i f => ?_)
    (fun g i => ?_)
  · simp only [sharpUp, add_apply]
    repeat' first
      | refine add_nonneg ?_ ?_
      | refine single_nonneg' _ (by norm_num) _
  · fin_cases i <;> simp [sharpUp, sharpInit] <;> ring
  · fin_cases i <;> simp [sharpUp, sharpTerm] <;> ring
  · fin_cases i <;> simp [sharpUp] <;> ring

theorem sharpUp_isComonotone : IsComonotone sharpUp := by
  have h : ∀ z ∈ sharpUp.support, z.1 = ![0, 1/2, 1/2] ∨ z.1 = ![1/2, 1, 1/2] := by
    intro z hz
    rcases mem_support_add hz with hz | hz
    · rcases mem_support_add hz with hz | hz
      · rcases mem_support_add hz with hz | hz <;> rw [mem_support_single hz] <;> simp
      · rw [mem_support_single hz]; simp
    · rw [mem_support_single hz]; simp
  have hle : (![0, 1/2, 1/2] : Fin 3 → ℝ) ≤ ![1/2, 1, 1/2] := by
    intro i; fin_cases i <;> norm_num
  intro z hz z' hz'
  rcases h z hz with h1 | h1 <;> rcases h z' hz' with h2 | h2 <;> rw [h1, h2]
  · exact Or.inl le_rfl
  · exact Or.inl hle
  · exact Or.inr hle
  · exact Or.inl le_rfl

theorem sharpFree_value : value sharpFree = 1 := by
  simp [value, sharpFree, payoff]; norm_num

theorem sharpUp_value : value sharpUp = 7 / 8 := by
  simp [value, sharpUp, payoff]; norm_num

/-- Every martingale law of the sharp market has payoff at most `1`. -/
theorem sharp_unrestricted_le {π : PathLaw 3} (h : IsMartingaleLaw sharpInit sharpTerm π) :
    value π ≤ 1 := by
  have h1 : value π ≤ E π fun z => 2 * z.2 0 + z.2 2 :=
    E_mono h.nonneg fun z hz => payoff_le fun i => (h.unit z hz i).2
  have h2 : E π (fun z => 2 * z.2 0 + z.2 2) = 1 := by
    rw [E_fadd, E_fmul, h.E_terminal 0 (fun y => y), h.E_terminal 2 (fun y => y)]
    simp [sharpTerm]; norm_num
  linarith

/-- In the sharp market a comonotone date-one law lives on the rows `(0,½,½)` and `(½,1,½)`. -/
theorem sharp_rows {π : PathLaw 3} (h : IsMartingaleLaw sharpInit sharpTerm π)
    (hc : IsComonotone π) : ∀ z ∈ π.support,
      (z.1 0 = 0 ∧ z.1 1 = 1/2 ∧ z.1 2 = 1/2) ∨ (z.1 0 = 1/2 ∧ z.1 1 = 1 ∧ z.1 2 = 1/2) := by
  have r0 : ∀ z ∈ π.support, z.1 0 = 0 ∨ z.1 0 = 1/2 := fun z hz =>
    (mem_support_add (h.mem_supports hz 0).1).imp mem_support_single mem_support_single
  have r1 : ∀ z ∈ π.support, z.1 1 = 1/2 ∨ z.1 1 = 1 := fun z hz =>
    (mem_support_add (h.mem_supports hz 1).1).imp mem_support_single mem_support_single
  have r2 : ∀ z ∈ π.support, z.1 2 = 1/2 := fun z hz =>
    mem_support_single (h.mem_supports hz 2).1
  -- the signed quantity `P(½,½) - P(0,1)` vanishes
  have hzero : E π (fun z => 2 * z.1 0 - (2 * z.1 1 - 1)) = 0 := by
    rw [E_fsub, E_fsub, E_fmul, E_fmul, h.E_initial 0 (fun y => y), h.E_initial 1 (fun y => y),
      h.total]
    simp [sharpInit]; norm_num
  -- by comonotonicity the integrand has a constant sign
  have hall : ∀ z ∈ π.support, 2 * z.1 0 - (2 * z.1 1 - 1) = 0 := by
    by_cases hex : ∃ z ∈ π.support, z.1 0 = 0 ∧ z.1 1 = 1
    · obtain ⟨w, hw, hw0, hw1⟩ := hex
      have hle : ∀ z ∈ π.support, 0 ≤ -(2 * z.1 0 - (2 * z.1 1 - 1)) := by
        intro z hz
        rcases r0 z hz with h0 | h0 <;> rcases r1 z hz with h1 | h1 <;> rw [h0, h1] <;> norm_num
        rcases hc z hz w hw with hle | hle
        · have := hle 0; rw [h0, hw0] at this; norm_num at this
        · have := hle 1; rw [h1, hw1] at this; norm_num at this
      have h0 : ∑ z ∈ π.support, π z * -(2 * z.1 0 - (2 * z.1 1 - 1)) = 0 := by
        have : ∑ z ∈ π.support, π z * -(2 * z.1 0 - (2 * z.1 1 - 1))
            = -E π (fun z => 2 * z.1 0 - (2 * z.1 1 - 1)) := by
          rw [E, Finsupp.sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hzero, neg_zero]
      intro z hz
      have := (Finset.sum_eq_zero_iff_of_nonneg fun z hz =>
        mul_nonneg (h.nonneg z) (hle z hz)).mp h0 z hz
      have := (mul_eq_zero.mp this).resolve_left (pos_of_mem_support h.nonneg hz).ne'
      linarith
    · have hge : ∀ z ∈ π.support, 0 ≤ 2 * z.1 0 - (2 * z.1 1 - 1) := by
        intro z hz
        rcases r0 z hz with h0 | h0 <;> rcases r1 z hz with h1 | h1
        · rw [h0, h1]; norm_num
        · exact absurd ⟨z, hz, h0, h1⟩ hex
        · rw [h0, h1]; norm_num
        · rw [h0, h1]; norm_num
      intro z hz
      have := (Finset.sum_eq_zero_iff_of_nonneg fun z hz =>
        mul_nonneg (h.nonneg z) (hge z hz)).mp hzero z hz
      exact (mul_eq_zero.mp this).resolve_left (pos_of_mem_support h.nonneg hz).ne'
  intro z hz
  have := hall z hz
  rcases r0 z hz with h0 | h0
  · exact Or.inl ⟨h0, by rw [h0] at this; linarith, r2 z hz⟩
  · exact Or.inr ⟨h0, by rw [h0] at this; linarith, r2 z hz⟩

/-- **Dual certificate.** Every comonotone date-one law of the sharp market has payoff at most
`7/8`.  Row prices are `1/4, 5/4`, the third terminal price is `½ 1{y₃ = 1}`, and the hedges are
`(2, ½, 0)` and `(3/2, 0, 1)`. -/
theorem sharp_comonotone_le {π : PathLaw 3} (h : IsMartingaleLaw sharpInit sharpTerm π)
    (hc : IsComonotone π) : value π ≤ 7 / 8 := by
  have hdual : ∀ z ∈ π.support, payoff z.2 ≤
      ((1/4 + 2 * z.1 0) + (if z.2 2 = 1 then 1/2 else 0))
        + ((2 - z.1 0) * (z.2 0 - z.1 0) + (1/2 - z.1 0) * (z.2 1 - z.1 1)
          + (2 * z.1 0) * (z.2 2 - z.1 2)) := by
    intro z hz
    have t0 : z.2 0 = 0 ∨ z.2 0 = 1 :=
      (mem_support_add (h.mem_supports hz 0).2).imp mem_support_single mem_support_single
    have t1 : z.2 1 = 0 ∨ z.2 1 = 1 :=
      (mem_support_add (h.mem_supports hz 1).2).imp mem_support_single mem_support_single
    have t2 : (z.2 2 = 0 ∨ z.2 2 = 1/2) ∨ z.2 2 = 1 :=
      (mem_support_add (h.mem_supports hz 2).2).imp
        (fun h => (mem_support_add h).imp mem_support_single mem_support_single)
        mem_support_single
    unfold payoff
    rcases sharp_rows h hc z hz with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h0, h1, h2] <;>
      rcases t0 with t0 | t0 <;> rcases t1 with t1 | t1 <;> rcases t2 with (t2 | t2) | t2 <;>
      rw [t0, t1, t2] <;> norm_num
  refine (E_mono h.nonneg hdual).trans (le_of_eq ?_)
  rw [E_fadd, E_fadd, E_fadd, E_fadd, E_fadd, E_const_of_total h.total, E_fmul,
    h.E_initial 0 (fun x => x), h.E_terminal 2 (fun y => if y = 1 then 1/2 else 0),
    h.test (fun x => 2 - x 0) 0, h.test (fun x => 1/2 - x 0) 1, h.test (fun x => 2 * x 0) 2]
  simp [sharpInit, sharpTerm]; norm_num

/-- The unrestricted optimum of the sharp market is `1`. -/
theorem sharp_unrestricted_optimum :
    IsGreatest {v | ∃ π, IsMartingaleLaw sharpInit sharpTerm π ∧ v = value π} 1 :=
  ⟨⟨sharpFree, sharpFree_isMartingaleLaw, sharpFree_value.symm⟩,
    fun _ ⟨_, h, hv⟩ => hv ▸ sharp_unrestricted_le h⟩

/-- The comonotone date-one optimum of the sharp market is `7/8`. -/
theorem sharp_comonotone_optimum :
    IsGreatest {v | ∃ π, IsMartingaleLaw sharpInit sharpTerm π ∧ IsComonotone π ∧ v = value π}
      (7 / 8) :=
  ⟨⟨sharpUp, sharpUp_isMartingaleLaw, sharpUp_isComonotone, sharpUp_value.symm⟩,
    fun _ ⟨_, h, hc, hv⟩ => hv ▸ sharp_comonotone_le h hc⟩

/-! ### The pair-shortcut counterexample -/

/-- Date-one marginals of the shortcut example: mass `½` at `½` and at `3/5`, for every asset. -/
def shortcutInit : Fin 3 → ℝ →₀ ℝ := fun _ => single (1/2) (1/2) + single (3/5) (1/2)

/-- Date-two marginals of the shortcut example. -/
def shortcutTerm : Fin 3 → ℝ →₀ ℝ := fun _ =>
  single 0 (1/5) + single (1/2) (1/2) + single 1 (3/10)

/-- The diagonal optimizer. -/
def shortcutBest : PathLaw 3 :=
  single (![1/2, 1/2, 1/2], ![1/2, 1/2, 1/2]) (1/2)
    + single (![3/5, 3/5, 3/5], ![0, 0, 0]) (1/5) + single (![3/5, 3/5, 3/5], ![1, 1, 1]) (3/10)

/-- The point with value `s` at `k` and `r` at the other two assets. -/
def pairPt (k : Fin 3) (r s : ℝ) : Fin 3 → ℝ := fun i => if i = k then s else r

/-- The shortcut law: the two assets other than `k` use an identical-terminal pair optimizer, and
asset `k` keeps its original scalar kernel, coupled to the pair by conditional quantiles. -/
def shortcutExt (k : Fin 3) : PathLaw 3 :=
  single (pairPt k (1/2) (1/2), pairPt k 0 (1/2)) (1/5)
    + single (pairPt k (1/2) (1/2), pairPt k (1/2) (1/2)) (1/10)
    + single (pairPt k (1/2) (1/2), pairPt k 1 (1/2)) (1/5)
    + single (pairPt k (3/5) (3/5), pairPt k (1/2) 0) (1/5)
    + single (pairPt k (3/5) (3/5), pairPt k (1/2) 1) (1/5)
    + single (pairPt k (3/5) (3/5), pairPt k 1 1) (1/10)

theorem shortcutInit_unit (i : Fin 3) : IsUnitLaw (shortcutInit i) := by
  dsimp [shortcutInit]; unit_atoms

theorem shortcutTerm_unit (i : Fin 3) : IsUnitLaw (shortcutTerm i) := by
  dsimp [shortcutTerm]; unit_atoms

theorem shortcutBest_isMartingaleLaw :
    IsMartingaleLaw shortcutInit shortcutTerm shortcutBest := by
  refine .of_test shortcutInit_unit shortcutTerm_unit (fun z => ?_) (fun i f => ?_) (fun i f => ?_)
    (fun g i => ?_)
  · simp only [shortcutBest, add_apply]
    repeat' first
      | refine add_nonneg ?_ ?_
      | refine single_nonneg' _ (by norm_num) _
  · fin_cases i <;> simp [shortcutBest, shortcutInit] <;> ring
  · fin_cases i <;> simp [shortcutBest, shortcutTerm] <;> ring
  · fin_cases i <;> simp [shortcutBest] <;> ring

theorem shortcutExt_isMartingaleLaw (k : Fin 3) :
    IsMartingaleLaw shortcutInit shortcutTerm (shortcutExt k) := by
  refine .of_test shortcutInit_unit shortcutTerm_unit (fun z => ?_) (fun i f => ?_) (fun i f => ?_)
    (fun g i => ?_)
  · simp only [shortcutExt, add_apply]
    repeat' first
      | refine add_nonneg ?_ ?_
      | refine single_nonneg' _ (by norm_num) _
  · by_cases h : i = k <;> simp [shortcutExt, shortcutInit, pairPt, h] <;> ring
  · by_cases h : i = k <;> simp [shortcutExt, shortcutTerm, pairPt, h] <;> ring
  · by_cases h : i = k <;> simp [shortcutExt, pairPt, h] <;> ring

theorem shortcutBest_value : value shortcutBest = 51 / 40 := by
  simp [value, shortcutBest, payoff]; norm_num

theorem shortcutExt_value (k : Fin 3) : value (shortcutExt k) = 43 / 40 := by
  fin_cases k <;> simp [value, shortcutExt, payoff, pairPt] <;> norm_num

/-- A product is at most the mean of the squares, so identical terminals are optimal. -/
theorem shortcut_pair_le {π : PathLaw 3} (h : IsMartingaleLaw shortcutInit shortcutTerm π)
    (i j : Fin 3) : E π (fun z => z.2 i * z.2 j) ≤ 17 / 40 := by
  have h1 : E π (fun z => z.2 i * z.2 j) ≤
      E π fun z => 1/2 * z.2 i ^ 2 + 1/2 * z.2 j ^ 2 :=
    E_mono h.nonneg fun z _ => by nlinarith [sq_nonneg (z.2 i - z.2 j)]
  rw [E_fadd, E_fmul, E_fmul, h.E_terminal i (fun y => y ^ 2), h.E_terminal j (fun y => y ^ 2)] at h1
  refine h1.trans (le_of_eq ?_)
  simp [shortcutTerm]; norm_num

/-- The two-asset optimum of `E[Yᵢ Yⱼ]` in the shortcut market is at most `17/40`. -/
theorem shortcut_pair_le_two (i j : Fin 3) {π : PathLaw 2} (h : IsMartingaleLaw
      ![shortcutInit i, shortcutInit j] ![shortcutTerm i, shortcutTerm j] π) :
    pairValue π ≤ 17 / 40 := by
  have h1 : pairValue π ≤ E π fun z => 1/2 * z.2 0 ^ 2 + 1/2 * z.2 1 ^ 2 :=
    E_mono h.nonneg fun z _ => by nlinarith [sq_nonneg (z.2 0 - z.2 1)]
  rw [E_fadd, E_fmul, E_fmul, h.E_terminal 0 (fun y => y ^ 2), h.E_terminal 1 (fun y => y ^ 2)] at h1
  refine h1.trans (le_of_eq ?_)
  simp [shortcutTerm]; norm_num

/-- The value `51/40` is optimal among all martingale laws of the shortcut market. -/
theorem shortcut_le {π : PathLaw 3} (h : IsMartingaleLaw shortcutInit shortcutTerm π) :
    value π ≤ 51 / 40 := by
  have : value π = E π (fun z => z.2 0 * z.2 1) + E π (fun z => z.2 0 * z.2 2)
      + E π (fun z => z.2 1 * z.2 2) := by
    rw [← E_fadd, ← E_fadd]; rfl
  linarith [shortcut_pair_le h 0 1, shortcut_pair_le h 0 2, shortcut_pair_le h 1 2]

/-- In the shortcut law the chosen pair attains the pair optimum `17/40`. -/
theorem shortcutExt_pair (k i j : Fin 3) (hi : i ≠ k) (hj : j ≠ k) :
    E (shortcutExt k) (fun z => z.2 i * z.2 j) = 17 / 40 := by
  simp [shortcutExt, pairPt, hi, hj]; norm_num

/-- The third asset keeps its scalar kernel from the diagonal optimizer: `(X_k, Y_k)` has the same
joint law. -/
theorem shortcutExt_kernel (k : Fin 3) (f : ℝ → ℝ → ℝ) :
    E (shortcutExt k) (fun z => f (z.1 k) (z.2 k)) =
      E shortcutBest (fun z => f (z.1 k) (z.2 k)) := by
  fin_cases k <;> simp [shortcutExt, shortcutBest, pairPt] <;> ring

/-- The date-one law of the shortcut example is comonotone. -/
theorem shortcut_isComonotone {π : PathLaw 3}
    (h : ∀ z ∈ π.support, z.1 = (fun _ => 1/2) ∨ z.1 = fun _ => 3/5) : IsComonotone π := by
  have hle : (fun _ : Fin 3 => (1/2 : ℝ)) ≤ fun _ => 3/5 := fun _ => by norm_num
  intro z hz z' hz'
  rcases h z hz with h1 | h1 <;> rcases h z' hz' with h2 | h2 <;> rw [h1, h2]
  · exact Or.inl le_rfl
  · exact Or.inl hle
  · exact Or.inr hle
  · exact Or.inl le_rfl

theorem shortcutBest_isComonotone : IsComonotone shortcutBest := by
  refine shortcut_isComonotone fun z hz => ?_
  have e : ∀ r : ℝ, (![r, r, r] : Fin 3 → ℝ) = fun _ => r := fun r => by
    funext i; fin_cases i <;> rfl
  rcases mem_support_add hz with hz | hz
  · rcases mem_support_add hz with hz | hz <;> rw [mem_support_single hz] <;> simp [e]
  · rw [mem_support_single hz]; simp [e]

theorem shortcutExt_isComonotone (k : Fin 3) : IsComonotone (shortcutExt k) := by
  refine shortcut_isComonotone fun z hz => ?_
  have e : ∀ r : ℝ, pairPt k r r = fun _ => r := fun r => by
    funext i; simp [pairPt]
  repeat' (rcases mem_support_add hz with hz | hz)
  all_goals (rw [mem_support_single hz]; simp [e])

/-- In every row the common pair terminal and the third terminal are comonotone: the shortcut law is
the conditional quantile extension of its pair kernel and its third kernel. -/
theorem shortcutExt_quantile (k i : Fin 3) (hi : i ≠ k) :
    ∀ z ∈ (shortcutExt k).support, ∀ z' ∈ (shortcutExt k).support, z.1 = z'.1 →
      (z.2 i ≤ z'.2 i ∧ z.2 k ≤ z'.2 k) ∨ (z'.2 i ≤ z.2 i ∧ z'.2 k ≤ z.2 k) := by
  have key : ∀ z ∈ (shortcutExt k).support,
      (z.1 k = 1/2 ∧ z.2 k = 1/2) ∨
      (z.1 k = 3/5 ∧ ((z.2 i = 1/2 ∧ z.2 k = 0) ∨ (z.2 i = 1/2 ∧ z.2 k = 1) ∨
        (z.2 i = 1 ∧ z.2 k = 1))) := by
    intro z hz
    repeat' (rcases mem_support_add hz with hz | hz)
    all_goals (rw [mem_support_single hz]; simp [pairPt, hi])
  intro z hz z' hz' e
  have e' : z.1 k = z'.1 k := by rw [e]
  rcases key z hz with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases key z' hz' with ⟨a', b'⟩ | ⟨a', b'⟩
  · rw [b, b']; exact (le_total _ _).imp (fun h => ⟨h, le_rfl⟩) (fun h => ⟨h, le_rfl⟩)
  · rw [a, a'] at e'; norm_num at e'
  · rw [a, a'] at e'; norm_num at e'
  · rcases b with ⟨b, c⟩ | ⟨b, c⟩ | ⟨b, c⟩ <;> rcases b' with ⟨b', c'⟩ | ⟨b', c'⟩ | ⟨b', c'⟩ <;>
      rw [b, c, b', c'] <;> norm_num

/-- **Failure of the pair shortcut.** In one market whose optimum `51/40` is attained by a
comonotone law, for every choice of the pair complementary to `k` there is a conditional quantile
extension with a two-asset optimal pair and the original third kernel losing exactly
`1/5 > 1/8`. -/
theorem pair_shortcut_fails :
    IsGreatest {v | ∃ π, IsMartingaleLaw shortcutInit shortcutTerm π ∧ v = value π} (51 / 40) ∧
    IsComonotone shortcutBest ∧ value shortcutBest = 51 / 40 ∧
    ∀ k : Fin 3, IsMartingaleLaw shortcutInit shortcutTerm (shortcutExt k) ∧
      IsComonotone (shortcutExt k) ∧
      (∀ i j, i ≠ k → j ≠ k → ∀ π : PathLaw 2, IsMartingaleLaw
        ![shortcutInit i, shortcutInit j] ![shortcutTerm i, shortcutTerm j] π →
        pairValue π ≤ E (shortcutExt k) fun z => z.2 i * z.2 j) ∧
      (∀ i, i ≠ k → ∀ z ∈ (shortcutExt k).support, ∀ z' ∈ (shortcutExt k).support, z.1 = z'.1 →
        (z.2 i ≤ z'.2 i ∧ z.2 k ≤ z'.2 k) ∨ (z'.2 i ≤ z.2 i ∧ z'.2 k ≤ z.2 k)) ∧
      (∀ f : ℝ → ℝ → ℝ, E (shortcutExt k) (fun z => f (z.1 k) (z.2 k)) =
        E shortcutBest fun z => f (z.1 k) (z.2 k)) ∧
      value (shortcutExt k) = 43 / 40 ∧
      value shortcutBest - value (shortcutExt k) = 1 / 5 := by
  refine ⟨⟨⟨shortcutBest, shortcutBest_isMartingaleLaw, shortcutBest_value.symm⟩,
    fun _ ⟨_, h, hv⟩ => hv ▸ shortcut_le h⟩, shortcutBest_isComonotone, shortcutBest_value,
    fun k => ⟨shortcutExt_isMartingaleLaw k, shortcutExt_isComonotone k, fun i j hi hj π h => ?_,
      shortcutExt_quantile k, shortcutExt_kernel k, shortcutExt_value k, ?_⟩⟩
  · rw [shortcutExt_pair k i j hi hj]; exact shortcut_pair_le_two i j h
  · rw [shortcutBest_value, shortcutExt_value]; norm_num

end

end MOTComonotone
