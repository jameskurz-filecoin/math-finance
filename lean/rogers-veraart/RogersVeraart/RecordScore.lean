module

public import RogersVeraart.ClearingEquiv

/-!
# Record scores of finite paths

For an order `σ`, a time `k ≥ 1` of a path `w` is a (weak minus) record if `σ (w k)` is at most
every earlier `σ (w j)`. The score of a finite path is
`∑_{records k} (b - a)^(number of earlier records) * b^(number of earlier non-record steps)`.
Records for the reversed order are weak running maxima of the same path.

* `score_eq_recScore`: the explicit score agrees with a one-line recursion.
* `score_add_score_rev_le`: the pathwise reverse-pair bound for `a ≤ b`.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped BigOperators

namespace RogersVeraart

/-! ### Scores of finite paths -/

section Score

variable {n : ℕ}

/-- Time `t` is a weak running minimum (in the order `σ`) of the path `w`. -/
def IsRecord (σ : Equiv.Perm (Fin n)) {T : ℕ} (w : Fin (T + 1) → Fin n) (t : Fin (T + 1)) : Prop :=
  ∀ j, j < t → σ (w t) ≤ σ (w j)

instance (σ : Equiv.Perm (Fin n)) {T : ℕ} (w : Fin (T + 1) → Fin n) :
    DecidablePred (IsRecord σ w) := fun t => by unfold IsRecord; infer_instance

/-- Number of records at times `1, …, k` (that is, before time `k + 1`). -/
def recordsBefore (σ : Equiv.Perm (Fin n)) {T : ℕ} (w : Fin (T + 1) → Fin n) (k : Fin T) : ℕ :=
  (univ.filter fun j : Fin T => j < k ∧ IsRecord σ w j.succ).card

/-- The finite-horizon record score `∑_m (b - a)^(m-1) b^(τ_m - m)` of a path. -/
noncomputable def score (a b : ℝ) (σ : Equiv.Perm (Fin n)) {T : ℕ} (w : Fin (T + 1) → Fin n) : ℝ :=
  ∑ k : Fin T, if IsRecord σ w k.succ then
    (b - a) ^ recordsBefore σ w k * b ^ ((k : ℕ) - recordsBefore σ w k) else 0

/-- Recursive form of the score, with current running minimum `m`. -/
noncomputable def recScore (a b : ℝ) (σ : Equiv.Perm (Fin n)) : Fin n → List (Fin n) → ℝ
  | _, [] => 0
  | m, y :: l => if σ y ≤ σ m then 1 + (b - a) * recScore a b σ y l else b * recScore a b σ m l

theorem recScore_eq (a b : ℝ) (σ : Equiv.Perm (Fin n)) (T : ℕ) (m : Fin n) (v : Fin T → Fin n) :
    recScore a b σ m (List.ofFn v) =
      ∑ k : Fin T, if σ (v k) ≤ σ m ∧ ∀ j, j < k → σ (v k) ≤ σ (v j) then
        (b - a) ^ (univ.filter fun j : Fin T =>
            j < k ∧ (σ (v j) ≤ σ m ∧ ∀ i, i < j → σ (v j) ≤ σ (v i))).card *
          b ^ ((k : ℕ) - (univ.filter fun j : Fin T =>
            j < k ∧ (σ (v j) ≤ σ m ∧ ∀ i, i < j → σ (v j) ≤ σ (v i))).card) else 0 := by
  induction T generalizing m with
  | zero => simp [recScore]
  | succ T ih =>
    rw [List.ofFn_succ, recScore, Fin.sum_univ_succ]
    have hc : ∀ (p : Fin T → Prop) [DecidablePred p] (k : Fin T),
        (univ.filter fun j : Fin T => j < k ∧ p j).card ≤ k := by
      intro p _ k
      calc _ ≤ (Finset.Iio k).card := card_le_card fun j hj => by
              simp only [mem_filter, mem_univ, true_and] at hj; simpa using hj.1
        _ = k := Fin.card_Iio k
    by_cases hy : σ (v 0) ≤ σ m
    · rw [ite_eq_left hy, ih (v 0) (fun i => v i.succ), mul_sum]
      congr 1
      · simp [hy]
      · refine sum_congr rfl fun k _ => ?_
        have hrec : ∀ k : Fin T, (σ (v k.succ) ≤ σ m ∧ ∀ j, j < k.succ → σ (v k.succ) ≤ σ (v j)) ↔
            (σ (v k.succ) ≤ σ (v 0) ∧ ∀ j, j < k → σ (v k.succ) ≤ σ (v j.succ)) := by
          intro k
          rw [Fin.forall_fin_succ]
          simp only [Fin.succ_pos, true_imp_iff, Fin.succ_lt_succ_iff]
          exact ⟨fun h => h.2, fun h => ⟨h.1.trans hy, h⟩⟩
        simp only [hrec]
        have hcard : (univ.filter fun j : Fin (T + 1) => j < k.succ ∧
              (σ (v j) ≤ σ m ∧ ∀ i, i < j → σ (v j) ≤ σ (v i))).card
            = (univ.filter fun j : Fin T => j < k ∧
              (σ (v j.succ) ≤ σ (v 0) ∧ ∀ i, i < j → σ (v j.succ) ≤ σ (v i.succ))).card + 1 := by
          rw [Fin.card_filter_univ_succ]
          simp [hy, hrec]
        rw [hcard]
        split_ifs
        · rw [pow_succ]
          have : ((k.succ : Fin (T + 1)) : ℕ) - ((univ.filter fun j : Fin T => j < k ∧
              (σ (v j.succ) ≤ σ (v 0) ∧ ∀ i, i < j → σ (v j.succ) ≤ σ (v i.succ))).card + 1)
              = k - (univ.filter fun j : Fin T => j < k ∧
              (σ (v j.succ) ≤ σ (v 0) ∧ ∀ i, i < j → σ (v j.succ) ≤ σ (v i.succ))).card := by
            simp
          rw [this]; ring
        · simp
    · rw [ite_eq_right hy, ih m (fun i => v i.succ), mul_sum]
      have h0 : ¬ (σ (v 0) ≤ σ m ∧ ∀ j, j < (0 : Fin (T + 1)) → σ (v 0) ≤ σ (v j)) :=
        fun h => hy h.1
      rw [ite_eq_right h0, zero_add]
      refine sum_congr rfl fun k _ => ?_
      have hrec : ∀ k : Fin T, (σ (v k.succ) ≤ σ m ∧ ∀ j, j < k.succ → σ (v k.succ) ≤ σ (v j)) ↔
          (σ (v k.succ) ≤ σ m ∧ ∀ j, j < k → σ (v k.succ) ≤ σ (v j.succ)) := by
        intro k
        rw [Fin.forall_fin_succ]
        simp only [Fin.succ_pos, true_imp_iff, Fin.succ_lt_succ_iff]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.trans (not_le.1 hy).le, h.2⟩⟩
      simp only [hrec]
      have hcard : (univ.filter fun j : Fin (T + 1) => j < k.succ ∧
            (σ (v j) ≤ σ m ∧ ∀ i, i < j → σ (v j) ≤ σ (v i))).card
          = (univ.filter fun j : Fin T => j < k ∧
            (σ (v j.succ) ≤ σ m ∧ ∀ i, i < j → σ (v j.succ) ≤ σ (v i.succ))).card := by
        rw [Fin.card_filter_univ_succ]
        simp [hy, hrec]
      rw [hcard]
      have hle := hc (fun j => σ (v j.succ) ≤ σ m ∧ ∀ i, i < j → σ (v j.succ) ≤ σ (v i.succ)) k
      split_ifs
      · have : ((k.succ : Fin (T + 1)) : ℕ) - (univ.filter fun j : Fin T => j < k ∧
            (σ (v j.succ) ≤ σ m ∧ ∀ i, i < j → σ (v j.succ) ≤ σ (v i.succ))).card
            = (k - (univ.filter fun j : Fin T => j < k ∧
            (σ (v j.succ) ≤ σ m ∧ ∀ i, i < j → σ (v j.succ) ≤ σ (v i.succ))).card) + 1 := by
          rw [Fin.val_succ]; omega
        rw [this, pow_succ]; ring
      · simp

theorem isRecord_succ (σ : Equiv.Perm (Fin n)) {T : ℕ} (w : Fin (T + 1) → Fin n) (k : Fin T) :
    IsRecord σ w k.succ ↔
      (σ (w k.succ) ≤ σ (w 0) ∧ ∀ j, j < k → σ (w k.succ) ≤ σ (w j.succ)) := by
  unfold IsRecord
  rw [Fin.forall_fin_succ]
  simp only [Fin.succ_pos, true_imp_iff, Fin.succ_lt_succ_iff]

theorem score_eq_recScore (a b : ℝ) (σ : Equiv.Perm (Fin n)) {T : ℕ} (w : Fin (T + 1) → Fin n) :
    score a b σ w = recScore a b σ (w 0) (List.ofFn fun k => w k.succ) := by
  rw [recScore_eq]
  simp only [score, recordsBefore, isRecord_succ]

/-! ### The pathwise bound for `a ≤ b` -/

/-- Optimal discounted reward when one list of rewards lags `δ` records behind the other. -/
noncomputable def cap (r b : ℝ) : ℕ → ℝ
  | 0 => (1 + b) / (1 - b * r)
  | δ + 1 => 1 + r * cap r b δ

section Cap

variable {b q : ℝ}

theorem cap_lower (hb0 : 0 ≤ b) (hb1 : b < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : ℕ) :
    b + q ^ δ ≤ (1 - b * (b * q)) * cap (b * q) b δ := by
  have hd : 0 < 1 - b * (b * q) := by nlinarith [mul_nonneg hb0 hq0, mul_nonneg hb0 hb0]
  induction δ with
  | zero => rw [cap, mul_div_cancel₀ _ hd.ne']; simp [add_comm]
  | succ δ ih =>
    rw [cap]
    have h1 := mul_le_mul_of_nonneg_left ih (mul_nonneg hb0 hq0)
    have h2 : q ^ (δ + 1) ≤ 1 := pow_le_one₀ hq0 hq1
    have h3 : b * q * q ^ δ = b * q ^ (δ + 1) := by ring
    nlinarith [mul_nonneg (sub_nonneg.2 hb1.le) (sub_nonneg.2 h2)]

theorem cap_step (hb0 : 0 ≤ b) (hb1 : b < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : ℕ) :
    q ^ δ + b * cap (b * q) b (δ + 1) ≤ cap (b * q) b δ := by
  have := cap_lower hb0 hb1 hq0 hq1 δ
  rw [cap]; linarith

theorem cap_nonneg (hb0 : 0 ≤ b) (hb1 : b < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : ℕ) :
    0 ≤ cap (b * q) b δ := by
  have hd : 0 < 1 - b * (b * q) := by nlinarith [mul_nonneg hb0 hq0, mul_nonneg hb0 hb0]
  have := cap_lower hb0 hb1 hq0 hq1 δ
  exact nonneg_of_mul_nonneg_right ((add_nonneg hb0 (pow_nonneg hq0 δ)).trans this) hd

theorem recScore_pair (hb0 : 0 ≤ b) (hb1 : b < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a : ℝ}
    (hr : b - a = b * q) (σ : Equiv.Perm (Fin n)) (l : List (Fin n)) :
    ∀ (m M : Fin n) (δ : ℕ), σ m < σ M →
      recScore a b σ m l + q ^ δ * recScore a b (revOrder σ) M l ≤ cap (b * q) b δ ∧
      q ^ δ * recScore a b σ m l + recScore a b (revOrder σ) M l ≤ cap (b * q) b δ := by
  induction l with
  | nil => intro m M δ _; simp [recScore, cap_nonneg hb0 hb1 hq0 hq1 δ]
  | cons y l ih =>
    intro m M δ hmM
    simp only [recScore, revOrder_le, hr]
    have hstep := cap_step hb0 hb1 hq0 hq1 δ
    have hcap := cap_nonneg hb0 hb1 hq0 hq1 δ
    by_cases h1 : σ y ≤ σ m
    · have hyM : σ y < σ M := h1.trans_lt hmM
      rw [ite_eq_left h1, ite_eq_right (not_le.2 hyM)]
      have hB := mul_le_mul_of_nonneg_left (ih y M (δ + 1) hyM).2 hb0
      refine ⟨?_, ?_⟩
      · cases δ with
        | zero => simp only [pow_zero, zero_add, pow_one] at *; nlinarith
        | succ δ =>
          have hA := mul_le_mul_of_nonneg_left (ih y M δ hyM).1 (mul_nonneg hb0 hq0)
          rw [cap, pow_succ]; nlinarith
      · rw [pow_succ] at hB; nlinarith
    · rw [ite_eq_right h1]
      by_cases h2 : σ M ≤ σ y
      · have hmy : σ m < σ y := hmM.trans_le h2
        rw [ite_eq_left h2]
        have hB := mul_le_mul_of_nonneg_left (ih m y (δ + 1) hmy).1 hb0
        refine ⟨?_, ?_⟩
        · rw [pow_succ] at hB; nlinarith
        · cases δ with
          | zero => simp only [pow_zero, zero_add, pow_one] at *; nlinarith
          | succ δ =>
            have hA := mul_le_mul_of_nonneg_left (ih m y δ hmy).2 (mul_nonneg hb0 hq0)
            rw [cap, pow_succ]; nlinarith
      · rw [ite_eq_right h2]
        have hA := mul_le_mul_of_nonneg_left (ih m M δ hmM).1 hb0
        have hB := mul_le_mul_of_nonneg_left (ih m M δ hmM).2 hb0
        constructor <;> nlinarith

end Cap

/-- **Pathwise reverse-pair bound**, `a ≤ b`: it holds for every finite path whose first step is
not a self-loop. -/
theorem score_add_score_rev_le' {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) {T : ℕ} (w : Fin (T + 1) → Fin n)
    (hw : ∀ t : Fin T, (t : ℕ) = 0 → w t.succ ≠ w t.castSucc) :
    score a b σ w + score a b (revOrder σ) w ≤ (1 + b) / (1 - b * (b - a)) := by
  have hb0 : 0 ≤ b := ha0.trans hab
  set q := (b - a) / b with hq
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.2 hab) hb0
  have hq1 : q ≤ 1 := div_le_one_of_le₀ (by linarith) hb0
  have hr : b - a = b * q := by
    rcases hb0.eq_or_lt with h | h
    · have : a = 0 := by linarith
      rw [← h, this]; simp
    · rw [hq]; field_simp
  rw [score_eq_recScore, score_eq_recScore, hr]
  cases T with
  | zero => simpa [recScore, cap] using cap_nonneg hb0 hb1 hq0 hq1 0
  | succ T =>
    have hne : w (Fin.succ 0) ≠ w 0 := hw 0 rfl
    rw [List.ofFn_succ]
    set l := List.ofFn fun i : Fin T => w i.succ.succ
    have hstep := cap_step hb0 hb1 hq0 hq1 0
    simp only [recScore, revOrder_le, hr]
    change _ ≤ cap (b * q) b 0
    rcases lt_or_gt_of_ne (fun h => hne (σ.injective h)) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (not_le.2 h)]
      have hB := mul_le_mul_of_nonneg_left
        (recScore_pair hb0 hb1 hq0 hq1 hr σ l _ _ 1 h).2 hb0
      simp only [pow_zero, zero_add, pow_one] at *; nlinarith
    · rw [ite_eq_right (not_le.2 h), ite_eq_left h.le]
      have hB := mul_le_mul_of_nonneg_left
        (recScore_pair hb0 hb1 hq0 hq1 hr σ l _ _ 1 h).1 hb0
      simp only [pow_zero, zero_add, pow_one] at *; nlinarith

/-- **Pathwise reverse-pair bound**, `a ≤ b`, for finite paths without self-loops. -/
theorem score_add_score_rev_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1)
    (σ : Equiv.Perm (Fin n)) {T : ℕ} (w : Fin (T + 1) → Fin n)
    (hw : ∀ t : Fin T, w t.succ ≠ w t.castSucc) :
    score a b σ w + score a b (revOrder σ) w ≤ (1 + b) / (1 - b * (b - a)) :=
  score_add_score_rev_le' ha0 hab hb1 σ w fun t _ => hw t

end Score

end RogersVeraart
