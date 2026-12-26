module

public import RogersVeraart.ClearingEquiv

/-!
# The singular edge `b = 1`

Balance forces every strongly connected component to be closed. At `b = 1` the shortfall
`x = O - p` of a fixed point is harmonic, so each component is either fully paid or in total
default. Hence

* `a > 0`: any positive seed clears, so the infimum is `0` and is not attained;
* `a = 0`: the exact cost is the sum over strongly connected components of the minimum debt.
-/

@[expose] public section

open Finset Relation
open scoped BigOperators

namespace RogersVeraart

namespace Network

variable {n : ℕ} (N : Network n) {a : ℝ}

/-- Reachability along positive debts. -/
def Reach (i j : Fin n) : Prop := ReflTransGen (fun i j => 0 < N.L i j) i j

/-- Balance: every edge can be undone by a path. -/
theorem reach_back {i j : Fin n} (hij : 0 < N.L i j) : N.Reach j i := by
  classical
  set R : Finset (Fin n) := univ.filter fun k => N.Reach j k with hR
  have hmem : ∀ k, k ∈ R ↔ N.Reach j k := fun k => by simp [hR]
  have hclosed : ∀ k ∈ R, ∀ l, l ∉ R → N.L k l = 0 := by
    intro k hk l hl
    by_contra h
    exact hl ((hmem l).2 (((hmem k).1 hk).tail (lt_of_le_of_ne (N.nonneg k l) (Ne.symm h))))
  by_contra hcon
  have hi : i ∉ R := fun h => hcon ((hmem i).1 h)
  have hj : j ∈ R := (hmem j).2 ReflTransGen.refl
  have h1 : ∑ k ∈ R, ∑ l, N.L k l = ∑ k ∈ R, ∑ l ∈ R, N.L k l :=
    sum_congr rfl fun k hk => (sum_subset (subset_univ R) fun l _ hl => hclosed k hk l hl).symm
  have h2 : ∑ k ∈ R, ∑ l, N.L k l = ∑ k ∈ R, ∑ l, N.L l k :=
    sum_congr rfl fun k _ => N.balanced k
  have h3 : ∑ k ∈ R, ∑ l ∈ R, N.L k l = ∑ k ∈ R, ∑ l ∈ R, N.L l k := sum_comm
  have h4 : ∑ k ∈ R, ∑ l ∈ R, N.L l k < ∑ k ∈ R, ∑ l, N.L l k := by
    refine sum_lt_sum (fun k _ => sum_le_sum_of_subset_of_nonneg (subset_univ R)
      fun l _ _ => N.nonneg l k) ⟨j, hj, ?_⟩
    exact sum_lt_sum_of_subset (subset_univ R) (mem_univ i) hi hij fun l _ _ => N.nonneg l j
  linarith

theorem reach_symm {i j : Fin n} (h : N.Reach i j) : N.Reach j i := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h2 ih => exact (N.reach_back h2).trans ih

/-- Mutual reachability; its classes are the strongly connected components. -/
def sccSetoid : Setoid (Fin n) where
  r i j := N.Reach i j ∧ N.Reach j i
  iseqv := ⟨fun _ => ⟨ReflTransGen.refl, ReflTransGen.refl⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩

/-- The type of strongly connected components. -/
abbrev SCC : Type := Quotient N.sccSetoid

/-- The component of a bank. -/
def comp (i : Fin n) : N.SCC := Quotient.mk N.sccSetoid i

noncomputable instance : Fintype N.SCC := by classical exact Quotient.fintype _
noncomputable instance : DecidableEq N.SCC := Classical.decEq _

theorem comp_eq {i j : Fin n} : N.comp i = N.comp j ↔ N.Reach i j ∧ N.Reach j i := Quotient.eq

theorem comp_eq_of_edge {i j : Fin n} (h : 0 < N.L i j) : N.comp i = N.comp j :=
  N.comp_eq.2 ⟨ReflTransGen.single h, N.reach_back h⟩

/-- The banks of a component. -/
noncomputable def members (U : N.SCC) : Finset (Fin n) := univ.filter fun i => N.comp i = U

theorem mem_members {U : N.SCC} {i : Fin n} : i ∈ N.members U ↔ N.comp i = U := by
  simp [members]

theorem members_nonempty (U : N.SCC) : (N.members U).Nonempty := by
  obtain ⟨i, rfl⟩ := Quotient.exists_rep U
  exact ⟨i, N.mem_members.2 rfl⟩

/-- Minimum total debt over a component (zero for an inactive singleton). -/
noncomputable def compMin (U : N.SCC) : ℝ := (N.members U).inf' (N.members_nonempty U) N.O

theorem sum_members (F : Fin n → ℝ) : ∑ U : N.SCC, ∑ i ∈ N.members U, F i = ∑ i, F i := by
  simp only [members]
  exact sum_fiberwise univ N.comp F

/-- At `b = 1` a fixed point has harmonic shortfall; defaulting banks receive no effective
injection. -/
theorem boundary_fixed {s p : Fin n → ℝ} (ha0 : 0 ≤ a) (hs : ∀ i, 0 ≤ s i) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ N.O i) (hf : N.Phi a 1 s p = p) :
    (∀ i, N.O i - p i = N.inflow (fun j => N.O j - p j) i) ∧
    ∀ i, p i = N.O i ∨ (a * s i = 0 ∧ s i + N.inflow p i < N.O i) := by
  set x : Fin n → ℝ := fun j => N.O j - p j with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i => sub_nonneg.2 (hp1 i)
  have hcase : ∀ i, p i = N.O i ∨
      (x i = N.inflow x i - a * s i ∧ s i + N.inflow p i < N.O i) := by
    intro i
    have := congrFun hf i
    unfold Phi at this
    split_ifs at this with h
    · exact Or.inl this.symm
    · right
      refine ⟨?_, not_le.1 h⟩
      rw [hx, N.inflow_sub, N.inflow_O]; linarith
  have hle : ∀ i, x i ≤ N.inflow x i := by
    intro i
    rcases hcase i with h | h
    · have : x i = 0 := by simp [hx, h]
      rw [this]; exact N.inflow_nonneg hx0 i
    · linarith [mul_nonneg ha0 (hs i), h.1]
  have hsum : ∑ i, N.inflow x i = ∑ i, x i := by
    simp only [inflow]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul]
    by_cases hj : N.O j = 0
    · have : x j = 0 := le_antisymm (by simp [hx, hj, hp0 j]) (hx0 j)
      rw [this, mul_zero]
    · have : ∑ i, N.Q i j = 1 := N.P_row_of_pos hj
      rw [this, one_mul]
  have heq : ∀ i, x i = N.inflow x i := fun i =>
    (sum_eq_sum_iff_of_le fun i _ => hle i).1 hsum.symm i (mem_univ i)
  refine ⟨heq, fun i => (hcase i).imp_right fun h => ⟨?_, h.2⟩⟩
  linarith [h.1, heq i]

/-- One fully paying bank forces its whole component to pay in full. -/
theorem boundary_spread {s p : Fin n → ℝ} (ha0 : 0 ≤ a) (hs : ∀ i, 0 ≤ s i) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ N.O i) (hf : N.Phi a 1 s p = p) {i j : Fin n} (hi : p i = N.O i)
    (hji : N.Reach j i) : p j = N.O j := by
  have hharm := (N.boundary_fixed ha0 hs hp0 hp1 hf).1
  induction hji using ReflTransGen.head_induction_on with
  | refl => exact hi
  | @head k l hkl _ ih =>
    have h1 := hharm l
    rw [ih, sub_self] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun m _ =>
      mul_nonneg (N.Q_nonneg l m) (sub_nonneg.2 (hp1 m))).1 h1.symm k (mem_univ k)
    have h3 : N.Q l k ≠ 0 := by
      have hO : 0 < N.O k := hkl.trans_le (N.L_le_O k l)
      exact (div_pos hkl hO).ne'
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h h3
    · linarith

/-- `b = 1`, `a > 0`: a positive seed in every component clears. -/
theorem boundary_pos_clearing (ha0 : 0 < a) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hseed : ∀ i, ∃ j, N.Reach i j ∧ 0 < s j) : N.IsClearing a 1 s := by
  intro p hp0 hp1 hf
  funext i
  obtain ⟨j, hij, hj⟩ := hseed i
  refine N.boundary_spread ha0.le hs hp0 hp1 hf ?_ hij
  rcases (N.boundary_fixed ha0.le hs hp0 hp1 hf).2 j with h | h
  · exact h
  · exact absurd h.1 (mul_pos ha0 hj).ne'

/-- `s = 0` never clears (for any recovery rates), since zero payments are a fixed point. -/
theorem zero_not_clearing (a b : ℝ) : ¬ N.IsClearing a b (fun _ => 0) := by
  intro h
  have hinf : ∀ i, N.inflow (fun _ => 0) i = 0 := fun i => by simp [inflow]
  have h1 := h (fun _ => 0) (fun _ => le_rfl) N.O_nonneg (by
    funext i
    simp only [Phi, hinf, add_zero, mul_zero]
    split_ifs with h
    exacts [le_antisymm h (N.O_nonneg i), rfl])
  have h2 := N.W_pos
  rw [W, ← h1] at h2
  simp at h2

/-- **`b = 1`, `a > 0`**: arbitrarily cheap clearing bailouts exist. -/
theorem boundary_exists_small (ha0 : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ N.IsClearing a 1 s ∧ ∑ i, s i < ε := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hδ : 0 < ε / (n + 1) := div_pos hε hn
  refine ⟨fun _ => ε / (n + 1), fun _ => hδ.le,
    N.boundary_pos_clearing ha0 (fun _ => hδ.le) fun i => ⟨i, ReflTransGen.refl, hδ⟩, ?_⟩
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_assoc', div_lt_iff₀ hn]; nlinarith

/-- **`b = 1`, `a > 0`**: the infimum is zero and is not attained. -/
theorem bailoutCost_boundary_pos (ha0 : 0 < a) :
    N.bailoutCost a 1 = 0 ∧ (0 : ℝ) ∉ N.clearingCosts a 1 := by
  constructor
  · have hbdd : BddBelow (N.clearingCosts a 1) :=
      ⟨0, by rintro t ⟨s, hs, -, rfl⟩; exact sum_nonneg fun i _ => hs i⟩
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (Real.sInf_nonneg ?_)
    · obtain ⟨s, hs, hc, hlt⟩ := N.boundary_exists_small ha0 hε
      rw [zero_add]
      exact (csInf_le hbdd ⟨s, hs, hc, rfl⟩).trans_lt hlt
    · rintro t ⟨s, hs, -, rfl⟩; exact sum_nonneg fun i _ => hs i
  · rintro ⟨s, hs, hc, h0⟩
    have : s = fun _ => 0 := by
      funext i; exact (sum_eq_zero_iff_of_nonneg fun i _ => hs i).1 h0 i (mem_univ i)
    exact N.zero_not_clearing a 1 (this ▸ hc)

/-- `b = 1`, `a = 0`: a clearing bailout fully covers some bank of every component. -/
theorem boundary_zero_seed {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (hc : N.IsClearing 0 1 s)
    (U : N.SCC) : ∃ i ∈ N.members U, N.O i ≤ s i := by
  by_contra hcon
  push Not at hcon
  have hin : ∀ i, N.inflow (fun j => if N.comp j = U then 0 else N.O j) i
      = if N.comp i = U then 0 else N.O i := by
    intro i
    have hterm : ∀ j, N.Q i j * (if N.comp j = U then 0 else N.O j)
        = if N.comp i = U then 0 else N.Q i j * N.O j := by
      intro j
      by_cases h0 : N.L j i = 0
      · simp [Q_apply, P, h0]
      · rw [N.comp_eq_of_edge (lt_of_le_of_ne (N.nonneg j i) (Ne.symm h0))]
        split_ifs <;> simp
    simp only [inflow, hterm]
    split_ifs
    · simp
    · exact N.inflow_O i
  have h1 := hc (fun j => if N.comp j = U then 0 else N.O j)
    (fun i => by split_ifs; exacts [le_rfl, N.O_nonneg i])
    (fun i => by split_ifs; exacts [N.O_nonneg i, le_rfl]) (by
      funext i
      simp only [Phi, hin]
      by_cases hi : N.comp i = U
      · have := hcon i (N.mem_members.2 hi)
        simp [hi, this]
      · simp [hi, hs i])
  obtain ⟨i, hi⟩ := N.members_nonempty U
  have h2 := congrFun h1 i
  simp only [N.mem_members.1 hi, ite_true] at h2
  linarith [hcon i hi, hs i]

/-- **`b = 1`, `a = 0`**: every clearing bailout costs at least the sum of component minima. -/
theorem boundary_zero_lower {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) (hc : N.IsClearing 0 1 s) :
    ∑ U : N.SCC, N.compMin U ≤ ∑ i, s i := by
  rw [← N.sum_members s]
  refine sum_le_sum fun U _ => ?_
  obtain ⟨i, hi, hle⟩ := N.boundary_zero_seed hs hc U
  exact (inf'_le _ hi).trans (hle.trans (single_le_sum (fun j _ => hs j) hi))

/-- **`b = 1`, `a = 0`**: the sum of component minima is attained. -/
theorem isLeast_boundary_zero :
    IsLeast (N.clearingCosts 0 1) (∑ U : N.SCC, N.compMin U) := by
  constructor
  · have hex : ∀ U : N.SCC, ∃ i ∈ N.members U, N.compMin U = N.O i := fun U =>
      exists_mem_eq_inf' (N.members_nonempty U) N.O
    choose c hc hcm using hex
    have hs : ∀ i, 0 ≤ (if c (N.comp i) = i then N.O i else 0) := fun i => by
      split_ifs; exacts [N.O_nonneg i, le_rfl]
    refine ⟨fun i => if c (N.comp i) = i then N.O i else 0, hs, ?_, ?_⟩
    · intro p hp0 hp1 hf
      funext i
      have hci := N.mem_members.1 (hc (N.comp i))
      refine N.boundary_spread le_rfl hs hp0 hp1 hf (i := c (N.comp i)) ?_ (N.comp_eq.1 hci).2
      rcases (N.boundary_fixed le_rfl hs hp0 hp1 hf).2 (c (N.comp i)) with h | h
      · exact h
      · have h1 := h.2
        rw [hci] at h1
        simp only [ite_true] at h1
        linarith [N.inflow_nonneg hp0 (c (N.comp i))]
    · rw [← N.sum_members]
      refine sum_congr rfl fun U _ => ?_
      rw [hcm U, sum_eq_single_of_mem (c U) (hc U)]
      · simp [N.mem_members.1 (hc U)]
      · intro j hj hne
        rw [N.mem_members.1 hj]; simp [Ne.symm hne]
  · rintro t ⟨s, hs, hc, rfl⟩
    exact N.boundary_zero_lower hs hc

theorem bailoutCost_boundary_zero : N.bailoutCost 0 1 = ∑ U : N.SCC, N.compMin U :=
  N.isLeast_boundary_zero.csInf_eq

theorem compMin_le {U : N.SCC} {i : Fin n} (hi : N.comp i = U) : N.compMin U ≤ N.O i :=
  inf'_le _ (N.mem_members.2 hi)

theorem exists_edge {i : Fin n} (hi : N.O i ≠ 0) : ∃ j, 0 < N.L i j := by
  by_contra h
  push Not at h
  exact hi (sum_eq_zero fun j _ => le_antisymm (h j) (N.nonneg i j))

theorem ne_of_edge {i j : Fin n} (h : 0 < N.L i j) : i ≠ j := by
  rintro rfl; rw [N.diag] at h; exact lt_irrefl _ h

/-- An active component has at least two banks. -/
theorem two_mul_compMin_le (U : N.SCC) : 2 * N.compMin U ≤ ∑ i ∈ N.members U, N.O i := by
  obtain ⟨i, hi⟩ := N.members_nonempty U
  have hiU := N.mem_members.1 hi
  have hS : 0 ≤ ∑ i ∈ N.members U, N.O i := sum_nonneg fun i _ => N.O_nonneg i
  by_cases hO : N.O i = 0
  · have := N.compMin_le hiU; linarith
  · obtain ⟨j, hij⟩ := N.exists_edge hO
    have hjU : N.comp j = U := (N.comp_eq_of_edge hij).symm.trans hiU
    have hsub : ({i, j} : Finset (Fin n)) ⊆ N.members U := by
      intro k hk; simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact N.mem_members.2 ‹_›
    have h1 := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => N.O_nonneg k
    rw [sum_pair (N.ne_of_edge hij)] at h1
    linarith [N.compMin_le hiU, N.compMin_le hjU]

/-- Bilaterally netted: no reciprocal debts. -/
def IsNetted : Prop := ∀ i j, N.L i j * N.L j i = 0

/-- Under netting an active component has at least three banks. -/
theorem three_mul_compMin_le (hnet : N.IsNetted) (U : N.SCC) :
    3 * N.compMin U ≤ ∑ i ∈ N.members U, N.O i := by
  obtain ⟨i, hi⟩ := N.members_nonempty U
  have hiU := N.mem_members.1 hi
  have hS : 0 ≤ ∑ i ∈ N.members U, N.O i := sum_nonneg fun i _ => N.O_nonneg i
  by_cases hO : N.O i = 0
  · have := N.compMin_le hiU; linarith
  · obtain ⟨j, hij⟩ := N.exists_edge hO
    have hjU : N.comp j = U := (N.comp_eq_of_edge hij).symm.trans hiU
    have hOj : N.O j ≠ 0 := by
      have h1 : N.L i j ≤ N.O j := by
        rw [N.O_eq_in j]
        exact single_le_sum (f := fun i => N.L i j) (fun k _ => N.nonneg k j) (mem_univ i)
      linarith [hij.trans_le h1] |> fun h : 0 < N.O j => h.ne'
    obtain ⟨k, hjk⟩ := N.exists_edge hOj
    have hkU : N.comp k = U := (N.comp_eq_of_edge hjk).symm.trans hjU
    have hik : i ≠ k := by
      rintro rfl; exact (mul_pos hij hjk).ne' (hnet i j)
    have hsub : ({i, j, k} : Finset (Fin n)) ⊆ N.members U := by
      intro l hl; simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl <;> exact N.mem_members.2 ‹_›
    have h1 := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => N.O_nonneg k
    rw [sum_insert (by simp [N.ne_of_edge hij, hik]), sum_pair (N.ne_of_edge hjk)] at h1
    linarith [N.compMin_le hiU, N.compMin_le hjU, N.compMin_le hkU]

/-- `b = 1`, `a = 0`: the cost is at most half of the total debt. -/
theorem bailoutCost_boundary_zero_le : N.bailoutCost 0 1 ≤ 1 / 2 * N.W := by
  have h := sum_le_sum fun U (_ : U ∈ univ) => N.two_mul_compMin_le U
  rw [N.sum_members, ← mul_sum, ← bailoutCost_boundary_zero] at h
  rw [W]; linarith

/-- `b = 1`, `a = 0`, netted: the cost is at most a third of the total debt. -/
theorem bailoutCost_boundary_zero_netted_le (hnet : N.IsNetted) :
    N.bailoutCost 0 1 ≤ 1 / 3 * N.W := by
  have h := sum_le_sum fun U (_ : U ∈ univ) => N.three_mul_compMin_le hnet U
  rw [N.sum_members, ← mul_sum, ← bailoutCost_boundary_zero] at h
  rw [W]; linarith

end Network

end RogersVeraart
