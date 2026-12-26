module

public import RogersVeraart.FullSquare

/-!
# Joint fire sales and interbank contagion

Defaulting banks sell their entire portfolios. The payment and price updates use the
same solvency test, with ties solvent. No continuity of inverse demand is required.

* `firesale_decoupling_le` separates the worst portfolio loss from the interbank problem.
* `firesale_decoupling_max` charges discounts only against the part of the cash shortfall
  covered by assets at par.
* `firesale_decoupling_sharp` gives the exact supremum for a prescribed discount vector.
* `firesale_order_independent_triage_penalty` is a two-bank loop where both sequential orders
  cost the same and strictly more than a joint rescue.
* `firesale_one_order_triage_penalty` is a loop where only one of the two orders is penalized.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace RogersVeraart

/-- An open network solvent at par, with nonnegative holdings and bounded inverse demand. -/
structure FireSaleNetwork (n m : ℕ) where
  L : Fin n → Fin n → ℝ
  e : Fin n → ℝ
  d : Fin n → ℝ
  q : Fin n → Fin m → ℝ
  gamma : Fin m → ℝ
  price : Fin m → ℝ → ℝ
  nonneg : ∀ i j, 0 ≤ L i j
  e_nonneg : ∀ i, 0 ≤ e i
  d_nonneg : ∀ i, 0 ≤ d i
  diag : ∀ i, L i i = 0
  q_nonneg : ∀ i k, 0 ≤ q i k
  gamma_nonneg : ∀ k, 0 ≤ gamma k
  gamma_le_one : ∀ k, gamma k ≤ 1
  price_lower : ∀ k x, 1 - gamma k ≤ price k x
  price_upper : ∀ k x, price k x ≤ 1
  price_zero : ∀ k, price k 0 = 1
  price_anti : ∀ k (x y : ℝ), 0 ≤ x → x ≤ y → price k y ≤ price k x
  solvent : ∀ i, ∑ j, L i j + d i ≤ e i + ∑ k, q i k + ∑ j, L j i

namespace FireSaleNetwork

open OpenNetwork (twoBankConst)

variable {n m : ℕ} (F : FireSaleNetwork n m) {a b : ℝ}

/-- Marking every holding at par gives the open network of Paper 02. -/
def par : OpenNetwork n where
  L := F.L
  e i := F.e i + ∑ k, F.q i k
  d := F.d
  nonneg := F.nonneg
  e_nonneg i := add_nonneg (F.e_nonneg i) (sum_nonneg fun k _ => F.q_nonneg i k)
  d_nonneg := F.d_nonneg
  diag := F.diag
  solvent := F.solvent

def c : Fin n → ℝ := F.par.c

def W : ℝ := F.par.W

def Q (k : Fin m) : ℝ := ∑ i, F.q i k

noncomputable def inflow : (Fin n → ℝ) → Fin n → ℝ := F.par.inflow

/-- Cash shortfall before counting any illiquid assets. -/
noncomputable def S_FS : ℝ := ∑ i, max (F.c i - F.e i) 0

/-- Shortfall remaining after counting all assets at par. -/
noncomputable def W_eff : ℝ := F.par.S

theorem W_eff_le_W : F.W_eff ≤ F.W := F.par.S_le_W

noncomputable def mark (pr : Fin m → ℝ) (i : Fin n) : ℝ := ∑ k, pr k * F.q i k

noncomputable def resources (s p : Fin n → ℝ) (pr : Fin m → ℝ) (i : Fin n) : ℝ :=
  F.e i + F.mark pr i + s i + F.inflow p i

/-- Solvent banks sell nothing, including at equality. -/
noncomputable def volume (s p : Fin n → ℝ) (pr : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ i, if F.c i ≤ F.resources s p pr i then 0 else F.q i k

noncomputable def PhiFS_p (a b : ℝ) (s p : Fin n → ℝ) (pr : Fin m → ℝ) (i : Fin n) : ℝ :=
  if F.c i ≤ F.resources s p pr i then F.c i
  else a * (F.e i + F.mark pr i + s i) + b * F.inflow p i

noncomputable def PhiFS_pr (s p : Fin n → ℝ) (pr : Fin m → ℝ) (k : Fin m) : ℝ :=
  F.price k (F.volume s p pr k)

abbrev State (n m : ℕ) := (Fin n → ℝ) × (Fin m → ℝ)

def bottom : State n m := (0, fun k => 1 - F.gamma k)

def top : State n m := (F.c, 1)

noncomputable def PhiFS (a b : ℝ) (s : Fin n → ℝ) (x : State n m) : State n m :=
  (F.PhiFS_p a b s x.1 x.2, F.PhiFS_pr s x.1 x.2)

/-- Uniqueness of full payments and par prices in the joint box. -/
def IsClearingFS (a b : ℝ) (s : Fin n → ℝ) : Prop :=
  ∀ (p : Fin n → ℝ) (pr : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∀ i, p i ≤ F.c i) →
    (∀ k, 1 - F.gamma k ≤ pr k) → (∀ k, pr k ≤ 1) →
    F.PhiFS_p a b s p pr = p → F.PhiFS_pr s p pr = pr → p = F.c ∧ pr = 1

def clearingCostsFS (a b : ℝ) : Set ℝ :=
  {t | ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ F.IsClearingFS a b s ∧ ∑ i, s i = t}

noncomputable def bailoutCostFS (a b : ℝ) : ℝ := sInf (F.clearingCostsFS a b)

theorem bddBelow_clearingCostsFS (a b : ℝ) : BddBelow (F.clearingCostsFS a b) :=
  ⟨0, by rintro t ⟨s, hs, -, rfl⟩; exact sum_nonneg fun i _ => hs i⟩

/-! ### The joint order -/

variable {s p p' : Fin n → ℝ} {pr pr' : Fin m → ℝ}

theorem mark_nonneg (hr : ∀ k, 1 - F.gamma k ≤ pr k) (i : Fin n) : 0 ≤ F.mark pr i :=
  sum_nonneg fun k _ => mul_nonneg ((sub_nonneg.2 (F.gamma_le_one k)).trans (hr k))
    (F.q_nonneg i k)

theorem mark_mono (hr : pr ≤ pr') (i : Fin n) : F.mark pr i ≤ F.mark pr' i :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hr k) (F.q_nonneg i k)

theorem volume_nonneg (s p : Fin n → ℝ) (pr : Fin m → ℝ) (k : Fin m) :
    0 ≤ F.volume s p pr k := by
  refine sum_nonneg fun i _ => ?_
  split_ifs
  exacts [le_rfl, F.q_nonneg i k]

theorem volume_anti (s : Fin n → ℝ) (hp : p ≤ p') (hr : pr ≤ pr') (k : Fin m) :
    F.volume s p' pr' k ≤ F.volume s p pr k := by
  refine sum_le_sum fun i _ => ?_
  have h : F.resources s p pr i ≤ F.resources s p' pr' i := by
    unfold resources inflow
    linarith [F.mark_mono hr i, F.par.inflow_mono hp i]
  by_cases h₁ : F.c i ≤ F.resources s p pr i
  · rw [ite_eq_left h₁, ite_eq_left (h₁.trans h)]
  · rw [ite_eq_right h₁]
    split_ifs
    exacts [F.q_nonneg i k, le_rfl]

/-- The scalar payment rule is increasing in outside and interbank funds. -/
theorem payment_mono (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {x y u v d : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hxy : x ≤ y) (huv : u ≤ v) :
    (if d ≤ x + u then d else a * x + b * u) ≤
      (if d ≤ y + v then d else a * y + b * v) := by
  have h1 := mul_le_mul_of_nonneg_right ha1 hx
  have h2 := mul_le_mul_of_nonneg_right hb1 hu
  split_ifs with h h' h'
  · exact le_rfl
  · linarith
  · linarith
  · exact add_le_add (mul_le_mul_of_nonneg_left hxy ha0) (mul_le_mul_of_nonneg_left huv hb0)

theorem PhiFS_mono (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hs : ∀ i, 0 ≤ s i) {x y : State n m} (hx : F.bottom ≤ x) (hxy : x ≤ y) :
    F.PhiFS a b s x ≤ F.PhiFS a b s y := by
  constructor
  · intro i
    exact payment_mono (d := F.c i) ha0 ha1 hb0 hb1
      (add_nonneg (add_nonneg (F.e_nonneg i) (F.mark_nonneg hx.2 i)) (hs i))
      (F.par.inflow_nonneg hx.1 i)
      (show F.e i + F.mark x.2 i + s i ≤ F.e i + F.mark y.2 i + s i by
        linarith [F.mark_mono hxy.2 i]) (F.par.inflow_mono hxy.1 i)
  · intro k
    exact F.price_anti k _ _ (F.volume_nonneg s y.1 y.2 k) (F.volume_anti s hxy.1 hxy.2 k)

theorem PhiFS_lower (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hs : ∀ i, 0 ≤ s i)
    {x : State n m} (hx : F.bottom ≤ x) : F.bottom ≤ F.PhiFS a b s x := by
  refine ⟨?_, fun k => F.price_lower k _⟩
  intro i
  change 0 ≤ F.PhiFS_p a b s x.1 x.2 i
  unfold PhiFS_p
  split_ifs
  · exact F.par.c_nonneg i
  · exact add_nonneg (mul_nonneg ha0
      (add_nonneg (add_nonneg (F.e_nonneg i) (F.mark_nonneg hx.2 i)) (hs i)))
      (mul_nonneg hb0 (F.par.inflow_nonneg hx.1 i))

theorem payment_eq_debt (a b : ℝ) (h : ∀ i, F.c i ≤ F.resources s p pr i) :
    F.PhiFS_p a b s p pr = F.c := by
  funext i
  rw [PhiFS_p, ite_eq_left (h i)]

theorem price_eq_one (h : ∀ i, F.c i ≤ F.resources s p pr i) :
    F.PhiFS_pr s p pr = 1 := by
  funext k
  simp [PhiFS_pr, volume, h, F.price_zero]

theorem PhiFS_top (a b : ℝ) (hs : ∀ i, 0 ≤ s i) : F.PhiFS a b s F.top = F.top := by
  have h : ∀ i, F.c i ≤ F.resources s F.c 1 i := by
    intro i
    have hsol : F.par.c i ≤ F.e i + ∑ k, F.q i k + F.par.r i := F.solvent i
    have hm : F.mark 1 i = ∑ k, F.q i k := by simp [mark]
    unfold resources inflow c
    rw [hm, F.par.inflow_c]
    linarith [hs i]
  change (F.PhiFS_p a b s F.c 1, F.PhiFS_pr s F.c 1) = (F.c, 1)
  rw [F.payment_eq_debt a b h, F.price_eq_one h]

theorem PhiFS_mem (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hs : ∀ i, 0 ≤ s i) {x : State n m} (hx : x ∈ Set.Icc F.bottom F.top) :
    F.PhiFS a b s x ∈ Set.Icc F.bottom F.top :=
  ⟨F.PhiFS_lower ha0 hb0 hs hx.1,
    (F.PhiFS_mono ha0 ha1 hb0 hb1 hs hx.1 hx.2).trans (F.PhiFS_top a b hs).le⟩

/-- A joint supersolution bounds a fixed point from above, even for discontinuous prices. -/
theorem exists_fixed_below (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hs : ∀ i, 0 ≤ s i) {v : State n m} (hv : F.bottom ≤ v) (hf : F.PhiFS a b s v ≤ v) :
    ∃ x, F.bottom ≤ x ∧ x ≤ v ∧ F.PhiFS a b s x = x := by
  have hPay : Fact (F.bottom.1 ≤ v.1) := ⟨hv.1⟩
  have hPrice : Fact (F.bottom.2 ≤ v.2) := ⟨hv.2⟩
  let Box := Set.Icc F.bottom.1 v.1 × Set.Icc F.bottom.2 v.2
  let val : Box → State n m := fun x => (x.1.1, x.2.1)
  have lo : ∀ x, F.bottom ≤ val x := fun x => ⟨x.1.2.1, x.2.2.1⟩
  have hi : ∀ x, val x ≤ v := fun x => ⟨x.1.2.2, x.2.2.2⟩
  have lower := fun x => F.PhiFS_lower ha0 hb0 hs (lo x)
  have upper := fun x => (F.PhiFS_mono ha0 ha1 hb0 hb1 hs (lo x) (hi x)).trans hf
  let T : Box →o Box :=
    { toFun := fun x =>
        (⟨(F.PhiFS a b s (val x)).1, (lower x).1, (upper x).1⟩,
         ⟨(F.PhiFS a b s (val x)).2, (lower x).2, (upper x).2⟩)
      monotone' := fun x y h => F.PhiFS_mono ha0 ha1 hb0 hb1 hs (lo x)
        (show val x ≤ val y from h) }
  exact ⟨val (OrderHom.lfp T), lo (OrderHom.lfp T), hi (OrderHom.lfp T),
    congrArg val (OrderHom.map_lfp T)⟩

/-! ### Decoupling -/

/-- At every admissible quote a hedge restores par assets or already covers all debts. -/
def Covers (u : Fin n → ℝ) : Prop :=
  ∀ (pr : Fin m → ℝ), (∀ k, 1 - F.gamma k ≤ pr k) → ∀ i,
    F.par.e i ≤ F.e i + F.mark pr i + u i ∨ F.c i ≤ F.e i + F.mark pr i + u i

theorem hedge_clears (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {u : Fin n → ℝ} (hu : F.Covers u) (hs : ∀ i, 0 ≤ s i) (hc : F.par.IsClearing a b s) :
    F.IsClearingFS a b (fun i => u i + s i) := by
  intro p pr hp0 hp1 hr _ hpay hprice
  have hle : F.par.Phi a b s p ≤ p := by
    intro i
    refine le_trans ?_ (congrFun hpay i).le
    have hx := add_nonneg (F.par.e_nonneg i) (hs i)
    have hy := F.par.inflow_nonneg hp0 i
    rcases hu pr hr i with h | h
    · exact payment_mono (d := F.c i) ha0 ha1 hb0 hb1 hx hy
        (show F.par.e i + s i ≤ F.e i + F.mark pr i + (u i + s i) by linarith) le_rfl
    · unfold PhiFS_p resources inflow
      rw [ite_eq_left (by linarith [hs i])]
      unfold OpenNetwork.Phi c
      split_ifs
      · exact le_rfl
      · linarith [mul_le_mul_of_nonneg_right ha1 hx, mul_le_mul_of_nonneg_right hb1 hy]
  obtain ⟨q, hq0, hqp, hq⟩ := F.par.exists_fixed_below ha0 ha1 hb0 hb1 hs (v := p) hp0 hle
  have heq := hc q hq0 (fun i => (hqp i).trans (hp1 i)) hq
  have hp : p = F.c := le_antisymm hp1 (heq ▸ hqp : F.par.c ≤ p)
  refine ⟨hp, hprice.symm.trans (F.price_eq_one ?_)⟩
  intro i
  have hsol : F.par.c i ≤ F.par.e i + F.par.r i := F.par.solvent i
  rw [hp]
  unfold resources inflow c
  rw [F.par.inflow_c]
  rcases hu pr hr i with h | h
  · linarith [hs i]
  · change F.par.c i ≤ _ at h
    linarith [hs i, F.par.r_nonneg i]

/-- Pass to the infimum without assuming that an optimal interbank injection exists. -/
theorem bailoutCostFS_le_hedge (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {u : Fin n → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu : F.Covers u) :
    F.bailoutCostFS a b ≤ ∑ i, u i + twoBankConst a b * F.W_eff := by
  have h : F.bailoutCostFS a b - ∑ i, u i ≤ F.par.bailoutCost a b := by
    refine le_csInf ⟨_, F.par.clearingCosts_nonempty a b⟩ ?_
    rintro _ ⟨s, hs, hc, rfl⟩
    have hle : F.bailoutCostFS a b ≤ ∑ i, (u i + s i) :=
      csInf_le (F.bddBelow_clearingCostsFS a b) ⟨fun i => u i + s i,
        fun i => add_nonneg (hu0 i) (hs i),
        F.hedge_clears ha0 ha1 hb0 hb1 hu hs hc, rfl⟩
    rw [sum_add_distrib] at hle
    linarith
  unfold W_eff
  linarith [F.par.bailoutCost_le_twoBankConst ha0 ha1 hb0 hb1]

theorem loss_covers : F.Covers (fun i => ∑ k, F.gamma k * F.q i k) := by
  intro pr hr i
  left
  have h : ∑ k, F.q i k ≤ F.mark pr i + ∑ k, F.gamma k * F.q i k := by
    rw [mark, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      linarith [mul_le_mul_of_nonneg_right (hr k) (F.q_nonneg i k)]
  change F.e i + ∑ k, F.q i k ≤ _
  linarith

/-- The full loss hedge plus the sharp interbank bound at par. -/
theorem firesale_decoupling_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    F.bailoutCostFS a b ≤ ∑ k, F.gamma k * F.Q k + twoBankConst a b * F.W_eff := by
  have h := F.bailoutCostFS_le_hedge ha0 ha1 hb0 hb1
    (u := fun i => ∑ k, F.gamma k * F.q i k)
    (fun i => sum_nonneg fun k _ => mul_nonneg (F.gamma_nonneg k) (F.q_nonneg i k))
    F.loss_covers
  simp only [Q, mul_sum]
  rw [sum_comm]
  exact h

/-- The largest discount, with value zero for the empty portfolio universe. -/
noncomputable def gammaMax (γ : Fin m → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ k, γ k ≤ t}

theorem gammaMax_spec {γ : Fin m → ℝ} (hγ : ∀ k, γ k ≤ 1) :
    0 ≤ gammaMax γ ∧ (∀ k, γ k ≤ gammaMax γ) ∧ gammaMax γ ≤ 1 := by
  unfold gammaMax
  have h : (1 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ ∀ k, γ k ≤ t} := ⟨zero_le_one, hγ⟩
  have hb : BddBelow {t : ℝ | 0 ≤ t ∧ ∀ k, γ k ≤ t} := ⟨0, fun _ ht => ht.1⟩
  exact ⟨le_csInf ⟨1, h⟩ fun _ ht => ht.1, fun k => le_csInf ⟨1, h⟩ fun _ ht => ht.2 k,
    csInf_le hb h⟩

/-- A bank needs price protection only on the part of its cash shortfall met by holdings. -/
noncomputable def exposed (i : Fin n) : ℝ :=
  max (F.c i - F.e i) 0 - max (F.c i - F.par.e i) 0

theorem exposed_nonneg (i : Fin n) : 0 ≤ F.exposed i := by
  have h : 0 ≤ ∑ k, F.q i k := sum_nonneg fun k _ => F.q_nonneg i k
  unfold exposed
  apply sub_nonneg.2
  refine max_le ?_ (le_max_right _ _)
  change F.c i - (F.e i + ∑ k, F.q i k) ≤ _
  linarith [le_max_left (F.c i - F.e i) 0]

theorem exposed_covers {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hg : ∀ k, F.gamma k ≤ g) :
    F.Covers (fun i => g * F.exposed i) := by
  intro pr hr i
  have h : (1 - g) * (∑ k, F.q i k) ≤ F.mark pr i := by
    rw [mul_sum]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by linarith [hg k, hr k])
      (F.q_nonneg i k)
  have he : F.par.e i = F.e i + ∑ k, F.q i k := rfl
  have hq : 0 ≤ ∑ k, F.q i k := sum_nonneg fun k _ => F.q_nonneg i k
  dsimp only [Covers, exposed]
  rcases le_total (F.par.e i) (F.c i) with hle | hle
  · left
    rw [max_eq_left (by linarith : 0 ≤ F.c i - F.e i),
      max_eq_left (by linarith : 0 ≤ F.c i - F.par.e i), he]
    linarith
  · right
    rw [max_eq_right (by linarith : F.c i - F.par.e i ≤ 0), sub_zero]
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (F.c i - F.e i) 0) hg0
    have h2 := mul_le_mul_of_nonneg_left
      (show F.c i - F.e i ≤ ∑ k, F.q i k by linarith) (sub_nonneg.2 hg1)
    linarith

/-- The two disjoint parts of the cash shortfall carry their own coefficients. -/
theorem firesale_decoupling_max (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    F.bailoutCostFS a b ≤ max (gammaMax F.gamma) (twoBankConst a b) * F.S_FS := by
  obtain ⟨hg0, hg, hg1⟩ := gammaMax_spec F.gamma_le_one
  refine (F.bailoutCostFS_le_hedge ha0 ha1 hb0 hb1
    (u := fun i => gammaMax F.gamma * F.exposed i)
    (fun i => mul_nonneg hg0 (F.exposed_nonneg i)) (F.exposed_covers hg0 hg1 hg)).trans ?_
  rw [← mul_sum]
  have h : F.S_FS = ∑ i, F.exposed i + F.W_eff := by
    unfold S_FS exposed W_eff OpenNetwork.S c
    rw [sum_sub_distrib]
    ring
  rw [h, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sum_nonneg fun i _ => F.exposed_nonneg i))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) F.par.S_nonneg)

theorem clearingCostsFS_nonempty (a b : ℝ) : F.S_FS ∈ F.clearingCostsFS a b := by
  refine ⟨fun i => max (F.c i - F.e i) 0, fun _ => le_max_right _ _, ?_, rfl⟩
  intro p pr hp _ hr _ hpay hprice
  have h : ∀ i, F.c i ≤ F.resources (fun j => max (F.c j - F.e j) 0) p pr i := by
    intro i
    unfold resources inflow
    linarith [F.par.inflow_nonneg hp i, F.mark_nonneg hr i, le_max_left (F.c i - F.e i) 0]
  exact ⟨hpay.symm.trans (F.payment_eq_debt a b h), hprice.symm.trans (F.price_eq_one h)⟩

/-- If a price vector sustains at least its own sales even at full payments, clearing
forces that vector to be par. -/
theorem par_of_price_bound (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hs : ∀ i, 0 ≤ s i) (hc : F.IsClearingFS a b s)
    (hr0 : ∀ k, 1 - F.gamma k ≤ pr k) (hr1 : ∀ k, pr k ≤ 1)
    (hr : F.PhiFS_pr s F.c pr ≤ pr) : pr = 1 := by
  have hl : F.bottom ≤ (F.c, pr) := ⟨F.par.c_nonneg, hr0⟩
  have hu : (F.c, pr) ≤ F.top := ⟨le_rfl, hr1⟩
  have ht := F.PhiFS_mem ha0 ha1 hb0 hb1 hs (x := (F.c, pr)) ⟨hl, hu⟩
  obtain ⟨x, hx, hx', hf⟩ := F.exists_fixed_below ha0 ha1 hb0 hb1 hs hl ⟨ht.2.1, hr⟩
  have he := hc x.1 x.2 hx.1 hx'.1 hx.2 (fun k => (hx'.2 k).trans (hr1 k))
    (congrArg Prod.fst hf) (congrArg Prod.snd hf)
  exact le_antisymm hr1 (he.2.ge.trans hx'.2)

theorem holding_le_volume {i : Fin n} (h : ¬ F.c i ≤ F.resources s p pr i) (k : Fin m) :
    F.q i k ≤ F.volume s p pr k := by
  have h0 : ∀ j : Fin n, 0 ≤ (if F.c j ≤ F.resources s p pr j then 0 else F.q j k) := by
    intro j
    split_ifs
    exacts [le_rfl, F.q_nonneg j k]
  have hle := single_le_sum (f := fun j => if F.c j ≤ F.resources s p pr j then 0 else F.q j k)
    (fun j _ => h0 j) (mem_univ i)
  rw [ite_eq_right h] at hle
  exact hle

/-! ### Sharpness at fixed dimensions and discounts -/

section Discounts

variable (γ : Fin m → ℝ) (h0 : ∀ k, 0 ≤ γ k) (h1 : ∀ k, γ k ≤ 1)

/-- A network with no holdings has exactly its original clearing problem. -/
def cashOnly (N : OpenNetwork n) : FireSaleNetwork n m where
  L := N.L
  e := N.e
  d := N.d
  q _ _ := 0
  gamma := γ
  price _ _ := 1
  nonneg := N.nonneg
  e_nonneg := N.e_nonneg
  d_nonneg := N.d_nonneg
  diag := N.diag
  q_nonneg _ _ := le_rfl
  gamma_nonneg := h0
  gamma_le_one := h1
  price_lower k _ := by linarith [h0 k]
  price_upper _ _ := le_rfl
  price_zero _ := rfl
  price_anti _ _ _ _ _ := le_rfl
  solvent i := by simpa using N.solvent i

theorem cashOnly_cost (N : OpenNetwork n) (a b : ℝ) :
    (cashOnly γ h0 h1 N).bailoutCostFS a b = N.bailoutCost a b := by
  let G := cashOnly γ h0 h1 N
  have hp : ∀ s p pr, G.PhiFS_p a b s p pr = N.Phi a b s p := by
    intro s p pr
    funext i
    have hm : G.mark pr i = 0 := by simp [mark, G, cashOnly]
    unfold PhiFS_p resources
    rw [hm, add_zero]; rfl
  have he : G.clearingCostsFS a b = N.clearingCosts a b := by
    ext t
    constructor
    · rintro ⟨s, hs, hc, rfl⟩
      refine ⟨s, hs, ?_, rfl⟩
      intro p hp0 hp1 hf
      exact (hc p 1 hp0 hp1 (fun k => by change 1 - γ k ≤ 1; linarith [h0 k])
        (fun _ => le_rfl) ((hp s p 1).trans hf) rfl).1
    · rintro ⟨s, hs, hc, rfl⟩
      refine ⟨s, hs, ?_, rfl⟩
      intro p pr hp0 hp1 _ _ hf hr
      exact ⟨hc p hp0 hp1 ((hp s p pr).symm.trans hf), hr.symm⟩
  exact congrArg sInf he

/-- One bank owes one unit outside and holds one unit of asset `k₀`. Any positive sale
takes its price to the floor. All other banks are inactive. -/
noncomputable def pureAsset (i₀ : Fin n) (k₀ : Fin m) : FireSaleNetwork n m where
  L _ _ := 0
  e _ := 0
  d i := if i = i₀ then 1 else 0
  q i k := if i = i₀ then (if k = k₀ then 1 else 0) else 0
  gamma := γ
  price k x := if x ≤ 0 then 1 else 1 - γ k
  nonneg _ _ := le_rfl
  e_nonneg _ := le_rfl
  d_nonneg i := by split_ifs <;> norm_num
  diag _ := rfl
  q_nonneg i k := by split_ifs <;> norm_num
  gamma_nonneg := h0
  gamma_le_one := h1
  price_lower k x := by split_ifs <;> linarith [h0 k]
  price_upper k x := by split_ifs <;> linarith [h0 k]
  price_zero k := by simp
  price_anti k x y _ h := by split_ifs <;> linarith [h0 k]
  solvent i := by by_cases hi : i = i₀ <;> simp [hi]

theorem pureAsset_S (i₀ : Fin n) (k₀ : Fin m) : (pureAsset γ h0 h1 i₀ k₀).S_FS = 1 := by
  have h : ∀ i, max ((pureAsset γ h0 h1 i₀ k₀).c i - (pureAsset γ h0 h1 i₀ k₀).e i) 0 =
      (if i = i₀ then 1 else 0) := by
    intro i
    by_cases hi : i = i₀ <;>
      simp [c, par, OpenNetwork.c, pureAsset, hi]
  simp [S_FS, h]

theorem pureAsset_cost (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (i₀ : Fin n) (k₀ : Fin m) : (pureAsset γ h0 h1 i₀ k₀).bailoutCostFS a b = γ k₀ := by
  let G := pureAsset γ h0 h1 i₀ k₀
  have hd : G.c i₀ = 1 := by simp [G, c, par, OpenNetwork.c, pureAsset]
  have hm : ∀ r, G.mark r i₀ = r k₀ := by
    intro r
    simp [mark, G, pureAsset, mul_ite]
  have he : G.e i₀ = 0 := rfl
  have hcost : IsLeast (G.clearingCostsFS a b) (γ k₀) := by
    constructor
    · refine ⟨fun i => if i = i₀ then γ k₀ else 0, ?_, ?_, by simp⟩
      · intro i
        dsimp only
        split_ifs
        exacts [h0 k₀, le_rfl]
      intro p pr hp _ hr _ hf hpr
      have h : ∀ i, G.c i ≤ G.resources (fun j => if j = i₀ then γ k₀ else 0) p pr i := by
        intro i
        have hrecv : 0 ≤ G.inflow p i := G.par.inflow_nonneg hp i
        by_cases hi : i = i₀
        · subst i
          have hfloor : 1 - γ k₀ ≤ pr k₀ := hr k₀
          rw [resources, hd, he, hm, ite_eq_left rfl]
          linarith
        · have hd' : G.c i = 0 := by simp [G, c, par, OpenNetwork.c, pureAsset, hi]
          rw [resources, hd', ite_eq_right hi]
          linarith [G.e_nonneg i, G.mark_nonneg hr i]
      exact ⟨hf.symm.trans (G.payment_eq_debt a b h), hpr.symm.trans (G.price_eq_one h)⟩
    · rintro _ ⟨s, hs, hc, rfl⟩
      refine le_trans ?_ (single_le_sum (f := s) (fun j _ => hs j) (mem_univ i₀))
      by_contra hlt
      let r : Fin m → ℝ := fun k => if k = k₀ then 1 - γ k else 1
      have hr : r k₀ = 1 - γ k₀ := by simp [r]
      have hrecv : G.inflow G.c i₀ = 0 := by
        change G.par.inflow G.par.c i₀ = 0
        rw [OpenNetwork.inflow_c]
        simp [OpenNetwork.r, G, par, pureAsset]
      have hdef : ¬ G.c i₀ ≤ G.resources s G.c r i₀ := by
        rw [resources, hd, he, hm, hr, hrecv]
        linarith
      have hv : 1 ≤ G.volume s G.c r k₀ := by
        have hq : G.q i₀ k₀ = 1 := by simp [G, pureAsset]
        exact hq.ge.trans (G.holding_le_volume hdef k₀)
      have hlo : ∀ k, 1 - G.gamma k ≤ r k := by
        intro k
        change 1 - γ k ≤ _
        unfold r
        split_ifs <;> linarith [h0 k]
      have hhi : ∀ k, r k ≤ 1 := by
        intro k
        unfold r
        split_ifs <;> linarith [h0 k]
      have hb : G.PhiFS_pr s G.c r ≤ r := by
        intro k
        by_cases hk : k = k₀
        · subst k
          rw [hr]
          change (if G.volume s G.c r k₀ ≤ 0 then 1 else 1 - γ k₀) ≤ _
          exact (ite_eq_right (by linarith : ¬ G.volume s G.c r k₀ ≤ 0)).le
        · rw [show r k = 1 by simp [r, hk]]
          exact G.price_upper k _
      have hpar := G.par_of_price_bound ha0 ha1 hb0 hb1 hs hc hlo hhi hb
      have hfull : r k₀ = 1 := congrFun hpar k₀
      linarith [hs i₀]
  exact hcost.csInf_eq

include h0 h1 in
/-- The joint constant is sharp for each fixed discount vector with at least one asset.
The interbank term is a supremum, as in `OpenNetwork.isLUB_solvent_all`. -/
theorem firesale_decoupling_sharp (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hn : 2 ≤ n) (hm : 1 ≤ m) :
    IsLUB {x : ℝ | ∃ G : FireSaleNetwork n m, G.gamma = γ ∧ 0 < G.S_FS ∧
      x = G.bailoutCostFS a b / G.S_FS} (max (gammaMax γ) (twoBankConst a b)) := by
  constructor
  · rintro _ ⟨G, hG, hS, rfl⟩
    rw [← hG, div_le_iff₀ hS]
    exact G.firesale_decoupling_max ha0 ha1 hb0 hb1
  · intro M hM
    have hγ : ∀ k, γ k ≤ M := by
      intro k
      let i : Fin n := ⟨0, by omega⟩
      have hS := pureAsset_S γ h0 h1 i k
      have h := hM ⟨pureAsset γ h0 h1 i k, rfl, by rw [hS]; norm_num, rfl⟩
      simpa [hS, pureAsset_cost γ h0 h1 ha0 ha1 hb0 hb1] using h
    refine max_le ?_ ?_
    · let k : Fin m := ⟨0, by omega⟩
      exact csInf_le (show BddBelow {t : ℝ | 0 ≤ t ∧ ∀ j, γ j ≤ t} from
        ⟨0, fun _ ht => ht.1⟩) ⟨(h0 k).trans (hγ k), hγ⟩
    · apply (OpenNetwork.isLUB_solvent_all ha0 ha1 hb0 hb1 hn).2
      rintro _ ⟨N, hS, rfl⟩
      have h := hM ⟨cashOnly γ h0 h1 N, rfl, hS, rfl⟩
      rw [cashOnly_cost] at h
      exact h

end Discounts

/-! ### Two-bank sequential triage -/

/-- Rescue of bank `i` alone: with the injection `t` to `i` and nothing to the other bank,
bank `i` pays in full at every equilibrium. -/
def FirstSafe (G : FireSaleNetwork 2 m) (a b : ℝ) (i : Fin 2) (t : ℝ) : Prop :=
  ∀ (p : Fin 2 → ℝ) (pr : Fin m → ℝ), (∀ j, 0 ≤ p j) → (∀ j, p j ≤ G.c j) →
    (∀ k, 1 - G.gamma k ≤ pr k) → (∀ k, pr k ≤ 1) →
    G.PhiFS_p a b (Pi.single i t) p pr = p → G.PhiFS_pr (Pi.single i t) p pr = pr →
    p i = G.c i

/-- Costs of the rescues that make bank `i` safe on its own before the other bank is funded.
The first injection stays on the books, and the final injections clear the network. -/
def sequentialCosts (G : FireSaleNetwork 2 m) (a b : ℝ) (i : Fin 2) : Set ℝ :=
  {t | ∃ s : Fin 2 → ℝ, (∀ j, 0 ≤ s j) ∧ G.FirstSafe a b i (s i) ∧
    G.IsClearingFS a b s ∧ ∑ j, s j = t}

/-- The least cost of a sequential rescue that starts with bank `i`. -/
noncomputable def B_seq (G : FireSaleNetwork 2 m) (a b : ℝ) (i : Fin 2) : ℝ :=
  sInf (G.sequentialCosts a b i)

/-- The least cost of a sequential rescue over both orders. -/
noncomputable def B_seq_opt (G : FireSaleNetwork 2 m) (a b : ℝ) : ℝ :=
  min (G.B_seq a b 0) (G.B_seq a b 1)

/-- An injection that clears and funds one bank only is a sequential rescue starting with
that bank. -/
theorem firstSafe_of_clears (G : FireSaleNetwork 2 m) {i : Fin 2} {t : ℝ}
    (h : G.IsClearingFS a b (Pi.single i t)) : G.FirstSafe a b i t :=
  fun p pr h0 h1 h2 h3 h4 h5 => congrFun (h p pr h0 h1 h2 h3 h4 h5).1 i

/-- Bank 0 owes one unit to bank 1, bank 1 owes `r` units to bank 0. Bank 0 holds `1 - r` units
of an illiquid asset, whose price falls linearly from par to `b` when they are all sold. There is
no cash and there are no outside debts. -/
noncomputable def loop (r b : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    FireSaleNetwork 2 1 where
  L := ![![0, 1], ![r, 0]]
  e := 0
  d := 0
  q := ![![1 - r], ![0]]
  gamma _ := 1 - b
  price _ x := max b (1 - (1 - b) / (1 - r) * max x 0)
  nonneg i j := by fin_cases i <;> fin_cases j <;> simp [hr0]
  e_nonneg _ := le_rfl
  d_nonneg _ := le_rfl
  diag i := by fin_cases i <;> rfl
  q_nonneg i k := by fin_cases i <;> fin_cases k <;> simp [hr1]
  gamma_nonneg _ := sub_nonneg.2 hb1
  gamma_le_one _ := by linarith
  price_lower _ x := by rw [sub_sub_cancel]; exact le_max_left _ _
  price_upper _ x := max_le hb1 (sub_le_self _ (mul_nonneg
    (div_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hr1)) (le_max_right _ _)))
  price_zero _ := by simp [hb1]
  price_anti _ x y _ h := max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (max_le_max h le_rfl) (div_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hr1))) _)
  solvent i := by fin_cases i <;> simp [Fin.sum_univ_two, hr1]

section Loop

variable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)

theorem loop_debt : (loop r b hr0 hr1 hb0 hb1).c 0 = 1 ∧ (loop r b hr0 hr1 hb0 hb1).c 1 = r := by
  constructor <;> simp [c, par, OpenNetwork.c, loop, Fin.sum_univ_two]

theorem loop_resources (s p : Fin 2 → ℝ) (pr : Fin 1 → ℝ) (h0 : 0 ≤ p 1) (h1 : p 1 ≤ r) :
    (loop r b hr0 hr1 hb0 hb1).mark pr 0 = pr 0 * (1 - r) ∧
    (loop r b hr0 hr1 hb0 hb1).mark pr 1 = 0 ∧
    (loop r b hr0 hr1 hb0 hb1).inflow p 0 = p 1 ∧
    (loop r b hr0 hr1 hb0 hb1).inflow p 1 = p 0 ∧
    (loop r b hr0 hr1 hb0 hb1).resources s p pr 0 = pr 0 * (1 - r) + s 0 + p 1 ∧
    (loop r b hr0 hr1 hb0 hb1).resources s p pr 1 = s 1 + p 0 := by
  have hm0 : (loop r b hr0 hr1 hb0 hb1).mark pr 0 = pr 0 * (1 - r) := by simp [mark, loop]
  have hm1 : (loop r b hr0 hr1 hb0 hb1).mark pr 1 = 0 := by simp [mark, loop]
  have hi0 : (loop r b hr0 hr1 hb0 hb1).inflow p 0 = p 1 := by
    have h : r / r * p 1 = p 1 := by
      rcases eq_or_ne r 0 with h | h
      · rw [le_antisymm (h ▸ h1) h0, mul_zero]
      · rw [div_self h, one_mul]
    simpa [inflow, OpenNetwork.inflow, OpenNetwork.Q_apply, OpenNetwork.P, OpenNetwork.c, par,
      loop, Fin.sum_univ_two] using h
  have hi1 : (loop r b hr0 hr1 hb0 hb1).inflow p 1 = p 0 := by
    simp [inflow, OpenNetwork.inflow, OpenNetwork.Q_apply, OpenNetwork.P, OpenNetwork.c, par,
      loop, Fin.sum_univ_two]
  refine ⟨hm0, hm1, hi0, hi1, ?_, ?_⟩
  · rw [resources, hm0, hi0, show (loop r b hr0 hr1 hb0 hb1).e 0 = 0 from rfl, zero_add]
  · rw [resources, hm1, hi1, show (loop r b hr0 hr1 hb0 hb1).e 1 = 0 from rfl]; ring

/-- The quote times the holding of bank 0: par if it survives, the floor if it defaults. -/
theorem loop_price (s p : Fin 2 → ℝ) (pr : Fin 1 → ℝ) (h0 : 0 ≤ p 1) (h1 : p 1 ≤ r) :
    (1 ≤ pr 0 * (1 - r) + s 0 + p 1 → (loop r b hr0 hr1 hb0 hb1).PhiFS_pr s p pr 0 = 1) ∧
    (pr 0 * (1 - r) + s 0 + p 1 < 1 →
      (loop r b hr0 hr1 hb0 hb1).PhiFS_pr s p pr 0 * (1 - r) = b * (1 - r)) := by
  have hq0 : (loop r b hr0 hr1 hb0 hb1).q 0 0 = 1 - r := rfl
  have hq1 : (loop r b hr0 hr1 hb0 hb1).q 1 0 = 0 := rfl
  have hp : ∀ x, (loop r b hr0 hr1 hb0 hb1).price 0 x =
    max b (1 - (1 - b) / (1 - r) * max x 0) := fun _ => rfl
  obtain ⟨-, -, -, -, hres, -⟩ := loop_resources hr0 hr1 hb0 hb1 s p pr h0 h1
  constructor <;> intro h
  · rw [PhiFS_pr, volume, Fin.sum_univ_two, hq0, hq1, (loop_debt hr0 hr1 hb0 hb1).1, hres,
      ite_eq_left h, ite_self, add_zero]
    exact (loop r b hr0 hr1 hb0 hb1).price_zero 0
  · rw [PhiFS_pr, volume, Fin.sum_univ_two, hq0, hq1, (loop_debt hr0 hr1 hb0 hb1).1, hres,
      ite_eq_right h.not_ge, ite_self, add_zero, hp, max_eq_left (sub_nonneg.2 hr1)]
    rcases eq_or_lt_of_le hr1 with h2 | h2
    · simp [h2]
    · rw [div_mul_cancel₀ _ (sub_pos.2 h2).ne', sub_sub_cancel, max_self]

/-- The joint equations of the loop, bank by bank. -/
theorem loop_fixed {s p : Fin 2 → ℝ} {pr : Fin 1 → ℝ} (h0 : 0 ≤ p 1) (h1 : p 1 ≤ r)
    (hp : (loop r b hr0 hr1 hb0 hb1).PhiFS_p a b s p pr = p)
    (hpr : (loop r b hr0 hr1 hb0 hb1).PhiFS_pr s p pr = pr) :
    (p 0 = 1 ∨ b * (1 - r) + s 0 + p 1 < 1 ∧ p 0 = a * (b * (1 - r) + s 0) + b * p 1) ∧
    (p 1 = r ∨ s 1 + p 0 < r ∧ p 1 = a * s 1 + b * p 0) := by
  obtain ⟨hm0, hm1, hi0, hi1, hres0, hres1⟩ := loop_resources hr0 hr1 hb0 hb1 s p pr h0 h1
  have e0 := congrFun hp 0
  have e1 := congrFun hp 1
  rw [PhiFS_p, (loop_debt hr0 hr1 hb0 hb1).1, hres0, hm0, hi0,
    show (loop r b hr0 hr1 hb0 hb1).e 0 = 0 from rfl, zero_add] at e0
  rw [PhiFS_p, (loop_debt hr0 hr1 hb0 hb1).2, hres1, hm1, hi1,
    show (loop r b hr0 hr1 hb0 hb1).e 1 = 0 from rfl, zero_add, zero_add] at e1
  constructor
  · by_cases h : 1 ≤ pr 0 * (1 - r) + s 0 + p 1
    · exact Or.inl (by rw [ite_eq_left h] at e0; exact e0.symm)
    · have hf := (loop_price hr0 hr1 hb0 hb1 s p pr h0 h1).2 (not_le.1 h)
      rw [hpr] at hf
      rw [ite_eq_right h, hf] at e0
      rw [hf] at h
      exact Or.inr ⟨not_le.1 h, e0.symm⟩
  · by_cases h : r ≤ s 1 + p 0
    · exact Or.inl (by rw [ite_eq_left h] at e1; exact e1.symm)
    · exact Or.inr ⟨not_le.1 h, by rw [ite_eq_right h] at e1; exact e1.symm⟩

/-- Payments of the loop when bank 0 defaults and the price is at its floor. -/
theorem loop_default {s p : Fin 2 → ℝ} (h0 : 0 ≤ p 1) (h1 : p 1 ≤ r)
    (hd : b * (1 - r) + s 0 + p 1 < 1) (hp0 : p 0 = a * (b * (1 - r) + s 0) + b * p 1)
    (hp1 : r ≤ s 1 + p 0 ∧ p 1 = r ∨ s 1 + p 0 < r ∧ p 1 = a * s 1 + b * p 0) :
    ∃ pr : Fin 1 → ℝ, (∀ k, 1 - (loop r b hr0 hr1 hb0 hb1).gamma k ≤ pr k) ∧ (∀ k, pr k ≤ 1) ∧
      (loop r b hr0 hr1 hb0 hb1).PhiFS_p a b s p pr = p ∧
      (loop r b hr0 hr1 hb0 hb1).PhiFS_pr s p pr = pr := by
  let N := loop r b hr0 hr1 hb0 hb1
  -- One price step from the floor. It keeps the value `b * (1 - r)` of the holding.
  let pr := N.PhiFS_pr s p fun _ => b
  have hv : pr 0 * (1 - r) = b * (1 - r) := (loop_price hr0 hr1 hb0 hb1 s p _ h0 h1).2 hd
  obtain ⟨hm0, hm1, hi0, hi1, hres0, hres1⟩ := loop_resources hr0 hr1 hb0 hb1 s p pr h0 h1
  obtain ⟨-, -, -, -, hb, hb'⟩ := loop_resources hr0 hr1 hb0 hb1 s p (fun _ => b) h0 h1
  have hres : ∀ i, N.resources s p pr i = N.resources s p (fun _ => b) i :=
    Fin.forall_fin_two.2 ⟨by rw [hres0, hb, hv], by rw [hres1, hb']⟩
  refine ⟨pr, fun k => N.price_lower k _, fun k => N.price_upper k _, ?_, ?_⟩
  · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [PhiFS_p, (loop_debt hr0 hr1 hb0 hb1).1, hres0, hm0, hi0, hv, ite_eq_right hd.not_ge,
        show (loop r b hr0 hr1 hb0 hb1).e 0 = 0 from rfl, zero_add, hp0]
    · rw [PhiFS_p, (loop_debt hr0 hr1 hb0 hb1).2, hres1, hm1, hi1,
        show (loop r b hr0 hr1 hb0 hb1).e 1 = 0 from rfl, zero_add, zero_add]
      rcases hp1 with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [ite_eq_left h, h']
      · rw [ite_eq_right h.not_ge, h']
  · funext k
    change N.price k (N.volume s p pr k) = N.price k (N.volume s p (fun _ => b) k)
    simp only [volume, hres]

end Loop

section LoopCosts

variable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
  (hb1 : b < 1)

include ha0 ha1 hb0 hb1 in
/-- If both banks fall short after a joint default, the joint default is an equilibrium. -/
theorem loop_both_default {s : Fin 2 → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h0 : (1 - b ^ 2 + a * b) * (b * (1 - r) + s 0) + a * s 1 < 1 - b ^ 2)
    (h1 : (1 - b ^ 2 + a * b) * s 1 + a * (b * (1 - r) + s 0) < r * (1 - b ^ 2)) :
    ∃ (p : Fin 2 → ℝ) (pr : Fin 1 → ℝ), (∀ i, 0 ≤ p i) ∧
      (∀ i, p i ≤ (loop r b hr0 hr1 hb0 hb1.le).c i) ∧
      (∀ k, 1 - (loop r b hr0 hr1 hb0 hb1.le).gamma k ≤ pr k) ∧ (∀ k, pr k ≤ 1) ∧
      (loop r b hr0 hr1 hb0 hb1.le).PhiFS_p a b s p pr = p ∧
      (loop r b hr0 hr1 hb0 hb1.le).PhiFS_pr s p pr = pr ∧ p 0 < 1 ∧ p 1 < r := by
  have hD : 0 < 1 - b ^ 2 := by nlinarith
  have hx : 0 ≤ b * (1 - r) + s 0 := add_nonneg (mul_nonneg hb0 (sub_nonneg.2 hr1)) (hs 0)
  have hy := hs 1
  set x := b * (1 - r) + s 0 with hxdef
  set y := s 1
  let u := a * (x + b * y) / (1 - b ^ 2)
  let v := a * (y + b * x) / (1 - b ^ 2)
  have hu : u * (1 - b ^ 2) = a * (x + b * y) := div_mul_cancel₀ _ hD.ne'
  have hv : v * (1 - b ^ 2) = a * (y + b * x) := div_mul_cancel₀ _ hD.ne'
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg ha0 (add_nonneg hx (mul_nonneg hb0 hy))) hD.le
  have hv0 : 0 ≤ v := div_nonneg (mul_nonneg ha0 (add_nonneg hy (mul_nonneg hb0 hx))) hD.le
  have hu' : u = a * x + b * v := mul_right_cancel₀ hD.ne' (by linear_combination hu - b * hv)
  have hv' : v = a * y + b * u := mul_right_cancel₀ hD.ne' (by linear_combination hv - b * hu)
  have hd0 : x + v < 1 := lt_of_mul_lt_mul_right (by linear_combination h0 + hv) hD.le
  have hd1 : y + u < r := lt_of_mul_lt_mul_right (by linear_combination h1 + hu) hD.le
  have hu1 : u < 1 := by nlinarith [mul_le_mul_of_nonneg_right ha1 hx]
  have hv1 : v < r := by nlinarith [mul_le_mul_of_nonneg_right ha1 hy]
  obtain ⟨pr, hl, hh, hp, hpr⟩ := loop_default hr0 hr1 hb0 hb1.le (a := a) (s := s)
    (p := ![u, v]) hv0 hv1.le hd0 hu' (Or.inr ⟨hd1, hv'⟩)
  refine ⟨![u, v], pr, Fin.forall_fin_two.2 ⟨hu0, hv0⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    hl, hh, hp, hpr, hu1, hv1⟩
  · rw [(loop_debt hr0 hr1 hb0 hb1.le).1]; exact hu1.le
  · rw [(loop_debt hr0 hr1 hb0 hb1.le).2]; exact hv1.le

omit ha0 in
include hb0 hb1 in
/-- Bank 1 pays in full at every equilibrium once it can do so after a joint default. -/
theorem loop_debtor_pays {s p : Fin 2 → ℝ} {pr : Fin 1 → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h1 : r * (1 - b ^ 2) ≤ (1 - b ^ 2 + a * b) * s 1 + a * (b * (1 - r) + s 0))
    (hp0 : 0 ≤ p 1) (hp1 : p 1 ≤ r)
    (hp : (loop r b hr0 hr1 hb0 hb1.le).PhiFS_p a b s p pr = p)
    (hpr : (loop r b hr0 hr1 hb0 hb1.le).PhiFS_pr s p pr = pr) : p 1 = r := by
  have hD : 0 < 1 - b ^ 2 := by nlinarith
  obtain ⟨h, h' | ⟨h', h''⟩⟩ := loop_fixed hr0 hr1 hb0 hb1.le hp0 hp1 hp hpr
  · exact h'
  exfalso
  rcases h with h | ⟨-, h⟩
  · linarith [hs 1]
  · have : (s 1 + p 0) * (1 - b ^ 2) < r * (1 - b ^ 2) := mul_lt_mul_of_pos_right h' hD
    have e : p 0 * (1 - b ^ 2) = a * (b * (1 - r) + s 0) + a * b * s 1 := by
      linear_combination h + b * h''
    linarith

include ha1 in
/-- If both banks pay in full at an equilibrium, its price is par. -/
theorem loop_all_pay {s p : Fin 2 → ℝ} {pr : Fin 1 → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h0 : p 0 = 1) (h1 : p 1 = r)
    (hp : (loop r b hr0 hr1 hb0 hb1.le).PhiFS_p a b s p pr = p)
    (hpr : (loop r b hr0 hr1 hb0 hb1.le).PhiFS_pr s p pr = pr) :
    p = (loop r b hr0 hr1 hb0 hb1.le).c ∧ pr = 1 := by
  have hp0 : 0 ≤ p 1 := hr0.trans_eq h1.symm
  obtain ⟨hm, -, hi, -, e0, e1⟩ := loop_resources hr0 hr1 hb0 hb1.le s p pr hp0 h1.le
  obtain ⟨c0, c1⟩ := loop_debt hr0 hr1 hb0 hb1.le
  have hres : ∀ i, (loop r b hr0 hr1 hb0 hb1.le).c i ≤
      (loop r b hr0 hr1 hb0 hb1.le).resources s p pr i := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [c0, e0]
      by_contra hlt
      have hf := (loop_price hr0 hr1 hb0 hb1.le s p pr hp0 h1.le).2 (not_le.1 hlt)
      have e := congrFun hp 0
      rw [PhiFS_p, c0, e0, ite_eq_right hlt, hm, hi, show (loop r b hr0 hr1 hb0 hb1.le).e 0 = 0
        from rfl, zero_add, h0, h1] at e
      rw [hpr] at hf
      rw [hf] at hlt e
      rw [h1] at hlt
      have hx : 0 ≤ b * (1 - r) + s 0 := add_nonneg (mul_nonneg hb0 (sub_nonneg.2 hr1)) (hs 0)
      linarith [mul_le_mul_of_nonneg_right ha1 hx, mul_le_mul_of_nonneg_right hb1.le hr0]
    · rw [c1, e1]
      linarith [hs 1]
  exact ⟨hp.symm.trans (payment_eq_debt _ a b hres), hpr.symm.trans (price_eq_one _ hres)⟩

omit ha0 in
include ha1 in
/-- The clearing test of the loop: bank 0 gets its fire-sale loss `(1 - b) * (1 - r)`, and one of
the banks can pay after a joint default. -/
theorem loop_clears {s : Fin 2 → ℝ} (hs : ∀ i, 0 ≤ s i) (h0 : (1 - b) * (1 - r) ≤ s 0)
    (h : 1 - b ^ 2 ≤ (1 - b ^ 2 + a * b) * (b * (1 - r) + s 0) + a * s 1 ∨
      r * (1 - b ^ 2) ≤ (1 - b ^ 2 + a * b) * s 1 + a * (b * (1 - r) + s 0)) :
    (loop r b hr0 hr1 hb0 hb1.le).IsClearingFS a b s := by
  intro p pr hp0 hp1 _ _ hp hpr
  have hD : 0 < 1 - b ^ 2 := by nlinarith
  have hr : p 1 ≤ r := (hp1 1).trans_eq (loop_debt hr0 hr1 hb0 hb1.le).2
  have hall : p 0 = 1 ∧ p 1 = r := by
    obtain ⟨h2, h3⟩ := loop_fixed hr0 hr1 hb0 hb1.le (hp0 1) hr hp hpr
    have hpay : p 0 = 1 := by
      rcases h2 with h2 | ⟨h2, h4⟩
      · exact h2
      exfalso
      rcases h3 with h3 | ⟨h3, h5⟩
      · linarith
      rcases h with h | h
      · have : (b * (1 - r) + s 0 + p 1) * (1 - b ^ 2) < 1 * (1 - b ^ 2) :=
          mul_lt_mul_of_pos_right h2 hD
        have e : p 1 * (1 - b ^ 2) = a * s 1 + a * b * (b * (1 - r) + s 0) := by
          linear_combination h5 + b * h4
        linarith
      · linarith [loop_debtor_pays hr0 hr1 hb0 hb1 hs h (hp0 1) hr hp hpr]
    refine ⟨hpay, ?_⟩
    rcases h3 with h3 | ⟨h3, -⟩
    · exact h3
    · linarith [hs 1]
  exact loop_all_pay hr0 hr1 ha1 hb0 hb1 hs hall.1 hall.2 hp hpr

include ha0 ha1 in
/-- Every clearing injection covers the fire-sale loss of bank 0. -/
theorem loop_loss_le {s : Fin 2 → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hc : (loop r b hr0 hr1 hb0 hb1.le).IsClearingFS a b s) : (1 - b) * (1 - r) ≤ s 0 := by
  by_contra h
  let N := loop r b hr0 hr1 hb0 hb1.le
  obtain ⟨c0, c1⟩ := loop_debt hr0 hr1 hb0 hb1.le
  have hr : r < 1 := by
    by_contra h'
    rw [le_antisymm hr1 (not_lt.1 h'), sub_self, mul_zero] at h
    exact h (hs 0)
  have hf := (loop_price hr0 hr1 hb0 hb1.le s N.c (fun _ => b) (hr0.trans_eq c1.symm) c1.le).2 (by
    rw [c1]; linarith)
  have he := N.par_of_price_bound ha0 ha1 hb0 hb1.le hs hc (pr := fun _ => b)
    (fun _ => (sub_sub_cancel 1 b).le) (fun _ => hb1.le) (by
      intro k
      rw [Subsingleton.elim k 0]
      exact (mul_right_cancel₀ (sub_pos.2 hr).ne' hf).le)
  exact hb1.ne (congrFun he 0)

include ha0 ha1 in
/-- Every clearing injection lets one of the banks pay after a joint default. -/
theorem loop_clears_or {s : Fin 2 → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hc : (loop r b hr0 hr1 hb0 hb1.le).IsClearingFS a b s) :
    1 - b ^ 2 ≤ (1 - b ^ 2 + a * b) * (b * (1 - r) + s 0) + a * s 1 ∨
      r * (1 - b ^ 2) ≤ (1 - b ^ 2 + a * b) * s 1 + a * (b * (1 - r) + s 0) := by
  by_contra h
  rw [not_or, not_le, not_le] at h
  obtain ⟨p, pr, h0, h1, h2, h3, h4, h5, h6, -⟩ :=
    loop_both_default hr0 hr1 ha0 ha1 hb0 hb1 hs h.1 h.2
  exact h6.ne ((congrFun (hc p pr h0 h1 h2 h3 h4 h5).1 0).trans (loop_debt hr0 hr1 hb0 hb1.le).1)

theorem single_nonneg {i : Fin 2} {t : ℝ} (ht : 0 ≤ t) (j : Fin 2) :
    0 ≤ (Pi.single i t : Fin 2 → ℝ) j := by
  rw [Pi.single_apply]; split_ifs <;> [exact ht; exact le_rfl]

omit ha0 in
theorem loop_safe_one {t : ℝ} (ht : 0 ≤ t)
    (h : r * (1 - b ^ 2) ≤ (1 - b ^ 2 + a * b) * t + a * (b * (1 - r))) :
    (loop r b hr0 hr1 hb0 hb1.le).FirstSafe a b 1 t := by
  intro p pr h0 h1 _ _ hp hpr
  obtain ⟨-, c1⟩ := loop_debt hr0 hr1 hb0 hb1.le
  rw [c1]
  exact loop_debtor_pays hr0 hr1 hb0 hb1 (s := Pi.single 1 t) (single_nonneg ht)
    (by simpa using h) (h0 1) ((h1 1).trans_eq c1) hp hpr

include ha0 ha1 in
theorem loop_of_safe_one {t : ℝ} (ht : 0 ≤ t)
    (h : (loop r b hr0 hr1 hb0 hb1.le).FirstSafe a b 1 t) :
    1 - b ^ 2 ≤ (1 - b ^ 2 + a * b) * (b * (1 - r)) + a * t ∨
      r * (1 - b ^ 2) ≤ (1 - b ^ 2 + a * b) * t + a * (b * (1 - r)) := by
  by_contra hn
  rw [not_or, not_le, not_le] at hn
  obtain ⟨p, pr, h0, h1, h2, h3, h4, h5, -, h6⟩ :=
    loop_both_default hr0 hr1 ha0 ha1 hb0 hb1 (s := Pi.single 1 t) (single_nonneg ht)
      (by simpa using hn.1) (by simpa using hn.2)
  exact h6.ne ((h p pr h0 h1 h2 h3 h4 h5).trans (loop_debt hr0 hr1 hb0 hb1.le).2)

include ha1 in
/-- If bank 0 is safe on its own, its payment rescues bank 1 as well. -/
theorem loop_of_safe_zero {t : ℝ} (ht : 0 ≤ t)
    (h : (loop r b hr0 hr1 hb0 hb1.le).FirstSafe a b 0 t) :
    (loop r b hr0 hr1 hb0 hb1.le).IsClearingFS a b (Pi.single 0 t) := by
  intro p pr hp0 hp1 h2 h3 hp hpr
  obtain ⟨c0, c1⟩ := loop_debt hr0 hr1 hb0 hb1.le
  have h0 : p 0 = 1 := (h p pr hp0 hp1 h2 h3 hp hpr).trans c0
  have hr : p 1 ≤ r := (hp1 1).trans_eq c1
  refine loop_all_pay hr0 hr1 ha1 hb0 hb1 (single_nonneg ht) h0 ?_ hp hpr
  rcases (loop_fixed hr0 hr1 hb0 hb1.le (hp0 1) hr hp hpr).2 with h | ⟨h, -⟩
  · exact h
  · linarith [single_nonneg ht (i := (0 : Fin 2)) 1]

end LoopCosts

/-! ### The triage penalty -/

/-- The rate at which an injection into one defaulting bank replaces an injection into the other,
when two defaulting banks owe each other everything. -/
noncomputable def kappa (a b : ℝ) : ℝ := a / (1 - b * (b - a))

theorem kappa_spec (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    0 < 1 - b ^ 2 + a * b ∧ kappa a b * (1 - b ^ 2 + a * b) = a ∧ 0 ≤ kappa a b ∧
      kappa a b ≤ 1 := by
  have hD : 0 < 1 - b ^ 2 + a * b := by nlinarith [mul_nonneg ha0 hb0]
  have he : kappa a b = a / (1 - b ^ 2 + a * b) := by unfold kappa; congr 1; ring
  rw [he]
  refine ⟨hD, div_mul_cancel₀ _ hD.ne', div_nonneg ha0 hD.le, (div_le_one hD).2 ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right ha1 (sub_nonneg.2 hb1.le)]

theorem le_iff_of_sub_eq {M x y z w : ℝ} (hM : 0 < M) (h : y - x = M * (w - z)) :
    x ≤ y ↔ z ≤ w := by
  rw [← sub_nonneg, h, mul_nonneg_iff_of_pos_left hM, sub_nonneg]

theorem kappa_pos_lt_iff (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    0 < kappa a b * (1 - kappa a b) ↔ 0 < a ∧ (a < 1 ∨ 0 < b) := by
  obtain ⟨hD, hk, hk0, hk1⟩ := kappa_spec ha0 ha1 hb0 hb1
  constructor
  · intro h
    have hk0' : 0 < kappa a b := by
      refine lt_of_le_of_ne hk0 fun e => ?_
      rw [← e, zero_mul] at h; exact h.false
    refine ⟨by rw [← hk]; exact mul_pos hk0' hD, ?_⟩
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have e1 : a = 1 := le_antisymm ha1 hn.1
    have e2 : b = 0 := le_antisymm hn.2 hb0
    rw [e1, e2] at h
    norm_num [kappa] at h
  · rintro ⟨ha, hab⟩
    have hk0' : 0 < kappa a b := by
      refine lt_of_le_of_ne hk0 fun e => ?_
      rw [← e, zero_mul] at hk; exact ha.ne hk
    refine mul_pos hk0' (sub_pos.2 (lt_of_mul_lt_mul_right ?_ hD.le))
    rw [hk, one_mul]
    have : 0 < (1 - b) * (1 + b - a) :=
      mul_pos (sub_pos.2 hb1) (by rcases hab with h | h <;> linarith)
    linarith

/-- Order-independent triage penalty. When bank 1 owes `kappa a b` to bank 0, both sequential
orders cost `1 - b`, while a joint rescue costs `(1 - b) * (1 - κ + κ ^ 2)`. The joint rescue
gives bank 0 its fire-sale loss and lets a small injection into bank 1 start the recovery. The
two orders are exactly as bad, and strictly worse than the joint rescue unless `a = 0` or
`(a, b) = (1, 0)`. -/
theorem firesale_order_independent_triage_penalty (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    ∃ G : FireSaleNetwork 2 1,
      (G.L = ![![0, 1], ![kappa a b, 0]] ∧ G.e = 0 ∧ G.d = 0 ∧ G.q = ![![1 - kappa a b], ![0]] ∧
        G.gamma = (fun _ => 1 - b) ∧
        ∀ x, 0 ≤ x → G.price 0 x = max b (1 - (1 - b) / (1 - kappa a b) * x)) ∧
      G.bailoutCostFS a b = (1 - b) * (1 - kappa a b + kappa a b ^ 2) ∧
      G.B_seq a b 0 = 1 - b ∧ G.B_seq a b 1 = 1 - b ∧
      G.B_seq_opt a b = (1 + kappa a b * (1 - kappa a b) / (1 - kappa a b + kappa a b ^ 2)) *
        G.bailoutCostFS a b ∧
      (G.bailoutCostFS a b < G.B_seq_opt a b ↔ 0 < a ∧ (a < 1 ∨ 0 < b)) := by
  obtain ⟨hD, hk, hk0, hk1⟩ := kappa_spec ha0 ha1 hb0 hb1
  have hiff := kappa_pos_lt_iff ha0 ha1 hb0 hb1
  set κ := kappa a b
  have hb := sub_pos.2 hb1
  have hκ := sub_nonneg.2 hk1
  have h1 := mul_nonneg hb.le hk0
  have h2 := mul_nonneg hb.le hκ
  have h3 := mul_nonneg h1 hκ
  have h4 := mul_nonneg h1 hk0
  let G := loop κ b hk0 hk1 hb0 hb1.le
  -- The two tests after a joint default, divided by `1 - b ^ 2 + a * b`.
  have t0 : ∀ x y : ℝ, 1 - b ^ 2 ≤ (1 - b ^ 2 + a * b) * (b * (1 - κ) + x) + a * y ↔
      1 - b ≤ x + κ * y := by
    exact fun x y => le_iff_of_sub_eq hD (by linear_combination -(b + y) * hk)
  have t1 : ∀ x y : ℝ, κ * (1 - b ^ 2) ≤ (1 - b ^ 2 + a * b) * y + a * (b * (1 - κ) + x) ↔
      κ * (1 - b) ≤ y + κ * x := by
    exact fun x y => le_iff_of_sub_eq hD (by linear_combination -(b + x) * hk)
  have hclear : ∀ s : Fin 2 → ℝ, (∀ i, 0 ≤ s i) → G.IsClearingFS a b s →
      (1 - b) * (1 - κ) ≤ s 0 ∧ (1 - b ≤ s 0 + κ * s 1 ∨ κ * (1 - b) ≤ s 1 + κ * s 0) := by
    intro s hs hc
    have h := loop_clears_or hk0 hk1 ha0 ha1 hb0 hb1 hs hc
    rw [t0, t1] at h
    exact ⟨loop_loss_le hk0 hk1 ha0 ha1 hb0 hb1 hs hc, h⟩
  have hclears : ∀ s : Fin 2 → ℝ, (∀ i, 0 ≤ s i) → (1 - b) * (1 - κ) ≤ s 0 →
      (1 - b ≤ s 0 + κ * s 1 ∨ κ * (1 - b) ≤ s 1 + κ * s 0) → G.IsClearingFS a b s := by
    intro s hs hs0 h
    rw [← t0, ← t1] at h
    exact loop_clears hk0 hk1 ha1 hb0 hb1 hs hs0 h
  have hsim : IsLeast (G.clearingCostsFS a b) ((1 - b) * (1 - κ + κ ^ 2)) := by
    constructor
    · have hs : ∀ i, 0 ≤ (![(1 - b) * (1 - κ), (1 - b) * κ * κ] : Fin 2 → ℝ) i :=
        Fin.forall_fin_two.2 ⟨h2, h4⟩
      refine ⟨_, hs, hclears _ hs le_rfl (Or.inr ?_), ?_⟩
      · change _ ≤ (1 - b) * κ * κ + κ * ((1 - b) * (1 - κ))
        linarith
      · rw [Fin.sum_univ_two]
        change (1 - b) * (1 - κ) + (1 - b) * κ * κ = _
        ring
    · rintro _ ⟨s, hs, hc, rfl⟩
      rw [Fin.sum_univ_two]
      obtain ⟨h, h' | h'⟩ := hclear s hs hc
      · linarith [mul_nonneg hκ (hs 1)]
      · linarith [mul_le_mul_of_nonneg_left h hκ]
  have hseq0 : IsLeast (G.sequentialCosts a b 0) (1 - b) := by
    constructor
    · have hs := single_nonneg hb.le (i := 0)
      have hc : G.IsClearingFS a b (Pi.single 0 (1 - b)) := hclears _ hs
        (by rw [Pi.single_eq_same]; linarith) (Or.inl (by simp))
      exact ⟨_, hs, by rw [Pi.single_eq_same]; exact firstSafe_of_clears G hc, hc, by simp⟩
    · rintro _ ⟨s, hs, hf, -, rfl⟩
      rw [Fin.sum_univ_two]
      obtain ⟨h, h'⟩ := hclear _ (single_nonneg (hs 0))
        (loop_of_safe_zero hk0 hk1 ha1 hb0 hb1 (hs 0) hf)
      have e : (Pi.single 0 (s 0) : Fin 2 → ℝ) 1 = 0 := rfl
      rw [Pi.single_eq_same, e] at h'
      rw [Pi.single_eq_same] at h
      rcases h' with h' | h'
      · linarith [hs 1]
      · rcases hk0.eq_or_lt with h0 | h0
        · rw [← h0] at h
          linarith [hs 1]
        · linarith [hs 1, le_of_mul_le_mul_left (h'.trans_eq (zero_add _)) h0]
  have hseq1 : IsLeast (G.sequentialCosts a b 1) (1 - b) := by
    constructor
    · have hs : ∀ i, 0 ≤ (![(1 - b) * (1 - κ), (1 - b) * κ] : Fin 2 → ℝ) i :=
        Fin.forall_fin_two.2 ⟨h2, h1⟩
      refine ⟨_, hs, loop_safe_one hk0 hk1 hb0 hb1 h1 ?_, hclears _ hs le_rfl (Or.inr ?_), ?_⟩
      · have := (t1 0 ((1 - b) * κ)).2 (by linarith)
        rwa [add_zero] at this
      · change _ ≤ (1 - b) * κ + κ * ((1 - b) * (1 - κ))
        linarith
      · rw [Fin.sum_univ_two]
        change (1 - b) * (1 - κ) + (1 - b) * κ = _
        ring
    · rintro _ ⟨s, hs, hf, hc, rfl⟩
      rw [Fin.sum_univ_two]
      have h := loop_of_safe_one hk0 hk1 ha0 ha1 hb0 hb1 (hs 1) hf
      have e0 := t0 0 (s 1)
      have e1 := t1 0 (s 1)
      rw [add_zero] at e0 e1
      rw [e0, e1] at h
      have h' := (hclear s hs hc).1
      rcases h with h | h
      · linarith [mul_nonneg hκ (hs 1), hs 0]
      · linarith
  have hS : G.bailoutCostFS a b = (1 - b) * (1 - κ + κ ^ 2) := hsim.csInf_eq
  have h01 : G.B_seq a b 0 = 1 - b := hseq0.csInf_eq
  have h10 : G.B_seq a b 1 = 1 - b := hseq1.csInf_eq
  have hopt : G.B_seq_opt a b = 1 - b := by rw [B_seq_opt, h01, h10, min_self]
  refine ⟨G, ⟨rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩, hS, h01, h10, ?_, ?_⟩
  · change max b (1 - (1 - b) / (1 - κ) * max x 0) = _
    rw [max_eq_left hx]
  · have hpos : 0 < 1 - κ + κ ^ 2 := by nlinarith [sq_nonneg (κ - 1 / 2)]
    rw [hopt, hS]
    field_simp
    ring
  · rw [hopt, hS, ← hiff]
    constructor
    · intro h
      exact pos_of_mul_pos_right (by linarith : 0 < (1 - b) * (κ * (1 - κ))) hb.le
    · intro h
      linarith [mul_pos hb h]

/-- The case of half recovery: `3 / 8` jointly, and `1 / 2` in either order. -/
theorem firesale_triage_penalty_half :
    ∃ G : FireSaleNetwork 2 1, G.bailoutCostFS (1 / 2) (1 / 2) = 3 / 8 ∧
      G.B_seq (1 / 2) (1 / 2) 0 = 1 / 2 ∧ G.B_seq (1 / 2) (1 / 2) 1 = 1 / 2 ∧
      G.B_seq_opt (1 / 2) (1 / 2) = 4 / 3 * G.bailoutCostFS (1 / 2) (1 / 2) := by
  obtain ⟨G, -, h, h0, h1, h2, -⟩ := firesale_order_independent_triage_penalty (a := 1 / 2)
    (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk : kappa (1 / 2) (1 / 2) = 1 / 2 := by norm_num [kappa]
  rw [hk] at h h2
  exact ⟨G, by rw [h]; norm_num, by rw [h0]; norm_num, by rw [h1]; norm_num, by
    rw [h2]; norm_num⟩

/-- The penalty can depend on the order. When bank 1 owes `r = a / (1 - b ^ 2 + a)` to bank 0,
funding bank 0 alone is optimal. That is also a sequential rescue starting with bank 0, so it
has no penalty. Starting with bank 1 costs the factor `1 + kappa a b`. -/
theorem firesale_one_order_triage_penalty (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    ∃ G : FireSaleNetwork 2 1,
      (G.L = ![![0, 1], ![a / (1 - b ^ 2 + a), 0]] ∧ G.e = 0 ∧ G.d = 0 ∧
        G.q = ![![1 - a / (1 - b ^ 2 + a)], ![0]] ∧ G.gamma = (fun _ => 1 - b) ∧
        ∀ x, 0 ≤ x →
          G.price 0 x = max b (1 - (1 - b) / (1 - a / (1 - b ^ 2 + a)) * x)) ∧
      G.bailoutCostFS a b = (1 - b) * (1 - b ^ 2) / (1 - b ^ 2 + a) ∧
      G.B_seq a b 0 = G.bailoutCostFS a b ∧
      G.B_seq a b 1 = (1 + kappa a b) * G.bailoutCostFS a b ∧
      G.B_seq_opt a b = G.bailoutCostFS a b := by
  obtain ⟨hD, hk, hk0, hk1⟩ := kappa_spec ha0 ha1 hb0 hb1
  have hb := sub_pos.2 hb1
  have hE : 0 < 1 - b ^ 2 := by nlinarith
  have hF : 0 < 1 - b ^ 2 + a := by linarith
  set r := a / (1 - b ^ 2 + a) with hrdef
  have hr : r * (1 - b ^ 2 + a) = a := div_mul_cancel₀ _ hF.ne'
  have hr0 : 0 ≤ r := div_nonneg ha0 hF.le
  have hr1 : r ≤ 1 := (div_le_one hF).2 (by linarith)
  set κ := kappa a b
  let G := loop r b hr0 hr1 hb0 hb1.le
  have hR : 0 ≤ (1 - b) * (1 - r) := mul_nonneg hb.le (sub_nonneg.2 hr1)
  have hc0 : G.IsClearingFS a b (Pi.single 0 ((1 - b) * (1 - r))) :=
    loop_clears hr0 hr1 ha1 hb0 hb1 (single_nonneg hR) (by simp) (Or.inr (by
      simp only [Pi.single_eq_same, show (Pi.single 0 ((1 - b) * (1 - r)) : Fin 2 → ℝ) 1 = 0
        from rfl]
      linarith))
  have hlow : ∀ s : Fin 2 → ℝ, (∀ i, 0 ≤ s i) → G.IsClearingFS a b s →
      (1 - b) * (1 - r) ≤ s 0 := fun s hs hc => loop_loss_le hr0 hr1 ha0 ha1 hb0 hb1 hs hc
  have hsim : IsLeast (G.clearingCostsFS a b) ((1 - b) * (1 - r)) := by
    refine ⟨⟨_, single_nonneg hR, hc0, by simp⟩, ?_⟩
    rintro _ ⟨s, hs, hc, rfl⟩
    rw [Fin.sum_univ_two]
    linarith [hlow s hs hc, hs 1]
  have hseq0 : IsLeast (G.sequentialCosts a b 0) ((1 - b) * (1 - r)) := by
    refine ⟨⟨_, single_nonneg hR, by rw [Pi.single_eq_same]; exact firstSafe_of_clears G hc0,
      hc0, by simp⟩, ?_⟩
    rintro _ ⟨s, hs, -, hc, rfl⟩
    rw [Fin.sum_univ_two]
    linarith [hlow s hs hc, hs 1]
  have hκR : 0 ≤ κ * ((1 - b) * (1 - r)) := mul_nonneg hk0 hR
  -- Bank 1 pays after a joint default iff it receives `κ * ((1 - b) * (1 - r))`.
  have t1 : ∀ y : ℝ, r * (1 - b ^ 2) ≤ (1 - b ^ 2 + a * b) * y + a * (b * (1 - r)) ↔
      κ * ((1 - b) * (1 - r)) ≤ y := by
    exact fun y => le_iff_of_sub_eq hD (by linear_combination (1 - b) * (1 - r) * hk - hr)
  have hseq1 : IsLeast (G.sequentialCosts a b 1) ((1 + κ) * ((1 - b) * (1 - r))) := by
    constructor
    · have hs : ∀ i, 0 ≤ (![(1 - b) * (1 - r), κ * ((1 - b) * (1 - r))] : Fin 2 → ℝ) i :=
        Fin.forall_fin_two.2 ⟨hR, hκR⟩
      refine ⟨_, hs, loop_safe_one hr0 hr1 hb0 hb1 hκR ((t1 _).2 le_rfl),
        loop_clears hr0 hr1 ha1 hb0 hb1 hs le_rfl (Or.inr ?_), ?_⟩
      · change _ ≤ (1 - b ^ 2 + a * b) * (κ * ((1 - b) * (1 - r))) +
          a * (b * (1 - r) + (1 - b) * (1 - r))
        linarith [(t1 _).2 (le_refl (κ * ((1 - b) * (1 - r)))), mul_nonneg ha0 hR]
      · rw [Fin.sum_univ_two]
        change (1 - b) * (1 - r) + κ * ((1 - b) * (1 - r)) = _
        ring
    · rintro _ ⟨s, hs, hf, hc, rfl⟩
      rw [Fin.sum_univ_two]
      have h : κ * ((1 - b) * (1 - r)) ≤ s 1 := by
        rcases loop_of_safe_one hr0 hr1 ha0 ha1 hb0 hb1 (hs 1) hf with h | h
        · refine (t1 _).1 ?_
          have e : 0 ≤ (1 - b) * (1 + b - a) := mul_nonneg hb.le (by linarith)
          linarith [mul_nonneg e (hs 1), mul_nonneg (mul_nonneg hb.le (sub_nonneg.2 hr1)) hD.le]
        · exact (t1 _).1 h
      linarith [hlow s hs hc]
  have hB : (1 - b) * (1 - r) = (1 - b) * (1 - b ^ 2) / (1 - b ^ 2 + a) := by
    rw [hrdef]; field_simp; ring
  have hS : G.bailoutCostFS a b = (1 - b) * (1 - r) := hsim.csInf_eq
  have h01 : G.B_seq a b 0 = (1 - b) * (1 - r) := hseq0.csInf_eq
  have h10 : G.B_seq a b 1 = (1 + κ) * ((1 - b) * (1 - r)) := hseq1.csInf_eq
  refine ⟨G, ⟨rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩, hS.trans hB, h01.trans hS.symm,
    by rw [h10, hS], ?_⟩
  · change max b (1 - (1 - b) / (1 - r) * max x 0) = _
    rw [max_eq_left hx]
  · rw [B_seq_opt, h01, h10, hS]
    exact min_eq_left (by linarith)

end FireSaleNetwork

end RogersVeraart
