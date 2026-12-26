module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Set.Defs
public import MOTComonotone

/-!
# Comonotonicity gaps in multi-asset martingale optimal transport: Solution

Author: James Kurz.

The 12 statements of `PalomarChallenge.lean`, proved by forwarding to the library
`MOTComonotone` in term mode.  The definitions are the ones of the challenge, repeated verbatim.
-/

@[expose] public section

namespace PalomarMOTComonotone

/-! ### Laws -/

/-- The integral of `f` against the finitely supported measure `π`. -/
noncomputable def E {α : Type*} (π : α →₀ ℝ) (f : α → ℝ) : ℝ := π.sum fun a p => p * f a

/-- A probability law on `ℝ` with finite support in `[0, 1]`. -/
structure IsUnitLaw (P : ℝ →₀ ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ P x
  total : E P (fun _ => 1) = 1
  unit : ∀ x ∈ P.support, x ∈ Set.Icc (0 : ℝ) 1

/-- A measure on paths `(X, Y)` of `d` assets at two dates. -/
abbrev PathLaw (d : ℕ) := ((Fin d → ℝ) × (Fin d → ℝ)) →₀ ℝ

/-- `π` is a finitely supported martingale law on `ℝᵈ × ℝᵈ` with `X i ∼ μ i` and `Y i ∼ ν i`.  The
last field is `E[Y | X] = X`, written row by row without division. -/
structure IsMartingaleLaw {d : ℕ} (μ ν : Fin d → ℝ →₀ ℝ) (π : PathLaw d) : Prop where
  nonneg : ∀ z, 0 ≤ π z
  total : E π (fun _ => 1) = 1
  initial : ∀ i, π.mapDomain (fun z => z.1 i) = μ i
  terminal : ∀ i, π.mapDomain (fun z => z.2 i) = ν i
  martingale : ∀ (x : Fin d → ℝ) (i : Fin d),
    E π (fun z => if z.1 = x then z.2 i - x i else 0) = 0

/-- The date-one law is comonotone: the support of `X` is a chain for the coordinatewise order. -/
def IsComonotone {d : ℕ} (π : PathLaw d) : Prop :=
  ∀ z ∈ π.support, ∀ z' ∈ π.support, z.1 ≤ z'.1 ∨ z'.1 ≤ z.1

/-! ### Payoffs and optimal values -/

/-- The basket call `(∑ wᵢ yᵢ - K)₊`. -/
noncomputable def basketCall {d : ℕ} (w : Fin d → ℝ) (K : ℝ) (y : Fin d → ℝ) : ℝ :=
  max (∑ i, w i * y i - K) 0

/-- The maximum of two affine payoffs. -/
noncomputable def twoBranch {d : ℕ} (a b : Fin d → ℝ) (c₀ c₁ : ℝ) (y : Fin d → ℝ) : ℝ :=
  max (∑ i, a i * y i + c₀) (∑ i, b i * y i + c₁)

/-- The quadratic payoff `∑_{i<j} yᵢ yⱼ`. -/
noncomputable def pairProducts {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then y i * y j else 0

/-- Expected payoffs of all martingale laws with marginals `μ, ν`. -/
def freeValues {d : ℕ} (c : (Fin d → ℝ) → ℝ) (μ ν : Fin d → ℝ →₀ ℝ) : Set ℝ :=
  {v | ∃ π, IsMartingaleLaw μ ν π ∧ v = E π fun z => c z.2}

/-- Expected payoffs of the martingale laws with marginals `μ, ν` and comonotone date-one law. -/
def comonotoneValues {d : ℕ} (c : (Fin d → ℝ) → ℝ) (μ ν : Fin d → ℝ →₀ ℝ) : Set ℝ :=
  {v | ∃ π, IsMartingaleLaw μ ν π ∧ IsComonotone π ∧ v = E π fun z => c z.2}

/-- The comonotonicity gap of the payoff `c` in the market `(μ, ν)`. -/
noncomputable def gap {d : ℕ} (c : (Fin d → ℝ) → ℝ) (μ ν : Fin d → ℝ →₀ ℝ) : ℝ :=
  sSup (freeValues c μ ν) - sSup (comonotoneValues c μ ν)

/-- Increment variance `τ² = ∫ y² dν - ∫ x² dμ`. -/
noncomputable def tauSq (μ ν : ℝ →₀ ℝ) : ℝ := E ν (fun y => y ^ 2) - E μ fun x => x ^ 2

/-- `S_τ = ∑_{i<j} τᵢ τⱼ`. -/
noncomputable def Stau {d : ℕ} (μ ν : Fin d → ℝ →₀ ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then √(tauSq (μ i) (ν i)) * √(tauSq (μ j) (ν j)) else 0

/-! ### Two explicit three-asset markets -/

/-- Date-one marginals `(δ₀ + δ_½)/2, (δ_½ + δ₁)/2, δ_½`. -/
noncomputable def sharpInit : Fin 3 → ℝ →₀ ℝ :=
  ![Finsupp.single 0 (1/2) + Finsupp.single (1/2) (1/2),
    Finsupp.single (1/2) (1/2) + Finsupp.single 1 (1/2), Finsupp.single (1/2) 1]

/-- Date-two marginals `(3δ₀ + δ₁)/4, (δ₀ + 3δ₁)/4, (δ₀ + 2δ_½ + δ₁)/4`. -/
noncomputable def sharpTerm : Fin 3 → ℝ →₀ ℝ :=
  ![Finsupp.single 0 (3/4) + Finsupp.single 1 (1/4),
    Finsupp.single 0 (1/4) + Finsupp.single 1 (3/4),
    Finsupp.single 0 (1/4) + Finsupp.single (1/2) (1/2) + Finsupp.single 1 (1/4)]

/-- Three fair coins. -/
noncomputable def coins : Fin 3 → ℝ →₀ ℝ :=
  fun _ => Finsupp.single 0 (1/2) + Finsupp.single 1 (1/2)

/-! ### Translation to the library definitions -/

theorem toLib {d : ℕ} {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsMartingaleLaw μ ν π) :
    MOTComonotone.IsRealMartingaleLaw μ ν π :=
  ⟨h.nonneg, h.total, h.initial, h.terminal, h.martingale⟩

theorem ofLib {d : ℕ} {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d}
    (h : MOTComonotone.IsRealMartingaleLaw μ ν π) : IsMartingaleLaw μ ν π :=
  ⟨h.nonneg, h.total, h.initial, h.terminal, h.martingale⟩

theorem isUnitLaw_iff (P : ℝ →₀ ℝ) : IsUnitLaw P ↔ MOTComonotone.IsUnitLaw P :=
  ⟨fun h => ⟨h.nonneg, h.total, h.unit⟩, fun h => ⟨h.nonneg, h.total, h.unit⟩⟩

theorem freeValues_eq {d : ℕ} (c : (Fin d → ℝ) → ℝ) (μ ν : Fin d → ℝ →₀ ℝ) :
    MOTComonotone.freeValues c μ ν = freeValues c μ ν :=
  Set.ext fun _ => ⟨fun ⟨π, h, e⟩ => ⟨π, ofLib h, e⟩, fun ⟨π, h, e⟩ => ⟨π, toLib h, e⟩⟩

theorem comonotoneValues_eq {d : ℕ} (c : (Fin d → ℝ) → ℝ) (μ ν : Fin d → ℝ →₀ ℝ) :
    MOTComonotone.comonotoneValues c μ ν = comonotoneValues c μ ν :=
  Set.ext fun _ => ⟨fun ⟨π, h, e⟩ => ⟨π, ofLib h, e⟩, fun ⟨π, h, e⟩ => ⟨π, toLib h, e⟩⟩

theorem gap_eq {d : ℕ} (c : (Fin d → ℝ) → ℝ) (μ ν : Fin d → ℝ →₀ ℝ) :
    MOTComonotone.gap c μ ν = gap c μ ν :=
  congrArg₂ (fun A B => sSup A - sSup B) (freeValues_eq c μ ν) (comonotoneValues_eq c μ ν)

theorem optima {d : ℕ} {c : (Fin d → ℝ) → ℝ} {μ ν : Fin d → ℝ →₀ ℝ} {V W : ℝ}
    (h : IsGreatest (MOTComonotone.freeValues c μ ν) V ∧
      IsGreatest (MOTComonotone.comonotoneValues c μ ν) W) :
    IsGreatest (freeValues c μ ν) V ∧ IsGreatest (comonotoneValues c μ ν) W :=
  ⟨Eq.subst (motive := fun S => IsGreatest S V) (freeValues_eq c μ ν) h.1,
    Eq.subst (motive := fun S => IsGreatest S W) (comonotoneValues_eq c μ ν) h.2⟩

theorem unitGaps_eq :
    {g | ∃ μ ν : Fin 3 → ℝ →₀ ℝ, (∀ i, MOTComonotone.IsUnitLaw (μ i)) ∧
      (∀ i, MOTComonotone.IsUnitLaw (ν i)) ∧ (∃ π, MOTComonotone.IsRealMartingaleLaw μ ν π) ∧
      g = MOTComonotone.gap MOTComonotone.payoffD μ ν} =
    {g | ∃ μ ν : Fin 3 → ℝ →₀ ℝ, (∀ i, IsUnitLaw (μ i)) ∧ (∀ i, IsUnitLaw (ν i)) ∧
      (∃ π, IsMartingaleLaw μ ν π) ∧ g = gap pairProducts μ ν} :=
  Set.ext fun _ => ⟨
    fun ⟨μ, ν, hμ, hν, ⟨π, h⟩, e⟩ => ⟨μ, ν, fun i => (isUnitLaw_iff _).mpr (hμ i),
      fun i => (isUnitLaw_iff _).mpr (hν i), ⟨π, ofLib h⟩, e.trans (gap_eq pairProducts μ ν)⟩,
    fun ⟨μ, ν, hμ, hν, ⟨π, h⟩, e⟩ => ⟨μ, ν, fun i => (isUnitLaw_iff _).mp (hμ i),
      fun i => (isUnitLaw_iff _).mp (hν i), ⟨π, toLib h⟩,
      e.trans (gap_eq pairProducts μ ν).symm⟩⟩

theorem gapRatios_eq (d : ℕ) :
    {r | ∃ μ ν : Fin d → ℝ →₀ ℝ, (∃ π, MOTComonotone.IsRealMartingaleLaw μ ν π) ∧
      0 < MOTComonotone.Stau μ ν ∧
      r = MOTComonotone.gap MOTComonotone.payoffD μ ν / MOTComonotone.Stau μ ν} =
    {r | ∃ μ ν : Fin d → ℝ →₀ ℝ, (∃ π, IsMartingaleLaw μ ν π) ∧ 0 < Stau μ ν ∧
      r = gap pairProducts μ ν / Stau μ ν} :=
  Set.ext fun _ => ⟨
    fun ⟨μ, ν, ⟨π, h⟩, hS, e⟩ => ⟨μ, ν, ⟨π, ofLib h⟩, hS,
      e.trans (congrArg (· / Stau μ ν) (gap_eq pairProducts μ ν))⟩,
    fun ⟨μ, ν, ⟨π, h⟩, hS, e⟩ => ⟨μ, ν, ⟨π, toLib h⟩, hS,
      e.trans (congrArg (· / Stau μ ν) (gap_eq pairProducts μ ν).symm)⟩⟩

/-! ### Payoffs with one kink: no gap, in any dimension -/

/-- **Basket calls.** Let `w ≥ 0`.  For any number `d` of assets, every strike and all finitely
supported marginals on `ℝ`, every martingale law is dominated, for `(∑ wᵢ yᵢ - K)₊`, by a martingale
law with the same `2d` marginals and a comonotone date-one law. -/
theorem basket_call_exact_comonotone {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (K : ℝ)
    {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsMartingaleLaw μ ν π) :
    ∃ π', IsMartingaleLaw μ ν π' ∧ IsComonotone π' ∧
      E π (fun z => basketCall w K z.2) ≤ E π' fun z => basketCall w K z.2 :=
  let ⟨π', h', hc, hv⟩ := MOTComonotone.basket_call_exact_comonotone hw K (toLib h)
  ⟨π', ofLib h', hc, hv⟩

/-- **Two branches.** The same for `max (∑ aᵢ yᵢ + c₀) (∑ bᵢ yᵢ + c₁)` whenever `a ≤ b`. -/
theorem two_branch_exact_comonotone {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (c₀ c₁ : ℝ)
    {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsMartingaleLaw μ ν π) :
    ∃ π', IsMartingaleLaw μ ν π' ∧ IsComonotone π' ∧
      E π (fun z => twoBranch a b c₀ c₁ z.2) ≤ E π' fun z => twoBranch a b c₀ c₁ z.2 :=
  let ⟨π', h', hc, hv⟩ := MOTComonotone.two_branch_exact_comonotone hab c₀ c₁ (toLib h)
  ⟨π', ofLib h', hc, hv⟩

/-- **Separable terms are free.** The same for a basket call plus any payoff `∑ fᵢ(yᵢ) + c₀`. -/
theorem basket_call_separable_exact_comonotone {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (K : ℝ) (f : Fin d → ℝ → ℝ) (c₀ : ℝ) {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d}
    (h : IsMartingaleLaw μ ν π) :
    ∃ π', IsMartingaleLaw μ ν π' ∧ IsComonotone π' ∧
      E π (fun z => basketCall w K z.2 + (∑ i, f i (z.2 i) + c₀)) ≤
        E π' fun z => basketCall w K z.2 + (∑ i, f i (z.2 i) + c₀) :=
  let ⟨π', h', hc, hv⟩ :=
    MOTComonotone.basket_call_separable_exact_comonotone hw K f c₀ (toLib h)
  ⟨π', ofLib h', hc, hv⟩

/-- In every feasible market both optimal two-branch values are attained, and they are equal. -/
theorem two_branch_optimum {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (c₀ c₁ : ℝ)
    {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d} (h : IsMartingaleLaw μ ν π) :
    ∃ V, IsGreatest (freeValues (twoBranch a b c₀ c₁) μ ν) V ∧
      IsGreatest (comonotoneValues (twoBranch a b c₀ c₁) μ ν) V :=
  let ⟨V, hV⟩ := MOTComonotone.two_branch_optimum hab c₀ c₁ (toLib h)
  ⟨V, optima hV⟩

/-- The comonotonicity gap of a basket call with nonnegative weights is `0` in every market. -/
theorem basket_call_gap_eq_zero {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (K : ℝ)
    (μ ν : Fin d → ℝ →₀ ℝ) : gap (basketCall w K) μ ν = 0 :=
  (gap_eq _ μ ν).symm.trans (MOTComonotone.basket_call_gap_eq_zero hw K μ ν)

/-! ### Two kinks or a negative weight: a positive gap -/

/-- **Two kinks.** For `(y₁ + y₂ + y₃ - 1)₊ + (y₁ + y₂ + y₃ - 2)₊` on the sharp market the
unrestricted optimum is `1` and the comonotone date-one optimum is `7/8`. -/
theorem two_kink_gap :
    IsGreatest (freeValues (fun y => basketCall (fun _ => 1) 1 y + basketCall (fun _ => 1) 2 y)
        sharpInit sharpTerm) 1 ∧
      IsGreatest (comonotoneValues
        (fun y => basketCall (fun _ => 1) 1 y + basketCall (fun _ => 1) 2 y)
        sharpInit sharpTerm) (7 / 8) :=
  optima MOTComonotone.two_kink_gap

/-- **A negative weight.** For the spread call `(y₁ + y₂ - y₃ - 1)₊` and three fair coins the
unrestricted optimum is `1/2` and the comonotone date-one optimum is `0`. -/
theorem spread_call_gap :
    IsGreatest (freeValues (basketCall ![1, 1, -1] 1) coins coins) (1 / 2) ∧
      IsGreatest (comonotoneValues (basketCall ![1, 1, -1] 1) coins coins) 0 :=
  optima MOTComonotone.spread_call_gap

/-! ### The quadratic payoff -/

/-- **Two assets.** For `y₁ y₂` there is no gap. -/
theorem two_asset_exact_comonotone {μ ν : Fin 2 → ℝ →₀ ℝ} {π : PathLaw 2}
    (h : IsMartingaleLaw μ ν π) :
    ∃ π', IsMartingaleLaw μ ν π' ∧ IsComonotone π' ∧
      E π (fun z => z.2 0 * z.2 1) ≤ E π' fun z => z.2 0 * z.2 1 :=
  let ⟨π', h', hc, hv⟩ := MOTComonotone.two_asset_reduction_real (toLib h)
  ⟨π', ofLib h', hc, hv⟩

/-- On the sharp market the quadratic payoff has optima `1` and `7/8`. -/
theorem quadratic_gap :
    IsGreatest (freeValues pairProducts sharpInit sharpTerm) 1 ∧
      IsGreatest (comonotoneValues pairProducts sharpInit sharpTerm) (7 / 8) :=
  optima MOTComonotone.quadratic_gap

/-- **Three assets.** Over all feasible markets with marginals on `[0, 1]`, the largest gap of
`y₁y₂ + y₁y₃ + y₂y₃` is exactly `1/8`. -/
theorem three_asset_sharp_gap :
    IsGreatest {g | ∃ μ ν : Fin 3 → ℝ →₀ ℝ, (∀ i, IsUnitLaw (μ i)) ∧ (∀ i, IsUnitLaw (ν i)) ∧
      (∃ π, IsMartingaleLaw μ ν π) ∧ g = gap pairProducts μ ν} (1 / 8) :=
  Eq.subst (motive := fun S => IsGreatest S (1 / 8)) unitGaps_eq
    MOTComonotone.three_asset_sharp_gap

/-- **Volatility bound.** For `d ≥ 2` assets on `ℝ` the gap of `∑_{i<j} yᵢ yⱼ` lies between `0` and
`(d-2)/(d-1) S_τ`. -/
theorem volatility_gap_bound {d : ℕ} (hd : 2 ≤ d) {μ ν : Fin d → ℝ →₀ ℝ} {π : PathLaw d}
    (h : IsMartingaleLaw μ ν π) :
    0 ≤ gap pairProducts μ ν ∧ gap pairProducts μ ν ≤ ((d : ℝ) - 2) / (d - 1) * Stau μ ν :=
  Eq.subst (motive := fun g => 0 ≤ g ∧ g ≤ ((d : ℝ) - 2) / (d - 1) * Stau μ ν)
    (gap_eq pairProducts μ ν) (MOTComonotone.volatility_gap_bound hd (toLib h))

/-- **Sharp constant.** `(d-2)/(d-1)` is the supremum of the gap divided by `S_τ`. -/
theorem volatility_gap_sharp {d : ℕ} (hd : 2 ≤ d) :
    IsLUB {r | ∃ μ ν : Fin d → ℝ →₀ ℝ, (∃ π, IsMartingaleLaw μ ν π) ∧ 0 < Stau μ ν ∧
      r = gap pairProducts μ ν / Stau μ ν} (((d : ℝ) - 2) / (d - 1)) :=
  Eq.subst (motive := fun S => IsLUB S (((d : ℝ) - 2) / (d - 1))) (gapRatios_eq d)
    (MOTComonotone.volatility_gap_sharp hd)

end PalomarMOTComonotone
