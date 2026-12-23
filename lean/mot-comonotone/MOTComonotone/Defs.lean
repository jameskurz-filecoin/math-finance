module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic

/-!
# Finite-support laws, martingale laws, and comonotone date-one laws

A finitely supported (signed) measure on a type `α` is a finitely supported function `α →₀ ℝ`;
`E π f` is the integral of `f`.  Probability laws are the nonnegative ones of total mass one.
-/

@[expose] public section

namespace MOTComonotone

open Finset

noncomputable section

/-- Integral of `f` against the finitely supported measure `π`. -/
def E {α : Type*} (π : α →₀ ℝ) (f : α → ℝ) : ℝ := π.sum fun a p => p * f a

/-- A finitely supported probability law on `ℝ`, supported in `[0, 1]`. -/
structure IsUnitLaw (P : ℝ →₀ ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ P x
  total : E P (fun _ => 1) = 1
  unit : ∀ x ∈ P.support, x ∈ Set.Icc (0 : ℝ) 1

/-- Mean of a scalar law. -/
def mean (P : ℝ →₀ ℝ) : ℝ := E P fun x => x

/-- A law of the path `(X, Y)` of `n` assets at two dates. -/
abbrev PathLaw (n : ℕ) := ((Fin n → ℝ) × (Fin n → ℝ)) →₀ ℝ

/-- `π` is a finitely supported martingale law of `n` assets with values in `[0, 1]`, with scalar
date-one marginals `μ i` and date-two marginals `ν i`.  The last field is `E[Y | X] = X`, written
without dividing by the mass of the row `X = x`; see `IsMartingaleLaw.condMean`. -/
structure IsMartingaleLaw {n : ℕ} (μ ν : Fin n → ℝ →₀ ℝ) (π : PathLaw n) : Prop where
  nonneg : ∀ z, 0 ≤ π z
  total : E π (fun _ => 1) = 1
  unit : ∀ z ∈ π.support, ∀ i, z.1 i ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 i ∈ Set.Icc (0 : ℝ) 1
  initial : ∀ i, π.mapDomain (fun z => z.1 i) = μ i
  terminal : ∀ i, π.mapDomain (fun z => z.2 i) = ν i
  martingale : ∀ (x : Fin n → ℝ) (i : Fin n),
    E π (fun z => if z.1 = x then z.2 i - x i else 0) = 0

/-- The support of a law on `ℝⁿ` is a chain for the coordinatewise order. -/
def IsChainLaw {n : ℕ} (ρ : (Fin n → ℝ) →₀ ℝ) : Prop :=
  ∀ x ∈ ρ.support, ∀ y ∈ ρ.support, x ≤ y ∨ y ≤ x

/-- The date-one law is comonotone: the support of `X` is a coordinatewise chain. -/
def IsComonotone {n : ℕ} (π : PathLaw n) : Prop :=
  ∀ z ∈ π.support, ∀ z' ∈ π.support, z.1 ≤ z'.1 ∨ z'.1 ≤ z.1

/-- The three-asset payoff `c(y) = y₁y₂ + y₁y₃ + y₂y₃`. -/
def payoff (y : Fin 3 → ℝ) : ℝ := y 0 * y 1 + y 0 * y 2 + y 1 * y 2

/-- Expected product `E[Y₁ Y₂]` of a two-asset law. -/
def pairValue (π : PathLaw 2) : ℝ := E π fun z => z.2 0 * z.2 1

/-- Expected payoff `E[c(Y)]` of a three-asset law. -/
def value (π : PathLaw 3) : ℝ := E π fun z => payoff z.2

/-- Upper tail `P((t, ∞))`. -/
def tail (P : ℝ →₀ ℝ) (t : ℝ) : ℝ := E P fun y => if t < y then 1 else 0

/-- `D` is a discrete layer law for the finite set `S ⊆ [0, 1]`: a probability on thresholds in
`[0, 1)` for which `y = D {t | t < y}` for every `y ∈ S`. -/
structure IsLayer (S : Finset ℝ) (D : ℝ →₀ ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ D x
  total : E D (fun _ => 1) = 1
  layer : ∀ y ∈ S, E D (fun t => if t < y then 1 else 0) = y

/-- Layer-cake moment of two laws relative to a layer law `D`. -/
def layerMoment (D P Q : ℝ →₀ ℝ) : ℝ :=
  E D fun t => E D fun v => min (tail P t) (tail Q v)

/-! ### Calculus of `E` -/

section Expectation

variable {α β : Type*}

theorem E_eq_sum {π : α →₀ ℝ} {s : Finset α} (h : π.support ⊆ s) (f : α → ℝ) :
    E π f = ∑ a ∈ s, π a * f a :=
  Finsupp.sum_of_support_subset _ h _ (by simp)

@[simp] theorem E_zero (f : α → ℝ) : E 0 f = 0 := by simp [E]

@[simp] theorem E_add (π ρ : α →₀ ℝ) (f : α → ℝ) : E (π + ρ) f = E π f + E ρ f := by
  classical
  exact Finsupp.sum_add_index' (by simp) (by intros; ring)

@[simp] theorem E_smul (c : ℝ) (π : α →₀ ℝ) (f : α → ℝ) : E (c • π) f = c * E π f := by
  rw [E, Finsupp.sum_smul_index' (by simp), E, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by simp [mul_assoc]

@[simp] theorem E_neg (π : α →₀ ℝ) (f : α → ℝ) : E (-π) f = -E π f := by
  rw [← neg_one_smul ℝ, E_smul]; ring

@[simp] theorem E_sub (π ρ : α →₀ ℝ) (f : α → ℝ) : E (π - ρ) f = E π f - E ρ f := by
  rw [sub_eq_add_neg, E_add, E_neg]; ring

@[simp] theorem E_single (a : α) (p : ℝ) (f : α → ℝ) : E (Finsupp.single a p) f = p * f a := by
  simp [E]

@[simp] theorem E_mapDomain (g : α → β) (π : α →₀ ℝ) (f : β → ℝ) :
    E (π.mapDomain g) f = E π fun a => f (g a) :=
  Finsupp.sum_mapDomain_index (by simp) (by intros; ring)

theorem E_finset_sum {ι : Type*} (s : Finset ι) (π : ι → α →₀ ℝ) (f : α → ℝ) :
    E (∑ i ∈ s, π i) f = ∑ i ∈ s, E (π i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, E_add, ih]

theorem E_congr {π : α →₀ ℝ} {f g : α → ℝ} (h : ∀ a ∈ π.support, f a = g a) : E π f = E π g :=
  Finsupp.sum_congr fun a ha => by rw [h a ha]

theorem E_mono {π : α →₀ ℝ} (hπ : ∀ a, 0 ≤ π a) {f g : α → ℝ}
    (h : ∀ a ∈ π.support, f a ≤ g a) : E π f ≤ E π g :=
  Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (hπ a)

theorem E_nonneg {π : α →₀ ℝ} (hπ : ∀ a, 0 ≤ π a) {f : α → ℝ}
    (h : ∀ a ∈ π.support, 0 ≤ f a) : 0 ≤ E π f :=
  Finset.sum_nonneg fun a ha => mul_nonneg (hπ a) (h a ha)

theorem E_fadd (π : α →₀ ℝ) (f g : α → ℝ) : E π (fun a => f a + g a) = E π f + E π g := by
  simp [E, Finsupp.sum, mul_add, Finset.sum_add_distrib]

theorem E_fsub (π : α →₀ ℝ) (f g : α → ℝ) : E π (fun a => f a - g a) = E π f - E π g := by
  simp [E, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]

theorem E_fmul (π : α →₀ ℝ) (c : ℝ) (f : α → ℝ) : E π (fun a => c * f a) = c * E π f := by
  simp only [E, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem E_fmul_right (π : α →₀ ℝ) (c : ℝ) (f : α → ℝ) :
    E π (fun a => f a * c) = E π f * c := by
  rw [mul_comm, ← E_fmul]; simp only [mul_comm]

theorem E_const (π : α →₀ ℝ) (c : ℝ) : E π (fun _ => c) = c * E π (fun _ => 1) := by
  rw [← E_fmul]; simp

theorem E_const_of_total {π : α →₀ ℝ} (h : E π (fun _ => 1) = 1) (c : ℝ) :
    E π (fun _ => c) = c := by rw [E_const, h, mul_one]

@[simp] theorem E_zero_fun (π : α →₀ ℝ) : E π (fun _ => 0) = 0 := by simp [E, Finsupp.sum]

theorem E_comm (π : α →₀ ℝ) (ρ : β →₀ ℝ) (f : α → β → ℝ) :
    E π (fun a => E ρ (f a)) = E ρ fun b => E π fun a => f a b := by
  simp only [E, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem E_indicator [DecidableEq α] (π : α →₀ ℝ) (x : α) :
    E π (fun a => if a = x then 1 else 0) = π x := by
  rw [E_eq_sum (Finset.subset_insert x π.support)]
  simp

theorem ext_E {π ρ : α →₀ ℝ} (h : ∀ f, E π f = E ρ f) : π = ρ := by
  classical
  ext x
  rw [← E_indicator π x, ← E_indicator ρ x, h]

/-- A point of the support of a pushforward comes from the support. -/
theorem exists_of_mem_mapDomain {g : α → β} {π : α →₀ ℝ} {b : β}
    (hb : b ∈ (π.mapDomain g).support) : ∃ a ∈ π.support, g a = b := by
  classical
  simpa using Finsupp.mapDomain_support hb

theorem mapDomain_nonneg {g : α → β} {π : α →₀ ℝ} (hπ : ∀ a, 0 ≤ π a) (b : β) :
    0 ≤ π.mapDomain g b := by
  classical
  rw [← E_indicator, E_mapDomain]
  exact E_nonneg hπ fun a _ => by split_ifs <;> norm_num

/-- For a nonnegative measure, the support maps into the support of the pushforward. -/
theorem mem_support_mapDomain {g : α → β} {π : α →₀ ℝ} (hπ : ∀ a, 0 ≤ π a) {a : α}
    (ha : a ∈ π.support) : g a ∈ (π.mapDomain g).support := by
  classical
  have hpos : 0 < π a := lt_of_le_of_ne (hπ a) (Ne.symm (Finsupp.mem_support_iff.mp ha))
  rw [Finsupp.mem_support_iff, ← E_indicator, E_mapDomain]
  have : π a ≤ E π (fun b => if g b = g a then 1 else 0) := by
    rw [← E_indicator π a]
    refine E_mono hπ fun b _ => ?_
    by_cases h : b = a
    · simp [h]
    · simp only [h, ite_false]; split_ifs <;> norm_num
  linarith

theorem pos_of_mem_support {π : α →₀ ℝ} (hπ : ∀ a, 0 ≤ π a) {a : α} (ha : a ∈ π.support) :
    0 < π a :=
  lt_of_le_of_ne (hπ a) (Ne.symm (Finsupp.mem_support_iff.mp ha))

/-- A nonnegative measure of nonzero mass has nonempty support. -/
theorem exists_mem_support {π : α →₀ ℝ} (h : E π (fun _ => 1) ≠ 0) : ∃ a, a ∈ π.support := by
  by_contra hne
  push Not at hne
  have : π = 0 := Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem hne)
  simp [this] at h

end Expectation

/-! ### Basic consequences for martingale laws -/

namespace IsMartingaleLaw

variable {n : ℕ} {μ ν : Fin n → ℝ →₀ ℝ} {π : PathLaw n}

theorem E_initial (h : IsMartingaleLaw μ ν π) (i : Fin n) (f : ℝ → ℝ) :
    E π (fun z => f (z.1 i)) = E (μ i) f := by
  rw [← h.initial i, E_mapDomain]

theorem E_terminal (h : IsMartingaleLaw μ ν π) (i : Fin n) (f : ℝ → ℝ) :
    E π (fun z => f (z.2 i)) = E (ν i) f := by
  rw [← h.terminal i, E_mapDomain]

/-- The martingale property tested against an arbitrary function of `X`. -/
theorem test (h : IsMartingaleLaw μ ν π) (g : (Fin n → ℝ) → ℝ) (i : Fin n) :
    E π (fun z => g z.1 * (z.2 i - z.1 i)) = 0 := by
  classical
  have key : E π (fun z => g z.1 * (z.2 i - z.1 i)) =
      ∑ x ∈ π.support.image Prod.fst,
        g x * E π (fun z => if z.1 = x then z.2 i - x i else 0) := by
    simp only [E, Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.sum_eq_single z.1]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · intro hb; exact absurd (Finset.mem_image_of_mem _ hz) hb
  rw [key]
  exact Finset.sum_eq_zero fun x _ => by rw [h.martingale]; ring

/-- `E[Yᵢ | X = x] = xᵢ` on every row of positive mass. -/
theorem condMean (h : IsMartingaleLaw μ ν π) (x : Fin n → ℝ) (i : Fin n)
    (hx : E π (fun z => if z.1 = x then 1 else 0) ≠ 0) :
    E π (fun z => if z.1 = x then z.2 i else 0) / E π (fun z => if z.1 = x then 1 else 0)
      = x i := by
  have h0 := h.martingale x i
  have h1 : E π (fun z => if z.1 = x then z.2 i - x i else 0) =
      E π (fun z => if z.1 = x then z.2 i else 0)
        - x i * E π (fun z => if z.1 = x then 1 else 0) := by
    rw [← E_fmul, ← E_fsub]
    exact E_congr fun z _ => by split_ifs <;> ring
  rw [div_eq_iff hx]
  linarith

theorem isUnitLaw_initial (h : IsMartingaleLaw μ ν π) (i : Fin n) : IsUnitLaw (μ i) := by
  refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
  · rw [← h.initial i]; exact mapDomain_nonneg h.nonneg x
  · rw [← h.E_initial i, h.total]
  · rw [← h.initial i] at hx
    obtain ⟨z, hz, rfl⟩ := exists_of_mem_mapDomain hx
    exact (h.unit z hz i).1

theorem isUnitLaw_terminal (h : IsMartingaleLaw μ ν π) (i : Fin n) : IsUnitLaw (ν i) := by
  refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
  · rw [← h.terminal i]; exact mapDomain_nonneg h.nonneg x
  · rw [← h.E_terminal i, h.total]
  · rw [← h.terminal i] at hx
    obtain ⟨z, hz, rfl⟩ := exists_of_mem_mapDomain hx
    exact (h.unit z hz i).2

/-- Constructor from the marginals and the tested martingale property. -/
theorem of_test [NeZero n] (hμ : ∀ i, IsUnitLaw (μ i)) (hν : ∀ i, IsUnitLaw (ν i))
    (nonneg : ∀ z, 0 ≤ π z)
    (initial : ∀ i f, E π (fun z => f (z.1 i)) = E (μ i) f)
    (terminal : ∀ i f, E π (fun z => f (z.2 i)) = E (ν i) f)
    (test : ∀ (g : (Fin n → ℝ) → ℝ) i, E π (fun z => g z.1 * (z.2 i - z.1 i)) = 0) :
    IsMartingaleLaw μ ν π := by
  have hi : ∀ i, π.mapDomain (fun z => z.1 i) = μ i := fun i =>
    ext_E fun f => by rw [E_mapDomain, initial]
  have ht : ∀ i, π.mapDomain (fun z => z.2 i) = ν i := fun i =>
    ext_E fun f => by rw [E_mapDomain, terminal]
  refine ⟨nonneg, ?_, fun z hz i => ⟨?_, ?_⟩, hi, ht, fun x i => ?_⟩
  · rw [initial 0 (fun _ => 1), (hμ 0).total]
  · have := mem_support_mapDomain (g := fun z => z.1 i) nonneg hz
    rw [hi i] at this
    exact (hμ i).unit _ this
  · have := mem_support_mapDomain (g := fun z => z.2 i) nonneg hz
    rw [ht i] at this
    exact (hν i).unit _ this
  · refine Eq.trans (E_congr fun z _ => ?_) (test (fun y => if y = x then 1 else 0) i)
    by_cases h : z.1 = x
    · simp [h]
    · simp [h]

/-- The support of a law with given marginals lies in the product of the marginal supports. -/
theorem mem_supports (h : IsMartingaleLaw μ ν π) {z} (hz : z ∈ π.support) (i : Fin n) :
    z.1 i ∈ (μ i).support ∧ z.2 i ∈ (ν i).support := by
  have h1 := mem_support_mapDomain (g := fun z => z.1 i) h.nonneg hz
  have h2 := mem_support_mapDomain (g := fun z => z.2 i) h.nonneg hz
  rw [h.initial i] at h1
  rw [h.terminal i] at h2
  exact ⟨h1, h2⟩

end IsMartingaleLaw

end

end MOTComonotone
