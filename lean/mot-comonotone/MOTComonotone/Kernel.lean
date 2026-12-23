module

public import MOTComonotone.Defs

/-!
# Rows, conditional kernels and disintegration of a path law
-/

@[expose] public section

namespace MOTComonotone

noncomputable section

variable {n : ℕ}

theorem E_filter {α : Type*} (π : α →₀ ℝ) (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    E (π.filter p) f = E π fun a => if p a then f a else 0 := by
  have hs : (π.filter p).support ⊆ π.support := by
    rw [Finsupp.support_filter]; exact Finset.filter_subset _ _
  rw [E_eq_sum hs, E, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.filter_apply]
  split_ifs <;> simp

/-- The date-one law of a path law. -/
def dateOne (π : PathLaw n) : (Fin n → ℝ) →₀ ℝ := π.mapDomain Prod.fst

/-- The conditional law of `Y` given `X = x`. -/
def kernel (π : PathLaw n) (x : Fin n → ℝ) : (Fin n → ℝ) →₀ ℝ :=
  (dateOne π x)⁻¹ • (π.filter fun z => z.1 = x).mapDomain Prod.snd

/-- The path law starting at `x` with terminal law `κ`. -/
def push (x : Fin n → ℝ) (κ : (Fin n → ℝ) →₀ ℝ) : PathLaw n := κ.mapDomain fun y => (x, y)

@[simp] theorem E_push (x : Fin n → ℝ) (κ : (Fin n → ℝ) →₀ ℝ)
    (f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) : E (push x κ) f = E κ fun y => f (x, y) :=
  E_mapDomain _ _ _

theorem push_nonneg {x : Fin n → ℝ} {κ : (Fin n → ℝ) →₀ ℝ} (h : ∀ y, 0 ≤ κ y) (z) :
    0 ≤ push x κ z := mapDomain_nonneg h z

theorem E_kernel (π : PathLaw n) (x : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) :
    E (kernel π x) g = (dateOne π x)⁻¹ * E π fun z => if z.1 = x then g z.2 else 0 := by
  rw [kernel, E_smul, E_mapDomain, E_filter]

theorem dateOne_apply (π : PathLaw n) (x : Fin n → ℝ) :
    dateOne π x = E π fun z => if z.1 = x then 1 else 0 := by
  rw [← E_indicator, dateOne, E_mapDomain]

theorem dateOne_nonneg {π : PathLaw n} (h : ∀ z, 0 ≤ π z) (x) : 0 ≤ dateOne π x :=
  mapDomain_nonneg h x

theorem kernel_nonneg {π : PathLaw n} (h : ∀ z, 0 ≤ π z) (x y) : 0 ≤ kernel π x y := by
  rw [← E_indicator, E_kernel]
  exact mul_nonneg (inv_nonneg.mpr (dateOne_nonneg h x))
    (E_nonneg h fun z _ => by split_ifs <;> norm_num)

theorem kernel_total {π : PathLaw n} {x : Fin n → ℝ} (hx : x ∈ (dateOne π).support) :
    E (kernel π x) (fun _ => 1) = 1 := by
  rw [E_kernel, ← dateOne_apply, inv_mul_cancel₀ (Finsupp.mem_support_iff.mp hx)]

theorem mem_support_kernel {π : PathLaw n} {x y : Fin n → ℝ} (hy : y ∈ (kernel π x).support) :
    (x, y) ∈ π.support := by
  obtain ⟨z, hz, rfl⟩ := exists_of_mem_mapDomain (Finsupp.support_smul hy)
  rw [Finsupp.support_filter, Finset.mem_filter] at hz
  rw [← hz.2]
  exact hz.1

/-- The row at `x` has mean `x`. -/
theorem IsMartingaleLaw.kernel_mean {μ ν : Fin n → ℝ →₀ ℝ} {π : PathLaw n}
    (h : IsMartingaleLaw μ ν π) {x : Fin n → ℝ} (hx : x ∈ (dateOne π).support) (i : Fin n) :
    E (kernel π x) (fun y => y i) = x i := by
  have h0 : E (kernel π x) (fun y => y i - x i) = 0 := by
    rw [E_kernel, h.martingale x i, mul_zero]
  rw [E_fsub, E_const_of_total (kernel_total hx)] at h0
  linarith

/-- Disintegration of a path law along `X`. -/
theorem disintegration {π : PathLaw n} (h : ∀ z, 0 ≤ π z)
    (f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) :
    E π f = E (dateOne π) fun x => E (kernel π x) fun y => f (x, y) := by
  have h1 : E (dateOne π) (fun x => E (kernel π x) fun y => f (x, y)) =
      ∑ x ∈ (dateOne π).support, E π fun z => if z.1 = x then f (x, z.2) else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp only
    rw [E_kernel, mul_inv_cancel_left₀ (Finsupp.mem_support_iff.mp hx)]
  rw [h1]
  simp only [E, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.sum_eq_single z.1]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hb; exact absurd (mem_support_mapDomain h hz) hb

/-- The normalized row, seen inside the path law. -/
theorem push_kernel_apply (π : PathLaw n) (x : Fin n → ℝ) (z) :
    push x (kernel π x) z = if z.1 = x then (dateOne π x)⁻¹ * π z else 0 := by
  rw [← E_indicator (push x (kernel π x)) z, E_push, E_kernel]
  by_cases h : z.1 = x
  · rw [ite_eq_left h, ← E_indicator π z]
    congr 1
    refine E_congr fun w _ => ?_
    by_cases h' : w.1 = x
    · have : (x, w.2) = z ↔ w = z := by rw [← h']
      simp [h', this]
    · have : w ≠ z := fun e => h' (e ▸ h)
      simp [h', this]
  · rw [ite_eq_right h]
    have : ∀ y, (x, y) ≠ z := fun y e => h (by rw [← e])
    simp [this]

end

end MOTComonotone
