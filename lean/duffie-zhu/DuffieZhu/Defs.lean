module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace DuffieZhu

/-- A finite probability law represented by its expectation functional.
The finite presentation may have repeated atoms and zero weights. -/
structure SymLaw where
  E : (ℝ → ℝ) → ℝ
  finite : ∃ (n : ℕ) (x w : Fin n → ℝ), (∀ i, 0 ≤ w i) ∧
    ∑ i, w i = 1 ∧ ∀ f, E f = ∑ i, w i * f (x i)
  symm : ∀ f, E (fun x => f (-x)) = E f

namespace SymLaw
variable (X : SymLaw) (f g : ℝ → ℝ) (c : ℝ)

@[simp] theorem const : X.E (fun _ => c) = c := by
  obtain ⟨_, _, _, _, hw, he⟩ := X.finite
  rw [he, ← Finset.sum_mul, hw, one_mul]

theorem add : X.E (fun x => f x + g x) = X.E f + X.E g := by
  obtain ⟨_, _, _, _, _, he⟩ := X.finite
  simp only [he, mul_add, Finset.sum_add_distrib]

theorem sub : X.E (fun x => f x - g x) = X.E f - X.E g := by
  obtain ⟨_, _, _, _, _, he⟩ := X.finite
  simp only [he, mul_sub, Finset.sum_sub_distrib]

theorem mul : X.E (fun x => c * f x) = c * X.E f := by
  obtain ⟨_, _, _, _, _, he⟩ := X.finite
  simp only [he, Finset.mul_sum, mul_left_comm c]

theorem mono {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) : X.E f ≤ X.E g := by
  obtain ⟨_, _, _, hw, _, he⟩ := X.finite
  rw [he, he]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hw i)

theorem swap (F : ℝ → ℝ → ℝ) :
    X.E (fun x => X.E (F x)) = X.E (fun y => X.E (fun x => F x y)) := by
  obtain ⟨_, _, _, _, _, he⟩ := X.finite
  simp only [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

/-- Integrate a test function against the n-fold convolution. -/
def iid (X : SymLaw) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => X.E fun x => X.iid n fun s => f (x+s)

theorem last (n : ℕ) :
    X.iid (n+1) f = X.iid n (fun s => X.E fun x => f (x+s)) := by
  induction n generalizing f with
  | zero => simp [iid]
  | succ n ih =>
    rw [iid]
    rw [iid]
    congr 1
    funext x
    rw [ih]
    simp only [add_left_comm]

theorem iid_add (n : ℕ) :
    X.iid n (fun s => f s + g s) = X.iid n f + X.iid n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [iid, iid, iid, ← X.add]
    congr 1
    funext x
    exact ih (fun s => f (x+s)) (fun s => g (x+s))

theorem iid_mul (n : ℕ) : X.iid n (fun s => c * f s) = c * X.iid n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [iid, iid, ← X.mul]
    congr 1
    funext x
    exact ih (fun s => f (x+s))

theorem iid_mono {f g : ℝ → ℝ} (n : ℕ) (h : ∀ s, f s ≤ g s) :
    X.iid n f ≤ X.iid n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih => exact X.mono fun x => ih (fun s => h (x+s))

end SymLaw

def a (X : SymLaw) (m : ℕ) := X.iid m abs

def G (K M : ℕ) (X : SymLaw) := (M : ℝ) * (a X K - a X (K-1)) - a X M

def phi (X : SymLaw) (t : ℝ) := X.E fun x => Real.cos (t*x)

def h (K M : ℕ) (y : ℝ) := (M : ℝ) * y^(K-1) * (1-y) - (1-y^M)

def theta (X : SymLaw) (t : ℝ) := min (Real.arccos (phi X t)) (Real.pi / 2)

end DuffieZhu
