module
public import DuffieZhu.Monotonicity
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace DuffieZhu

def sparse (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : SymLaw where
  E f := (1-p)*f 0 + p/2 * (f 1 + f (-1))
  finite := by
    refine ⟨3, ![0,1,-1], ![1-p,p/2,p/2], ?_, ?_, ?_⟩
    · intro i
      obtain ⟨h₁,h₂⟩ := hp
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_succ]
    · intro f; simp [Fin.sum_univ_succ]; ring
  symm f := by simp [add_comm]

def rad := sparse 1 ⟨by norm_num, le_rfl⟩

theorem rad_step (n : ℕ) (f : ℝ → ℝ) :
    rad.iid (n+1) f = (rad.iid n (fun s => f (1+s)) +
      rad.iid n (fun s => f (-1+s))) / 2 := by
  rw [SymLaw.iid]
  change (1-(1:ℝ))*_ + 1/2 * _ = _
  ring

theorem rad_support (n : ℕ) (f g : ℝ → ℝ)
    (he : ∀ k : ℕ, f (2*k-n) = g (2*k-n)) : rad.iid n f = rad.iid n g := by
  induction n generalizing f g with
  | zero => simpa [SymLaw.iid] using he 0
  | succ n ih =>
    rw [rad_step, rad_step, ih (fun s => f (1+s)) (fun s => g (1+s)) (fun k => by
      convert he (k+1) using 2 <;> push_cast <;> ring),
      ih (fun s => f (-1+s)) (fun s => g (-1+s)) (fun k => by
        convert he k using 2 <;> push_cast <;> ring)]

def mass (n : ℕ) (x : ℝ) := rad.iid n (fun s => if s = x then 1 else 0)

theorem rad_recurrence (n : ℕ) : a rad (n+1) - a rad n = mass n 0 := by
  rw [sub_eq_iff_eq_add, a, rad.last]
  unfold mass a
  rw [← rad.iid_add]
  apply rad_support
  intro k
  change (1-(1:ℝ))*|0+_| + 1/2 * (|1+_| + |-1+_|) = _
  rcases lt_trichotomy (2*k) n with h|h|h
  · have H : 2*(k:ℝ)+1 ≤ n := by exact_mod_cast h
    rw [ite_eq_right (by linarith), abs_of_nonpos (by linarith)]
    repeat rw [abs_of_nonpos (by linarith)]
    ring
  · have H : 2*(k:ℝ) = n := by exact_mod_cast h
    norm_num [H]
  · have H : (n:ℝ)+1 ≤ 2*k := by exact_mod_cast h
    rw [ite_eq_right (by linarith)]
    repeat rw [abs_of_nonneg (by linarith)]
    ring

theorem mass_unreachable (n : ℕ) (x : ℝ) (hx : ∀ k : ℕ, 2*(k:ℝ)-n ≠ x) :
    mass n x = 0 := by
  unfold mass
  rw [rad_support n _ (fun _ => 0) (by intro k; simp [hx])]
  clear hx
  induction n with
  | zero => rfl
  | succ n ih => simp [SymLaw.iid, ih]

theorem mass_binomial (n k : ℕ) :
    mass n (2*k-n) = (n.choose k : ℝ) / 2^n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [mass, SymLaw.iid]
    | succ k => simp [mass, SymLaw.iid, Nat.choose_eq_zero_of_lt, show (k:ℝ)+1 ≠ 0 by positivity]
  | succ n ih =>
    have step (x : ℝ) : mass (n+1) x = (mass n (x-1) + mass n (x+1))/2 := by
      unfold mass
      rw [rad_step]
      simp only [show ∀ s : ℝ, 1+s=x ↔ s=x-1 by intro s; constructor <;> intro <;> linarith,
        show ∀ s : ℝ, -1+s=x ↔ s=x+1 by intro s; constructor <;> intro <;> linarith]
    rw [step]
    cases k with
    | zero =>
      rw [mass_unreachable n _ (by intro k; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]),
        show 2*((0:ℕ):ℝ)-↑(n+1)+1 = 2*((0:ℕ):ℝ)-n by push_cast; ring, ih]
      simp [pow_succ]; ring
    | succ k =>
      rw [show 2*(↑(k+1):ℝ)-↑(n+1)-1 = 2*k-n by push_cast; ring,
          show 2*(↑(k+1):ℝ)-↑(n+1)+1 = 2*↑(k+1)-n by push_cast; ring, ih, ih,
          Nat.choose_succ_succ, pow_succ]
      push_cast
      ring

def b (j : ℕ) : ℝ := (Nat.centralBinom j : ℝ) / 4^j

theorem b_pos (j : ℕ) : 0 < b j := by
  unfold b
  have := Nat.centralBinom_pos j
  positivity

theorem rad_odd_step (j : ℕ) : a rad (2*j+1) - a rad (2*j) = b j := by
  rw [rad_recurrence, ← show 2*(j:ℝ)-↑(2*j) = 0 by push_cast; ring, mass_binomial,
      pow_mul, show (2:ℝ)^2 = 4 by norm_num]
  rfl

theorem rad_even_step (j : ℕ) : a rad (2*j+2) = a rad (2*j+1) := by
  apply sub_eq_zero.mp
  rw [rad_recurrence, mass_unreachable]
  intro k he
  have e : 2*k = 2*j+1 := by exact_mod_cast sub_eq_zero.mp he
  omega

theorem rad_closed (j : ℕ) : a rad (2*j) = 2*j*b j := by
  induction j with
  | zero => simp [a, SymLaw.iid]
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+2 by omega, rad_even_step, sub_eq_iff_eq_add.mp (rad_odd_step j), ih]
    have C : ((j:ℝ)+1) * ↑(Nat.centralBinom (j+1)) =
        2*(2*(j:ℝ)+1)*↑(Nat.centralBinom j) := by exact_mod_cast Nat.succ_mul_centralBinom_succ j
    unfold b
    rw [pow_succ, Nat.cast_succ]
    field_simp
    linarith

theorem rad_positive {m : ℕ} (hm : 1 ≤ m) : 0 < a rad m := by
  rcases Nat.even_or_odd m with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [← two_mul, rad_closed]
    have : 0 < j := by omega
    have := b_pos j
    positivity
  · rw [sub_eq_iff_eq_add.mp (rad_odd_step j), rad_closed]
    have := b_pos j
    positivity

theorem even_impossible {K M : ℕ} (hk : 2 ≤ K) (he : Even K) (hm : 1 ≤ M) :
    G K M rad = -a rad M ∧ G K M rad < 0 := by
  obtain ⟨j,rfl⟩ := he
  obtain _|j := j
  · omega
  rw [show j.succ+j.succ = 2*j+2 by omega, G, rad_even_step]
  simp [rad_positive hm]

theorem odd_sharp (j : ℕ) : G (2*j+1) (2*j+2) rad = b j ∧ 0 < G (2*j+1) (2*j+2) rad := by
  suffices e : G (2*j+1) (2*j+2) rad = b j from ⟨e,e.symm ▸ b_pos j⟩
  rw [G, Nat.add_sub_cancel, rad_odd_step, rad_even_step,
    sub_eq_iff_eq_add.mp (rad_odd_step j), rad_closed]
  push_cast
  ring

theorem rad_even_closed (j : ℕ) :
    a rad (2*j-1) = a rad (2*j) ∧ a rad (2*j) = 2*j*b j := by
  refine ⟨?_, rad_closed j⟩
  cases j with
  | zero => rfl
  | succ j => rw [show 2*(j+1) = 2*j+2 by omega, rad_even_step]; rfl

open Finset in
theorem kernel_strict {K M : ℕ} (hk : 2 ≤ K) (hm : 1 ≤ M) (hM : M ≤ 2*K-1)
    {y : ℝ} (hy : 0 < y) (hy' : y < 1) : h K M y < 0 := by
  have bound (i : ℕ) (hi : i ∈ range M) :
      (y^(K-1))^2 ≤ y^i * y^(M-1-i) := by
    rw [← pow_add, ← pow_mul]
    have := mem_range.mp hi
    exact pow_le_pow_of_le_one hy.le hy'.le (by omega)
  have hs : ∑ _i ∈ range M, 2*y^(K-1) <
      ∑ i ∈ range M, (y^i + y^(M-1-i)) := by
    apply sum_lt_sum
    · intro i hi
      have H := bound i hi
      have : 0 ≤ y^i + y^(M-1-i) := by positivity
      nlinarith [sq_nonneg (y^i-y^(M-1-i))]
    · refine ⟨0, mem_range.mpr hm, ?_⟩
      simp only [pow_zero, Nat.sub_zero]
      have H := bound 0 (mem_range.mpr hm)
      simp only [pow_zero, Nat.sub_zero] at H
      by_cases h1 : M = 1
      · subst M
        norm_num
        linarith [pow_lt_one₀ hy.le hy' (show K-1 ≠ 0 by omega)]
      have H1 := pow_lt_one₀ hy.le hy' (show M-1 ≠ 0 by omega)
      nlinarith [sq_pos_of_pos (sub_pos.mpr H1), show 0 ≤ y^(M-1) by positivity]
  rw [sum_add_distrib, sum_range_reflect (fun i => y^i), sum_const, card_range, nsmul_eq_mul] at hs
  rw [h, ← geom_sum_mul_neg, sub_neg]
  exact mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hy')

theorem even_kernel {K M : ℕ} (hk : 2 ≤ K) (he : Even K) (hm : 1 ≤ M)
    (hM : M ≤ 2*K-1) {y : ℝ} (hy : -1 ≤ y) (hy' : y ≤ 1) : h K M y ≤ 0 := by
  rcases le_or_gt y 0 with H|H
  · have ho : Odd (K-1) := by obtain ⟨j,rfl⟩ := he; exact ⟨j-1, by omega⟩
    have hn : y^(K-1) ≤ 0 := by
      have e := ho.neg_pow (-y)
      rw [neg_neg] at e
      rw [e]
      exact neg_nonpos.mpr (pow_nonneg (neg_nonneg.mpr H) _)
    have hh : y^M ≤ 1 := by
      refine (le_abs_self _).trans ?_
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hy,hy'⟩)
    unfold h
    exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn) (by linarith)) (by linarith))
  rcases hy'.eq_or_lt with rfl|h1
  · simp [h]
  exact (kernel_strict hk hm hM H h1).le

/-- First difference of the one-step transition operator in the jump probability. -/
def jump (f : ℝ → ℝ) (s : ℝ) := (f (1+s)+f (-1+s))/2 - f s

theorem sparse_expansion (n : ℕ) (f : ℝ → ℝ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ p (hp : p ∈ Set.Icc (0:ℝ) 1),
      (sparse p hp).iid n f = f 0 + n*p*jump f 0 +
        n*((n:ℝ)-1)/2*p^2*jump (jump f) 0 + p^3*R p := by
  induction n generalizing f with
  | zero => exact ⟨fun _ => 0, continuous_const, by simp [SymLaw.iid]⟩
  | succ n ih =>
    obtain ⟨R,hR,er⟩ := ih f
    obtain ⟨S,hS,es⟩ := ih (jump f)
    refine ⟨fun p => R p + p*S p + n*((n:ℝ)-1)/2*jump (jump (jump f)) 0,
      (hR.add (continuous_id.mul hS)).add continuous_const, ?_⟩
    intro p hp
    have e : (fun s => (sparse p hp).E fun x => f (x+s)) =
        fun s => f s + p * jump f s := by
      funext s
      simp [sparse, jump]
      ring
    rw [SymLaw.last, e, SymLaw.iid_add, SymLaw.iid_mul, er, es, Nat.cast_succ]
    ring

open Filter Topology in
theorem sparse_sharp {K : ℕ} (hk : 2 ≤ K) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∃ hp : p ∈ Set.Icc (0:ℝ) 1, 0 < G K (2*K) (sparse p hp) := by
  obtain ⟨R,hR,er⟩ := sparse_expansion K abs
  obtain ⟨S,hS,es⟩ := sparse_expansion (K-1) abs
  obtain ⟨T,hT,et⟩ := sparse_expansion (2*K) abs
  let F := fun p : ℝ => (K:ℝ) + p * (2*K*(R p - S p) - T p)
  have hc : Continuous F :=
    continuous_const.add (continuous_id.mul ((continuous_const.mul (hR.sub hS)).sub hT))
  have h0 : 0 < F 0 := by simp [F]; omega
  have ev : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < F p :=
    (hc.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [ev, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with p hF hp0 hp1
  have hp : p ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hp0, le_of_lt hp1⟩
  refine ⟨hp, ?_⟩
  have he : G K (2*K) (sparse p hp) = p^2*F p := by
    unfold G a F
    rw [er, es, et, Nat.cast_sub (by omega : 1 ≤ K)]
    norm_num [jump]
    ring
  rw [he]
  exact mul_pos (pow_pos hp0 _) hF

end DuffieZhu
