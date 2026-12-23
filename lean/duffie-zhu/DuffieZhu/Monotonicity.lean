module
public import DuffieZhu.Defs
public section
namespace DuffieZhu
variable (X : SymLaw)

/-- Exchangeability with one draw singled out. The complementary sum has
n times the contribution of that draw against every test of the total. -/
theorem leaveOne (n : ℕ) (f : ℝ → ℝ) :
    X.E (fun x => X.iid n fun s => s * f (x+s)) =
    n * X.E (fun x => X.iid n fun s => x * f (x+s)) := by
  induction n generalizing f with
  | zero => simp [SymLaw.iid]
  | succ n ih =>
    let F := fun x y => X.iid n fun s => y * f (x+(y+s))
    have aux (x : ℝ) : (X.iid (n+1) fun s => s * f (x+s)) =
        X.E (F x) + n * X.E (F x) := by
      rw [SymLaw.iid]
      simp only [add_mul]
      have e := ih (fun z => f (x+z))
      rw [← show X.E (fun y => X.iid n fun s => s * f (x+(y+s))) =
        n * X.E (F x) from e, ← X.add]
      congr 1
      funext y
      exact X.iid_add (fun s => y * f (x+(y+s))) (fun s => s * f (x+(y+s))) n
    simp_rw [aux]
    rw [X.add, X.mul, X.swap F]
    simp only [F, SymLaw.iid, add_left_comm, Nat.cast_succ]
    ring

theorem moment_step (n : ℕ) : (n : ℝ) * a X (n+1) ≤ (n+1 : ℝ) * a X n := by
  let f : ℝ → ℝ := fun z => if 0 ≤ z then 1 else -1
  have splitAbs (x s : ℝ) : |x+s| = x * f (x+s) + s * f (x+s) := by
    unfold f
    split <;> rename_i hz
    · rw [abs_of_nonneg hz]; ring
    · rw [abs_of_neg (lt_of_not_ge hz)]; ring
  have B : X.E (fun x => X.iid n fun s => s * f (x+s)) ≤ a X n := by
    simpa only [X.const, a] using X.mono
      (f := fun x => X.iid n fun s => s * f (x+s)) (g := fun _ => X.iid n abs)
      (fun x => X.iid_mono n fun s => by
        unfold f
        split
        · simpa using le_abs_self s
        · simpa using neg_le_abs s)
  unfold a at *
  rw [SymLaw.iid]
  have e (x : ℝ) : (X.iid n fun s => |x+s|) =
      (X.iid n fun s => x * f (x+s)) + X.iid n (fun s => s * f (x+s)) := by
    simp_rw [splitAbs]
    exact X.iid_add _ _ _
  simp_rw [e]
  rw [X.add]
  have L := leaveOne X n f
  nlinarith [mul_le_mul_of_nonneg_left B (Nat.cast_nonneg (α := ℝ) n)]

theorem moment_antitone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    a X n / n ≤ a X m / m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    have : 0 < n := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_succ, mul_comm, mul_comm (a X n)]
    exact moment_step X n

theorem gain_monotone (K : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    G K m X / m ≤ G K n X / n := by
  have : 0 < n := by omega
  simp only [G, sub_div, mul_div_cancel_left₀ _ (show (m : ℝ) ≠ 0 by positivity),
    mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by positivity)]
  exact sub_le_sub_left (moment_antitone X hm hmn) _

theorem gain_nonpos {K M : ℕ} (hm : 1 ≤ M) (hMK : M ≤ K) : G K M X ≤ 0 := by
  have : 0 < K := by omega
  suffices H : G K K X ≤ 0 by
    have L := (gain_monotone X K hm hMK).trans (div_nonpos_of_nonpos_of_nonneg H (by positivity))
    simpa using (div_le_iff₀ (show (0:ℝ) < M by positivity)).mp L
  obtain _ | k := K
  · omega
  simp only [G, Nat.succ_sub_one, Nat.cast_succ]
  linarith [moment_step X k]

end DuffieZhu
