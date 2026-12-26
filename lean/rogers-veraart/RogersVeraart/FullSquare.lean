module

public import RogersVeraart.Unbalanced

/-!
# The exact constant on the whole square, for networks of every size

For all `a, b ∈ [0, 1]` and every `n ≥ 2` the supremum of `B / S` over the solvent networks with `n`
banks is the two-bank constant `twoBankConst a b`.

For `a < b < 1` the banks are ordered at random. The order has the Plackett–Luce law with the rates
`clippedRate a b (z i)`, where `z i = r i / c i`. Then every single bank satisfies
`E[s i] ≤ twoBankConst a b * r i`.

* `clippedRate`, `cert_Z`, `fixed_product`, `first_step`: the rate, its 144-coefficient Bernstein
  certificate and the inequality for the first step of a walk.
* `pot_return`, `pot_revisit`, `pot_fresh`, `pot_first`: the potential absorbs every kind of step.
* `plackettLuceWeight`, `sum_plackettLuceWeight`, `prob_first`, `prob_first_second`: the law of the
  order, as a finite sum over permutations.
* `tendsto_back_sStar`: the injection of one bank as the limit of backward record scores.
* `back_le`, `perBank_expectation_le`: the potential argument and the per-bank theorem.
* `bailoutCost_le_twoBankConst`, `isLUB_solvent_all`, `isLUB_ratios_all`: the constant on `[0, 1]²`.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped BigOperators

namespace RogersVeraart

namespace OpenNetwork

variable {n : ℕ} (U : OpenNetwork n) {a b : ℝ}

/-! ### The clipped rational rate -/

/-- The unified clipped rational clock rate, with `Q = min (b (b - a)) (1 - b)`. -/
noncomputable def clippedRate (a b z : ℝ) : ℝ :=
  ((1 - a) + (a * (1 - b) - min (b * (b - a)) (1 - b)) * z)
    / (1 - a * b - min (b * (b - a)) (1 - b) * z)

theorem clip_den {a b Q z : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ b * (b - a)) (hz1 : z ≤ 1) :
    1 - b ^ 2 ≤ 1 - a * b - Q * z := by
  nlinarith [mul_nonneg hQ0 (sub_nonneg.2 hz1)]

theorem clip_num {a b Q z : ℝ} (hb1 : b < 1) (hb0 : 0 ≤ b) (hQ : Q ≤ b * (b - a))
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hab : a < b) : 0 < 1 - a + (a * (1 - b) - Q) * z := by
  have h1 : 0 < 1 - b ^ 2 := by nlinarith
  have h2 : 0 ≤ (b * (b - a) - Q) * z := mul_nonneg (sub_nonneg.2 hQ) hz0
  have h3 : 1 - a + (a * (1 - b) - b * (b - a)) * z = (1 - a) * (1 - z) + (1 - b ^ 2) * z := by ring
  rcases hz0.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_pos h1 h, mul_nonneg (show 0 ≤ 1 - a by linarith) (sub_nonneg.2 hz1)]

section Rate

variable (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)

include ha0 hab hb1

theorem clip_nonneg : 0 ≤ min (b * (b - a)) (1 - b) :=
  le_min (mul_nonneg (ha0.trans hab.le) (sub_nonneg.2 hab.le)) (sub_nonneg.2 hb1.le)

include hz0 hz1

theorem clippedRate_ge : (1 - a) / (1 - a * b) ≤ clippedRate a b z := by
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have hV : 0 < 1 - b ^ 2 := by nlinarith
  have hQ0 := clip_nonneg ha0 hab hb1
  have hQ := min_le_left (b * (b - a)) (1 - b)
  rw [clippedRate]
  set Q := min (b * (b - a)) (1 - b)
  have hE := clip_den (a := a) (b := b) hQ0 hQ hz1
  have hB := clip_den (a := a) (b := b) hQ0 hQ le_rfl
  rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
  have := mul_nonneg hz0 (mul_nonneg (mul_nonneg ha0 (sub_nonneg.2 hb1.le))
    (show 0 ≤ 1 - a * b - Q * 1 by linarith))
  nlinarith

theorem clippedRate_pos : 0 < clippedRate a b z :=
  (div_pos (by linarith) (by nlinarith)).trans_le (clippedRate_ge ha0 hab hb1 hz0 hz1)

omit hz0 in
/-- The two facts on the rate used in the fresh-bank step: `T z ≤ 1` and
`(1 - T z) (1 + b) ≤ a (1 - z)`. -/
theorem clippedRate_slack :
    clippedRate a b z ≤ 1 ∧ (1 - clippedRate a b z) * (1 + b) ≤ a * (1 - z) := by
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have hV : 0 < 1 - b ^ 2 := by nlinarith
  have hQ0 := clip_nonneg ha0 hab hb1
  have hQ := min_le_left (b * (b - a)) (1 - b)
  rw [clippedRate]
  set Q := min (b * (b - a)) (1 - b)
  have hE := clip_den (a := a) (b := b) hQ0 hQ hz1
  have hE0 : 0 < 1 - a * b - Q * z := by linarith
  have hz := mul_nonneg ha0 (sub_nonneg.2 hz1)
  have e : 1 - ((1 - a) + (a * (1 - b) - Q) * z) / (1 - a * b - Q * z)
      = a * (1 - z) * (1 - b) / (1 - a * b - Q * z) := by
    field_simp; ring
  constructor
  · rw [← sub_nonneg, e]; exact div_nonneg (mul_nonneg hz (sub_nonneg.2 hb1.le)) hE0.le
  · rw [e, div_mul_eq_mul_div, div_le_iff₀ hE0]
    nlinarith [mul_le_mul_of_nonneg_left hE hz]

end Rate

/-! ### The two-bank constant as a uniform bound -/

/-- In every phase the two-bank constant bounds the ratio of the pair with equal order costs. -/
theorem pair_le_const (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (1 - a * b - b * (b - a) * p) * (1 - a + (a * (1 - b) - b * (b - a)) * p)
      ≤ twoBankConst a b * ((1 - b * (b - a) * p) * ((1 - a * b - b * (b - a) * p)
        + (1 - a + (a * (1 - b) - b * (b - a)) * p))) := by
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have ha1 : a ≤ 1 := by linarith
  have hV : 0 < 1 - b ^ 2 := by nlinarith
  have hq : 0 ≤ b * (b - a) := mul_nonneg hb0 (sub_nonneg.2 hab.le)
  have key : ∀ v : ℝ, 0 < v → v ≤ 1 →
      (1 - a * b - b * (b - a) * v) * (1 - a + (a * (1 - b) - b * (b - a)) * v)
      ≤ twoBankConst a b * ((1 - b * (b - a) * v) * ((1 - a * b - b * (b - a) * v)
        + (1 - a + (a * (1 - b) - b * (b - a)) * v))) := by
    intro v h0 h1
    have h2 := (isLUB_two_bank ha0 ha1 hb0 hb1).1 (exists_pairRatio ha0 ha1 hb0 hb1 h0 h1)
    have hd := two_den_pos ha0 hb0 hb1 ⟨zero_le_one, le_rfl⟩ ⟨h0.le, h1⟩
    rw [one_mul] at hd
    have hE := clip_den hq le_rfl h1
    have hN := clip_num hb1 hb0 le_rfl h0.le h1 hab
    rwa [pairRatio, div_le_iff₀ (mul_pos hd (add_pos (hV.trans_le hE) hN))] at h2
  rcases hp0.eq_or_lt with h | h
  · subst h
    have c1 : ContinuousAt (fun v : ℝ => (1 - a * b - b * (b - a) * v)
        * (1 - a + (a * (1 - b) - b * (b - a)) * v)) 0 := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => twoBankConst a b * ((1 - b * (b - a) * v)
        * ((1 - a * b - b * (b - a) * v) + (1 - a + (a * (1 - b) - b * (b - a)) * v)))) 0 := by
      fun_prop
    refine le_of_tendsto_of_tendsto (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (c2.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with v hv
    exact key v hv.1 hv.2
  · exact key p h hp1

/-- The phase-III value is a lower bound of the constant in every phase. -/
theorem three_le_const (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) :
    (1 - a) * (1 - a * b) / ((1 - a) + (1 - a * b)) ≤ twoBankConst a b := by
  have h := pair_le_const ha0 hab hb1 le_rfl zero_le_one
  have hB : 0 < 1 - a * b := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  simp only [mul_zero, sub_zero, add_zero, one_mul] at h
  linarith

/-- When the clip is active the constant is the phase-III value. -/
theorem const_of_clip (ha0 : 0 ≤ a) (hab : a < b) (h : 1 - b < b * (b - a)) :
    twoBankConst a b = (1 - a) * (1 - a * b) / ((1 - a) + (1 - a * b)) := by
  have hb0 : 0 < b := ha0.trans_lt hab
  have hq : 0 < b * (b - a) := mul_pos hb0 (sub_pos.2 hab)
  have h1 : ¬ b * (1 + b) * (b - a) ≤ 1 - b := by nlinarith [mul_pos hb0 hq]
  have h2 : (1 - b - b * (b - a)) * (1 - a * b) ^ 2 ≤ b ^ 2 * (b - a) * (1 - a) ^ 2 :=
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans
      (mul_nonneg (mul_nonneg (sq_nonneg b) (sub_nonneg.2 hab.le)) (sq_nonneg _))
  rw [twoBankConst, ite_eq_right h1, ite_eq_left h2]
  congr 1; ring

/-! ### The 144-coefficient certificate -/

/-- The polynomial left after the positive factors of the fixed-product inequality are removed. -/
def certZ (x y u w : ℝ) : ℝ :=
  1 + x - u * y * (x + 2) + u * w * (-x ^ 3 + x ^ 2 * y - x ^ 2 + y ^ 2 - y)
    + u ^ 2 * w * (2 * y ^ 2 - x * y) + u ^ 2 * w ^ 2 * y ^ 2 * (x - y)

/-- **The Bernstein certificate.** The nine rows are the Bernstein coefficients in `(u, w)`. Each is
expanded in the bicubic Bernstein basis of `(X, Y)`, where `x = X (1 - Y / 2)` and `y = Y / 2`. All
`9 * 16 = 144` coefficients are nonnegative integers (five of them vanish). -/
theorem cert_Z {x y u w : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ 1 - y) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : 0 ≤ certZ x y u w := by
  have h1y : 0 < 1 - y := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = x / (1 - y) := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X', X' = 1 - X := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * y := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = 1 - Y := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ div_nonneg hx0 h1y.le
  have hX1 : 0 ≤ X' := by rw [hX', hX, sub_nonneg]; exact (div_le_one h1y).2 hxy
  have hY0 : 0 ≤ Y := by linarith
  have hY1 : 0 ≤ Y' := by linarith
  have ey : y = Y / 2 := by linarith
  have ex : x = X * (1 - Y / 2) := by rw [← ey, hX, div_mul_cancel₀ _ h1y.ne']
  have hu' : 0 ≤ 1 - u := sub_nonneg.2 hu1
  have hw' : 0 ≤ 1 - w := sub_nonneg.2 hw1
  have r00 : 0 ≤ x + 1 := by
    have h : 16 * (x + 1) =
        X ^ 0 * X' ^ 3 * (16 * (Y ^ 0 * Y' ^ 3) + 48 * (Y ^ 1 * Y' ^ 2) + 48 * (Y ^ 2 * Y' ^ 1)
          + 16 * (Y ^ 3 * Y' ^ 0))
        + X ^ 1 * X' ^ 2 * (64 * (Y ^ 0 * Y' ^ 3) + 184 * (Y ^ 1 * Y' ^ 2)
          + 176 * (Y ^ 2 * Y' ^ 1) + 56 * (Y ^ 3 * Y' ^ 0))
        + X ^ 2 * X' ^ 1 * (80 * (Y ^ 0 * Y' ^ 3) + 224 * (Y ^ 1 * Y' ^ 2)
          + 208 * (Y ^ 2 * Y' ^ 1) + 64 * (Y ^ 3 * Y' ^ 0))
        + X ^ 3 * X' ^ 0 * (32 * (Y ^ 0 * Y' ^ 3) + 88 * (Y ^ 1 * Y' ^ 2)
          + 80 * (Y ^ 2 * Y' ^ 1) + 24 * (Y ^ 3 * Y' ^ 0)) := by
      rw [ex, hX', hY']; ring
    have h0 : 0 ≤ 16 * (x + 1) := by rw [h]; positivity
    linarith
  have r01 : 0 ≤ 2 * x + 2 := by
    have h : 16 * (2 * x + 2) =
        X ^ 0 * X' ^ 3 * (32 * (Y ^ 0 * Y' ^ 3) + 96 * (Y ^ 1 * Y' ^ 2) + 96 * (Y ^ 2 * Y' ^ 1)
          + 32 * (Y ^ 3 * Y' ^ 0))
        + X ^ 1 * X' ^ 2 * (128 * (Y ^ 0 * Y' ^ 3) + 368 * (Y ^ 1 * Y' ^ 2)
          + 352 * (Y ^ 2 * Y' ^ 1) + 112 * (Y ^ 3 * Y' ^ 0))
        + X ^ 2 * X' ^ 1 * (160 * (Y ^ 0 * Y' ^ 3) + 448 * (Y ^ 1 * Y' ^ 2)
          + 416 * (Y ^ 2 * Y' ^ 1) + 128 * (Y ^ 3 * Y' ^ 0))
        + X ^ 3 * X' ^ 0 * (64 * (Y ^ 0 * Y' ^ 3) + 176 * (Y ^ 1 * Y' ^ 2)
          + 160 * (Y ^ 2 * Y' ^ 1) + 48 * (Y ^ 3 * Y' ^ 0)) := by
      rw [ex, hX', hY']; ring
    have h0 : 0 ≤ 16 * (2 * x + 2) := by rw [h]; positivity
    linarith
  have r02 : 0 ≤ x + 1 := by
    have h : 16 * (x + 1) =
        X ^ 0 * X' ^ 3 * (16 * (Y ^ 0 * Y' ^ 3) + 48 * (Y ^ 1 * Y' ^ 2) + 48 * (Y ^ 2 * Y' ^ 1)
          + 16 * (Y ^ 3 * Y' ^ 0))
        + X ^ 1 * X' ^ 2 * (64 * (Y ^ 0 * Y' ^ 3) + 184 * (Y ^ 1 * Y' ^ 2)
          + 176 * (Y ^ 2 * Y' ^ 1) + 56 * (Y ^ 3 * Y' ^ 0))
        + X ^ 2 * X' ^ 1 * (80 * (Y ^ 0 * Y' ^ 3) + 224 * (Y ^ 1 * Y' ^ 2)
          + 208 * (Y ^ 2 * Y' ^ 1) + 64 * (Y ^ 3 * Y' ^ 0))
        + X ^ 3 * X' ^ 0 * (32 * (Y ^ 0 * Y' ^ 3) + 88 * (Y ^ 1 * Y' ^ 2)
          + 80 * (Y ^ 2 * Y' ^ 1) + 24 * (Y ^ 3 * Y' ^ 0)) := by
      rw [ex, hX', hY']; ring
    have h0 : 0 ≤ 16 * (x + 1) := by rw [h]; positivity
    linarith
  have r10 : 0 ≤ -x * y + 2 * x - 2 * y + 2 := by
    have h : 16 * (-x * y + 2 * x - 2 * y + 2) =
        X ^ 0 * X' ^ 3 * (32 * (Y ^ 0 * Y' ^ 3) + 80 * (Y ^ 1 * Y' ^ 2) + 64 * (Y ^ 2 * Y' ^ 1)
          + 16 * (Y ^ 3 * Y' ^ 0))
        + X ^ 1 * X' ^ 2 * (128 * (Y ^ 0 * Y' ^ 3) + 312 * (Y ^ 1 * Y' ^ 2)
          + 244 * (Y ^ 2 * Y' ^ 1) + 60 * (Y ^ 3 * Y' ^ 0))
        + X ^ 2 * X' ^ 1 * (160 * (Y ^ 0 * Y' ^ 3) + 384 * (Y ^ 1 * Y' ^ 2)
          + 296 * (Y ^ 2 * Y' ^ 1) + 72 * (Y ^ 3 * Y' ^ 0))
        + X ^ 3 * X' ^ 0 * (64 * (Y ^ 0 * Y' ^ 3) + 152 * (Y ^ 1 * Y' ^ 2)
          + 116 * (Y ^ 2 * Y' ^ 1) + 28 * (Y ^ 3 * Y' ^ 0)) := by
      rw [ex, ey, hX', hY']; ring
    have h0 : 0 ≤ 16 * (-x * y + 2 * x - 2 * y + 2) := by rw [h]; positivity
    linarith
  have r11 : 0 ≤ -x ^ 3 + x ^ 2 * y - x ^ 2 - 2 * x * y + 4 * x + y ^ 2 - 5 * y + 4 := by
    have h : 16 * (-x ^ 3 + x ^ 2 * y - x ^ 2 - 2 * x * y + 4 * x + y ^ 2 - 5 * y + 4) =
        X ^ 0 * X' ^ 3 * (64 * (Y ^ 0 * Y' ^ 3) + 152 * (Y ^ 1 * Y' ^ 2)
          + 116 * (Y ^ 2 * Y' ^ 1) + 28 * (Y ^ 3 * Y' ^ 0))
        + X ^ 1 * X' ^ 2 * (256 * (Y ^ 0 * Y' ^ 3) + 600 * (Y ^ 1 * Y' ^ 2)
          + 452 * (Y ^ 2 * Y' ^ 1) + 108 * (Y ^ 3 * Y' ^ 0))
        + X ^ 2 * X' ^ 1 * (304 * (Y ^ 0 * Y' ^ 3) + 720 * (Y ^ 1 * Y' ^ 2)
          + 544 * (Y ^ 2 * Y' ^ 1) + 130 * (Y ^ 3 * Y' ^ 0))
        + X ^ 3 * X' ^ 0 * (96 * (Y ^ 0 * Y' ^ 3) + 248 * (Y ^ 1 * Y' ^ 2)
          + 196 * (Y ^ 2 * Y' ^ 1) + 48 * (Y ^ 3 * Y' ^ 0)) := by
      rw [ex, ey, hX', hY']; ring
    have h0 : 0 ≤ 16 * (-x ^ 3 + x ^ 2 * y - x ^ 2 - 2 * x * y + 4 * x + y ^ 2 - 5 * y
      + 4) := by rw [h]; positivity
    linarith
  have r12 : 0 ≤ -x ^ 3 + x ^ 2 * y - x ^ 2 - x * y + 2 * x + y ^ 2 - 3 * y + 2 := by
    have h : 16 * (-x ^ 3 + x ^ 2 * y - x ^ 2 - x * y + 2 * x + y ^ 2 - 3 * y + 2) =
        X ^ 0 * X' ^ 3 * (32 * (Y ^ 0 * Y' ^ 3) + 72 * (Y ^ 1 * Y' ^ 2) + 52 * (Y ^ 2 * Y' ^ 1)
          + 12 * (Y ^ 3 * Y' ^ 0))
        + X ^ 1 * X' ^ 2 * (128 * (Y ^ 0 * Y' ^ 3) + 288 * (Y ^ 1 * Y' ^ 2)
          + 208 * (Y ^ 2 * Y' ^ 1) + 48 * (Y ^ 3 * Y' ^ 0))
        + X ^ 2 * X' ^ 1 * (144 * (Y ^ 0 * Y' ^ 3) + 336 * (Y ^ 1 * Y' ^ 2)
          + 248 * (Y ^ 2 * Y' ^ 1) + 58 * (Y ^ 3 * Y' ^ 0))
        + X ^ 3 * X' ^ 0 * (32 * (Y ^ 0 * Y' ^ 3) + 96 * (Y ^ 1 * Y' ^ 2)
          + 80 * (Y ^ 2 * Y' ^ 1) + 20 * (Y ^ 3 * Y' ^ 0)) := by
      rw [ex, ey, hX', hY']; ring
    have h0 : 0 ≤ 16 * (-x ^ 3 + x ^ 2 * y - x ^ 2 - x * y + 2 * x + y ^ 2 - 3 * y
      + 2) := by rw [h]; positivity
    linarith
  have r20 : 0 ≤ -x * y + x - 2 * y + 1 := by
    have h : 16 * (-x * y + x - 2 * y + 1) =
        X ^ 0 * X' ^ 3 * (16 * (Y ^ 0 * Y' ^ 3) + 32 * (Y ^ 1 * Y' ^ 2) + 16 * (Y ^ 2 * Y' ^ 1))
        + X ^ 1 * X' ^ 2 * (64 * (Y ^ 0 * Y' ^ 3) + 128 * (Y ^ 1 * Y' ^ 2)
          + 68 * (Y ^ 2 * Y' ^ 1) + 4 * (Y ^ 3 * Y' ^ 0))
        + X ^ 2 * X' ^ 1 * (80 * (Y ^ 0 * Y' ^ 3) + 160 * (Y ^ 1 * Y' ^ 2)
          + 88 * (Y ^ 2 * Y' ^ 1) + 8 * (Y ^ 3 * Y' ^ 0))
        + X ^ 3 * X' ^ 0 * (32 * (Y ^ 0 * Y' ^ 3) + 64 * (Y ^ 1 * Y' ^ 2)
          + 36 * (Y ^ 2 * Y' ^ 1) + 4 * (Y ^ 3 * Y' ^ 0)) := by
      rw [ex, ey, hX', hY']; ring
    have h0 : 0 ≤ 16 * (-x * y + x - 2 * y + 1) := by rw [h]; positivity
    linarith
  have r21 : 0 ≤ -x ^ 3 + x ^ 2 * y - x ^ 2 - 3 * x * y + 2 * x + 3 * y ^ 2 - 5 * y + 2 := by
    have h : 16 * (-x ^ 3 + x ^ 2 * y - x ^ 2 - 3 * x * y + 2 * x + 3 * y ^ 2 - 5 * y + 2) =
        X ^ 0 * X' ^ 3 * (32 * (Y ^ 0 * Y' ^ 3) + 56 * (Y ^ 1 * Y' ^ 2) + 28 * (Y ^ 2 * Y' ^ 1)
          + 4 * (Y ^ 3 * Y' ^ 0))
        + X ^ 1 * X' ^ 2 * (128 * (Y ^ 0 * Y' ^ 3) + 224 * (Y ^ 1 * Y' ^ 2)
          + 112 * (Y ^ 2 * Y' ^ 1) + 16 * (Y ^ 3 * Y' ^ 0))
        + X ^ 2 * X' ^ 1 * (144 * (Y ^ 0 * Y' ^ 3) + 256 * (Y ^ 1 * Y' ^ 2)
          + 128 * (Y ^ 2 * Y' ^ 1) + 18 * (Y ^ 3 * Y' ^ 0))
        + X ^ 3 * X' ^ 0 * (32 * (Y ^ 0 * Y' ^ 3) + 64 * (Y ^ 1 * Y' ^ 2)
          + 32 * (Y ^ 2 * Y' ^ 1) + 4 * (Y ^ 3 * Y' ^ 0)) := by
      rw [ex, ey, hX', hY']; ring
    have h0 : 0 ≤ 16 * (-x ^ 3 + x ^ 2 * y - x ^ 2 - 3 * x * y + 2 * x + 3 * y ^ 2 - 5 * y
      + 2) := by rw [h]; positivity
    linarith
  have r22 : 0 ≤ -x ^ 3 + x ^ 2 * y - x ^ 2 + x * y ^ 2 - 2 * x * y + x - y ^ 3
    + 3 * y ^ 2 - 3 * y + 1 := by
    have h : 16 * (-x ^ 3 + x ^ 2 * y - x ^ 2 + x * y ^ 2 - 2 * x * y + x - y ^ 3
      + 3 * y ^ 2 - 3 * y + 1) =
        X ^ 0 * X' ^ 3 * (16 * (Y ^ 0 * Y' ^ 3) + 24 * (Y ^ 1 * Y' ^ 2) + 12 * (Y ^ 2 * Y' ^ 1)
          + 2 * (Y ^ 3 * Y' ^ 0))
        + X ^ 1 * X' ^ 2 * (64 * (Y ^ 0 * Y' ^ 3) + 96 * (Y ^ 1 * Y' ^ 2)
          + 48 * (Y ^ 2 * Y' ^ 1) + 8 * (Y ^ 3 * Y' ^ 0))
        + X ^ 2 * X' ^ 1 * (64 * (Y ^ 0 * Y' ^ 3) + 96 * (Y ^ 1 * Y' ^ 2)
          + 48 * (Y ^ 2 * Y' ^ 1) + 8 * (Y ^ 3 * Y' ^ 0)) := by
      rw [ex, ey, hX', hY']; ring
    have h0 : 0 ≤ 16 * (-x ^ 3 + x ^ 2 * y - x ^ 2 + x * y ^ 2 - 2 * x * y + x - y ^ 3
      + 3 * y ^ 2 - 3 * y + 1) := by rw [h]; positivity
    linarith
  have h : certZ x y u w =
      (x + 1) * (u ^ 0 * (1 - u) ^ 2 * (w ^ 0 * (1 - w) ^ 2))
      + (2 * x + 2) * (u ^ 0 * (1 - u) ^ 2 * (w ^ 1 * (1 - w) ^ 1))
      + (x + 1) * (u ^ 0 * (1 - u) ^ 2 * (w ^ 2 * (1 - w) ^ 0))
      + (-x * y + 2 * x - 2 * y + 2) * (u ^ 1 * (1 - u) ^ 1 * (w ^ 0 * (1 - w) ^ 2))
      + (-x ^ 3 + x ^ 2 * y - x ^ 2 - 2 * x * y + 4 * x + y ^ 2 - 5 * y
        + 4) * (u ^ 1 * (1 - u) ^ 1 * (w ^ 1 * (1 - w) ^ 1))
      + (-x ^ 3 + x ^ 2 * y - x ^ 2 - x * y + 2 * x + y ^ 2 - 3 * y
        + 2) * (u ^ 1 * (1 - u) ^ 1 * (w ^ 2 * (1 - w) ^ 0))
      + (-x * y + x - 2 * y + 1) * (u ^ 2 * (1 - u) ^ 0 * (w ^ 0 * (1 - w) ^ 2))
      + (-x ^ 3 + x ^ 2 * y - x ^ 2 - 3 * x * y + 2 * x + 3 * y ^ 2 - 5 * y
        + 2) * (u ^ 2 * (1 - u) ^ 0 * (w ^ 1 * (1 - w) ^ 1))
      + (-x ^ 3 + x ^ 2 * y - x ^ 2 + x * y ^ 2 - 2 * x * y + x - y ^ 3 + 3 * y ^ 2 - 3 * y
        + 1) * (u ^ 2 * (1 - u) ^ 0 * (w ^ 2 * (1 - w) ^ 0)) := by
    rw [certZ]; ring
  rw [h]; positivity

/-- **The fixed-product inequality** for the clipped rate, cleared of denominators. -/
theorem fixed_product (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) {Q u w : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ b * (b - a)) (hQ1 : Q ≤ 1 - b) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) :
    (1 - a + (a * (1 - b) - Q) * w) * (1 - a * b - Q * u) * (1 - a + a * (1 - b) * u - Q * (w * u))
        * ((1 - a + (a * (1 - b) - Q) * (w * u)) + (1 - a * b - Q * (w * u)))
      ≤ (1 - a + (a * (1 - b) - Q) * (w * u)) * (1 - a * b - Q * (w * u))
        * ((1 - a + (a * (1 - b) - Q) * w) * (1 - a * b - Q * u)
          + (1 - a + (a * (1 - b) - Q) * u) * (1 - a * b - Q * w)) := by
  have hA : 0 < 1 - a := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (1 - b) / (1 - a) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Q / (1 - a) := ⟨_, rfl⟩
  have es : (1 - a) * s = 1 - b := by rw [hs, mul_div_cancel₀ _ hA.ne']
  have ey : (1 - a) * y = Q := by rw [hy, mul_div_cancel₀ _ hA.ne']
  have hs0 : 0 ≤ s := hs ▸ div_nonneg (by linarith) hA.le
  have hy0 : 0 ≤ y := hy ▸ div_nonneg hQ0 hA.le
  have hys : y ≤ s := le_of_mul_le_mul_left (by rw [es, ey]; exact hQ1) hA
  have hy1 : y ≤ 1 - s := by
    refine le_of_mul_le_mul_left ?_ hA
    rw [mul_sub, es, ey]
    nlinarith [mul_nonneg (sub_nonneg.2 hb1.le) (sub_nonneg.2 hab.le)]
  have hx1 : a * s ≤ 1 - y := by nlinarith [mul_nonneg hA.le hs0]
  have hZ := cert_Z (mul_nonneg ha0 hs0) hx1 hy0 (by linarith) hu0 hu1 hw0 hw1
  have h := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hA.le 4)
    (mul_nonneg ha0 hs0)) (sub_nonneg.2 hu1)) (sub_nonneg.2 hw1)) hZ
  have eb : 1 - a * b = (1 - a) * (1 + a * s) := by linear_combination (-a) * es
  rw [← sub_nonneg]
  refine h.trans_eq ?_
  rw [eb, ← es, ← ey, certZ]; ring

/-- **The first-step inequality** `(T2)`: the probability that the first bank precedes the second,
times the cost weight of a pair, is at most `C (1 - q w u)`. -/
theorem first_step (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) {u w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    clippedRate a b w / (clippedRate a b w + clippedRate a b u)
        * (1 - a + (a * (1 - b) - b * (b - a) * w) * u)
      ≤ twoBankConst a b * (1 - b * (b - a) * (w * u)) := by
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have hV : 0 < 1 - b ^ 2 := by nlinarith
  have hA : 0 < 1 - a := by linarith
  have hB : 0 < 1 - a * b := by nlinarith
  have hQ0 := clip_nonneg ha0 hab hb1
  have hQ := min_le_left (b * (b - a)) (1 - b)
  have hQ1 := min_le_right (b * (b - a)) (1 - b)
  have hp0 : 0 ≤ w * u := mul_nonneg hw0 hu0
  have hp1 : w * u ≤ 1 := (mul_le_of_le_one_left hu0 hw1).trans hu1
  have hTw := clippedRate_ge ha0 hab hb1 hw0 hw1
  have hTw0 := clippedRate_pos ha0 hab hb1 hw0 hw1
  have hTu0 := clippedRate_pos ha0 hab hb1 hu0 hu1
  have hTu1 := (clippedRate_slack ha0 hab hb1 hu1).1
  have hC3 := three_le_const ha0 hab hb1
  -- the probability is at least the phase-III value
  have hP : (1 - a) * (1 - a * b) / ((1 - a) + (1 - a * b))
      ≤ clippedRate a b w / (clippedRate a b w + clippedRate a b u) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    rw [div_le_iff₀ hB] at hTw
    have h1 : (1 - a) * clippedRate a b u ≤ 1 - a := mul_le_of_le_one_right hA.le hTu1
    have h2 : 1 - a * b ≤ 1 := by nlinarith
    have h3 : (1 - a) * (1 - a * b) * clippedRate a b u ≤ clippedRate a b w * (1 - a * b) := by
      nlinarith
    have h4 : (1 - a) * (1 - a * b) * clippedRate a b w ≤ clippedRate a b w * (1 - a) := by
      nlinarith [mul_pos hTw0 hA]
    nlinarith
  set P := clippedRate a b w / (clippedRate a b w + clippedRate a b u) with hPdef
  -- the fixed-product inequality with the clipped discount
  have hF : P * (1 - a + a * (1 - b) * u - min (b * (b - a)) (1 - b) * (w * u))
      ≤ twoBankConst a b * (1 - min (b * (b - a)) (1 - b) * (w * u)) := by
    have hfix := fixed_product ha0 hab hb1 hQ0 hQ hQ1 hu0 hu1 hw0 hw1
    have hEw := hV.trans_le (clip_den (a := a) hQ0 hQ hw1)
    have hEu := hV.trans_le (clip_den (a := a) hQ0 hQ hu1)
    have hEp := hV.trans_le (clip_den (a := a) hQ0 hQ hp1)
    have hNw := clip_num hb1 hb0 hQ hw0 hw1 hab
    have hNu := clip_num hb1 hb0 hQ hu0 hu1 hab
    have hNp := clip_num hb1 hb0 hQ hp0 hp1 hab
    have hCp : (1 - a + (a * (1 - b) - min (b * (b - a)) (1 - b)) * (w * u))
        * (1 - a * b - min (b * (b - a)) (1 - b) * (w * u))
        ≤ twoBankConst a b * (1 - min (b * (b - a)) (1 - b) * (w * u))
          * ((1 - a + (a * (1 - b) - min (b * (b - a)) (1 - b)) * (w * u))
            + (1 - a * b - min (b * (b - a)) (1 - b) * (w * u))) := by
      rcases le_or_gt (b * (b - a)) (1 - b) with h | h
      · rw [min_eq_left h]
        have := pair_le_const ha0 hab hb1 hp0 hp1
        linarith
      · rw [min_eq_right h.le, const_of_clip ha0 hab h, div_mul_eq_mul_div,
          div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        have h1 : 0 ≤ 1 - (1 - b) * (w * u) := by nlinarith
        have h2 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA.le hA.le) h1)
          (mul_nonneg (sub_nonneg.2 hb1.le) hp0)) (mul_nonneg ha0 hb0)
        nlinarith
    have hPe : P = (1 - a + (a * (1 - b) - min (b * (b - a)) (1 - b)) * w)
          * (1 - a * b - min (b * (b - a)) (1 - b) * u)
        / ((1 - a + (a * (1 - b) - min (b * (b - a)) (1 - b)) * w)
            * (1 - a * b - min (b * (b - a)) (1 - b) * u)
          + (1 - a + (a * (1 - b) - min (b * (b - a)) (1 - b)) * u)
            * (1 - a * b - min (b * (b - a)) (1 - b) * w)) := by
      rw [hPdef, clippedRate, clippedRate, div_add_div _ _ hEw.ne' hEu.ne', div_div_eq_mul_div]
      field_simp
    rw [hPe]
    set Q := min (b * (b - a)) (1 - b)
    set Nw := 1 - a + (a * (1 - b) - Q) * w
    set Nu := 1 - a + (a * (1 - b) - Q) * u
    set Np := 1 - a + (a * (1 - b) - Q) * (w * u)
    set Ew := 1 - a * b - Q * w
    set Eu := 1 - a * b - Q * u
    set Ep := 1 - a * b - Q * (w * u)
    have hden : 0 < Nw * Eu + Nu * Ew := add_pos (mul_pos hNw hEu) (mul_pos hNu hEw)
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    refine le_of_mul_le_mul_right ?_ (add_pos hNp hEp)
    refine hfix.trans ?_
    have := mul_le_mul_of_nonneg_right hCp hden.le
    linarith
  rcases le_or_gt (b * (b - a)) (1 - b) with h | h
  · rw [min_eq_left h] at hF
    refine le_trans (le_of_eq ?_) hF
    ring
  · have hC := const_of_clip ha0 hab h
    rw [← hC] at hP
    rw [min_eq_right h.le] at hF
    have := mul_le_mul_of_nonneg_right hP (mul_nonneg (sub_nonneg.2 h.le) hp0)
    nlinarith

/-! ### The potential -/

/-- The two-level potential `K = max ρ (G w + (b - a) w C H / I)`, where `ρ = (b - a) / b`,
`G w = 1 - a - (b - a) w`, `w` is the ratio of the target bank and `I` its rate. -/
noncomputable def pot (a b C w I H : ℝ) : ℝ :=
  max ((b - a) / b) (1 - a - (b - a) * w + (b - a) * w * C * H / I)

/-- The potential absorbs a return to the target bank. -/
theorem pot_return {C w I H : ℝ} (hI : 0 < I) (hH : 0 < H) :
    I / H * (1 - a - (b - a) * w) + (b - a) * w * C ≤ I / H * pot a b C w I H := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos hI hH).le)
  field_simp

/-- The potential absorbs a revisit of a bank already seen. -/
theorem pot_revisit (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) {C w I H z : ℝ}
    (hz1 : z ≤ 1) :
    (b - a) / b * (1 - a - (b - a) * z) + b * z * pot a b C w I H ≤ pot a b C w I H := by
  have hb0 : 0 < b := ha0.trans_lt hab
  have hK : (b - a) / b ≤ pot a b C w I H := le_max_left _ _
  have hρ : 0 ≤ (b - a) / b := div_nonneg (by linarith) hb0.le
  have h1 : 0 ≤ 1 - b * z := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right hK h1
  have h3 := mul_nonneg hρ (mul_nonneg ha0 (sub_nonneg.2 hz1))
  nlinarith

/-- The potential absorbs a visit of a fresh bank. No case distinction on the phase is needed. -/
theorem pot_fresh (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) {C w I W t z : ℝ} (hC : 0 ≤ C)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hI0 : 0 < I) (hI1 : I ≤ 1) (hW : (1 - a) / (1 - a * b) ≤ W)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hts : (1 - t) * (1 + b) ≤ a * (1 - z))
    (hz1 : z ≤ 1) :
    I / (I + W + t) * ((1 - a - (b - a) * z) * ((b - a) / b + (1 - (b - a) / b) * (t / (W + t)))
        + b * z * pot a b C w I (I + W + t)) ≤ I / (I + W) * pot a b C w I (I + W) := by
  have hb0 : 0 < b := ha0.trans_lt hab
  have hA : 0 < 1 - a := by linarith
  have hB : 0 < 1 - a * b := by nlinarith
  have hW0 : 0 < W := (div_pos hA hB).trans_le hW
  have hWb : 1 ≤ W * (1 + b) := by
    rw [div_le_iff₀ hB] at hW
    nlinarith [mul_pos hW0 hb0, mul_le_mul_of_nonneg_right hW (show 0 ≤ 1 + b by linarith)]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b - a) / b := ⟨_, rfl⟩
  have eρ : b * ρ = b - a := by rw [hρ, mul_div_cancel₀ _ hb0.ne']
  have hρ0 : 0 ≤ ρ := hρ ▸ div_nonneg (by linarith) hb0.le
  have hρ1 : ρ ≤ 1 := by nlinarith
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - a - (b - a) * w := ⟨_, rfl⟩
  have hgD : 1 - b ≤ g := by rw [hg]; nlinarith
  have hc0 : 0 ≤ (b - a) * w * C := mul_nonneg (mul_nonneg (by linarith) hw0) hC
  set K0 := pot a b C w I (I + W) with hK0
  set K1 := pot a b C w I (I + W + t) with hK1
  have hK0g : g ≤ K0 := by
    rw [hg]
    refine le_trans ?_ (le_max_right _ _)
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hc0 (by linarith)) hI0.le)
  have hK0ρ : ρ ≤ K0 := hρ ▸ le_max_left _ _
  have hK1ρ : ρ ≤ K1 := hρ ▸ le_max_left _ _
  have hK1D : 1 - b ≤ K1 := by
    refine hgD.trans ?_
    rw [hg]
    refine le_trans ?_ (le_max_right _ _)
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hc0 (by linarith)) hI0.le)
  have hH0 : 0 < I + W := by linarith
  have hH1 : 0 < I + W + t := by linarith
  -- removal of the potential
  have hrem : K1 + g * (t / (I + W)) ≤ (1 + t / (I + W)) * K0 := by
    have ht' : 0 ≤ t / (I + W) := (div_pos ht0 hH0).le
    have h1 : K1 ≤ (1 + t / (I + W)) * K0 - g * (t / (I + W)) := by
      refine max_le ?_ ?_
      · rw [← hρ]; nlinarith [mul_le_mul_of_nonneg_left hK0g ht']
      · have h2 : 1 - a - (b - a) * w + (b - a) * w * C * (I + W) / I ≤ K0 := le_max_right _ _
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + t / (I + W) by linarith)
        have h4 : (1 + t / (I + W)) * (1 - a - (b - a) * w + (b - a) * w * C * (I + W) / I)
            = (1 - a - (b - a) * w + (b - a) * w * C * (I + W + t) / I) + g * (t / (I + W)) := by
          rw [hg]; field_simp; ring
        linarith
    linarith
  -- the scalar inequality with `M = max (1 - b) ρ`
  have hM : (1 - a - (b - a) * z) * (ρ + (1 - ρ) * (t / (W + t)))
      ≤ (1 - b * z) * K1 + (1 - b) * (t / (W + 1)) := by
    obtain ⟨M, hMd⟩ : ∃ M, M = max (1 - b) ρ := ⟨_, rfl⟩
    have hMD : 1 - b ≤ M := hMd ▸ le_max_left _ _
    have hMρ : ρ ≤ M := hMd ▸ le_max_right _ _
    have hMK : M ≤ K1 := hMd ▸ max_le hK1D hK1ρ
    have h1 : 0 ≤ 1 - b * z := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hMK h1
    have hWt : 0 < W + t := by linarith
    have hW1 : 0 < W + 1 := by linarith
    have hs : t * (1 - t) / (W + 1) ≤ a * W * (1 - z) := by
      rw [div_le_iff₀ hW1]
      have h3 : t * (1 - t) ≤ 1 - t := mul_le_of_le_one_left (sub_nonneg.2 ht1) ht1
      have h4 : 1 - t ≤ W * (1 + b) * (1 - t) := le_mul_of_one_le_left (sub_nonneg.2 ht1) hWb
      have h5 := mul_le_mul_of_nonneg_left hts hW0.le
      have h6 := mul_nonneg (mul_nonneg (mul_nonneg ha0 hW0.le) (sub_nonneg.2 hz1)) hW0.le
      nlinarith
    have hMρ2 : (1 - b) * a ≤ b * (M - ρ ^ 2) := by
      have h3 := mul_le_mul_of_nonneg_right hMD (sub_nonneg.2 hρ1)
      have h4 := mul_nonneg hρ0 (sub_nonneg.2 hMρ)
      have h5 : b * (1 - ρ) = a := by linarith
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add h3 h4) hb0.le]
    have hid : (W + t) * ((1 - b * z) * M + (1 - b) * (t / (W + 1))
          - (1 - a - (b - a) * z) * (ρ + (1 - ρ) * (t / (W + t))))
        = (1 - b) * ((M - ρ) * W + M * t - t * (1 - t) / (W + 1))
          + b * (1 - z) * ((M - ρ) * t + (M - ρ ^ 2) * W) := by
      have e1 : ρ + (1 - ρ) * (t / (W + t)) = (t + ρ * W) / (W + t) := by field_simp; ring
      have e2 : a = b - b * ρ := by linarith
      rw [e1, e2]; field_simp; ring
    have hpos : 0 ≤ (W + t) * ((1 - b * z) * M + (1 - b) * (t / (W + 1))
          - (1 - a - (b - a) * z) * (ρ + (1 - ρ) * (t / (W + t)))) := by
      rw [hid]
      have hD : 0 ≤ 1 - b := sub_nonneg.2 hb1.le
      have hy : 0 ≤ 1 - z := sub_nonneg.2 hz1
      have h3 := mul_le_mul_of_nonneg_left hs hD
      have h4 := mul_nonneg hD (mul_nonneg (sub_nonneg.2 hMρ) hW0.le)
      have h5 := mul_nonneg hD (mul_nonneg (hρ0.trans hMρ) ht0.le)
      have h6 := mul_nonneg (mul_nonneg hb0.le hy) (mul_nonneg (sub_nonneg.2 hMρ) ht0.le)
      have h7 := mul_le_mul_of_nonneg_right hMρ2 (mul_nonneg hy hW0.le)
      nlinarith
    have := nonneg_of_mul_nonneg_right hpos hWt
    linarith
  rw [← hρ]
  have h1 : t / (W + 1) ≤ t / (I + W) := div_le_div_of_nonneg_left ht0.le hH0 (by linarith)
  have h2 : (1 - b) * (t / (W + 1)) ≤ g * (t / (I + W)) :=
    mul_le_mul hgD h1 (div_pos ht0 (by linarith)).le (by linarith)
  have h3 : (1 - a - (b - a) * z) * (ρ + (1 - ρ) * (t / (W + t))) + b * z * K1
      ≤ (1 + t / (I + W)) * K0 := by nlinarith
  refine (mul_le_mul_of_nonneg_left h3 (div_pos hI0 hH1).le).trans (le_of_eq ?_)
  field_simp

/-- The first step costs at most `C`. -/
theorem pot_first (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) {w u : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    clippedRate a b w / (clippedRate a b w + clippedRate a b u) * ((1 - a - (b - a) * u)
      + b * u * pot a b (twoBankConst a b) w (clippedRate a b w)
          (clippedRate a b w + clippedRate a b u)) ≤ twoBankConst a b := by
  have hb0 : 0 < b := ha0.trans_lt hab
  have hA : 0 < 1 - a := by linarith
  have hB : 0 < 1 - a * b := by nlinarith
  have hI := clippedRate_pos ha0 hab hb1 hw0 hw1
  have hI1 := (clippedRate_slack ha0 hab hb1 hw1).1
  have hu := clippedRate_ge ha0 hab hb1 hu0 hu1
  have hu' := clippedRate_pos ha0 hab hb1 hu0 hu1
  have hT2 := first_step ha0 hab hb1 hu0 hu1 hw0 hw1
  have hC3 := three_le_const ha0 hab hb1
  set I := clippedRate a b w
  set t := clippedRate a b u
  set C := twoBankConst a b
  have hP0 : 0 < I / (I + t) := div_pos hI (by linarith)
  rcases le_total (1 - a - (b - a) * w + (b - a) * w * C * (I + t) / I) ((b - a) / b) with h | h
  · rw [pot, max_eq_left h]
    have e : (1 - a - (b - a) * u) + b * u * ((b - a) / b) = 1 - a := by field_simp; ring
    rw [e]
    refine le_trans ?_ hC3
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
    rw [div_le_iff₀ hB] at hu
    have h1 := mul_le_mul_of_nonneg_left hI1 (mul_nonneg hA.le hA.le)
    have h2 := mul_le_mul_of_nonneg_left hu hA.le
    nlinarith
  · rw [pot, max_eq_right h]
    have e : I / (I + t) * ((1 - a - (b - a) * u)
        + b * u * (1 - a - (b - a) * w + (b - a) * w * C * (I + t) / I))
        = I / (I + t) * (1 - a + (a * (1 - b) - b * (b - a) * w) * u)
          + C * (b * (b - a) * (w * u)) := by
      have : I + t ≠ 0 := by linarith
      field_simp; ring
    rw [e]; linarith

/-! ### Plackett–Luce weights on orders -/

/-- The Plackett–Luce probability of the order `σ` with rates `T`. As everywhere in this
development, `σ i` is the rank of bank `i`; each bank in turn is drawn with probability proportional
to its rate among the banks of equal or later rank. `plackettLuceWeight_symm` is the same product
along the list of banks. -/
noncomputable def plackettLuceWeight {n : ℕ} (T : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i, T i / ∑ j ∈ univ.filter (fun j => σ i ≤ σ j), T j

/-- If `π k` is the bank of rank `k`, the weight is `∏ k, T (π k) / ∑ j ≥ k, T (π j)`. -/
theorem plackettLuceWeight_symm (T : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    plackettLuceWeight T π.symm = ∏ k, T (π k) / ∑ j ∈ Finset.Ici k, T (π j) := by
  rw [plackettLuceWeight, ← Equiv.prod_comp π]
  refine prod_congr rfl fun k _ => ?_
  congr 1
  rw [sum_filter, ← Equiv.sum_comp π]
  simp only [Equiv.symm_apply_apply]
  rw [← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

theorem plackettLuceWeight_nonneg {T : Fin n → ℝ} (hT : ∀ i, 0 < T i) (σ : Equiv.Perm (Fin n)) :
    0 ≤ plackettLuceWeight T σ :=
  prod_nonneg fun i _ => div_nonneg (hT i).le (sum_nonneg fun j _ => (hT j).le)

/-- The banks other than `p`, indexed by `Fin n`. -/
def others (p : Fin (n + 1)) (k : Fin n) : Fin (n + 1) := Equiv.swap 0 p k.succ

/-- The order that starts with `p` and continues with `σ` on the other banks. -/
def consOrder (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (Equiv.Perm.decomposeFin.symm (p, σ.symm)).symm

theorem consOrder_first (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) : consOrder p σ p = 0 := by
  rw [consOrder, Equiv.symm_apply_eq, Equiv.Perm.decomposeFin_symm_apply_zero]

theorem consOrder_others (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    consOrder p σ (others p k) = (σ k).succ := by
  rw [consOrder, Equiv.symm_apply_eq, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.symm_apply_apply, others]

theorem forall_others (p : Fin (n + 1)) {φ : Fin (n + 1) → Prop} :
    (∀ v, φ v) ↔ φ p ∧ ∀ k, φ (others p k) := by
  constructor
  · exact fun h => ⟨h p, fun k => h _⟩
  · rintro ⟨h0, h1⟩ v
    obtain ⟨m, rfl⟩ := (Equiv.swap 0 p).surjective v
    refine Fin.cases ?_ (fun k => h1 k) m
    simpa using h0

theorem exists_others {p v : Fin (n + 1)} (h : v ≠ p) : ∃ k, others p k = v := by
  by_contra hcon
  push Not at hcon
  exact (forall_others p (φ := fun x => x = v → x = p)).2
    ⟨fun _ => rfl, fun k hk => absurd hk (hcon k)⟩ v rfl |> h

theorem others_injective (p : Fin (n + 1)) : Function.Injective (others p) := fun _ _ h =>
  Fin.succ_injective _ ((Equiv.swap 0 p).injective h)

theorem others_ne (p : Fin (n + 1)) (k : Fin n) : others p k ≠ p := fun h => by
  have h1 := consOrder_others p 1 k
  rw [h, consOrder_first] at h1
  exact absurd h1.symm (Fin.succ_ne_zero _)

theorem sum_others (p : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    ∑ v, f v = f p + ∑ k, f (others p k) := by
  rw [← Equiv.sum_comp (Equiv.swap 0 p), Fin.sum_univ_succ]
  simp [others]

theorem prod_others (p : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    ∏ v, f v = f p * ∏ k, f (others p k) := by
  rw [← Equiv.prod_comp (Equiv.swap 0 p), Fin.prod_univ_succ]
  simp [others]

theorem weight_consOrder (T : Fin (n + 1) → ℝ) (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    plackettLuceWeight T (consOrder p σ)
      = T p / (∑ v, T v) * plackettLuceWeight (fun k => T (others p k)) σ := by
  rw [plackettLuceWeight, prod_others p, plackettLuceWeight]
  congr 1
  · simp [consOrder_first]
  · refine prod_congr rfl fun k _ => ?_
    congr 1
    rw [sum_filter, sum_others p, sum_filter]
    simp [consOrder_first, consOrder_others, Fin.succ_le_succ_iff, Fin.succ_ne_zero]

/-- First-draw decomposition of a sum over orders. -/
theorem sum_orders (T : Fin (n + 1) → ℝ) (φ : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ σ, plackettLuceWeight T σ * φ σ = ∑ p, T p / (∑ v, T v)
      * ∑ σ, plackettLuceWeight (fun k => T (others p k)) σ * φ (consOrder p σ) := by
  have h1 : ∀ m (f : Equiv.Perm (Fin m) → ℝ), ∑ σ, f σ = ∑ σ : Equiv.Perm (Fin m), f σ.symm :=
    fun m f => (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) f).symm
  rw [h1, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum, h1]
  refine sum_congr rfl fun σ _ => ?_
  have := weight_consOrder T p σ
  rw [← mul_assoc, ← this]
  rfl

/-- The weights form a probability distribution. -/
theorem sum_plackettLuceWeight {T : Fin n → ℝ} (hT : ∀ i, 0 < T i) :
    ∑ σ, plackettLuceWeight T σ = 1 := by
  induction n with
  | zero => simp [plackettLuceWeight]
  | succ n ih =>
    have h := sum_orders T fun _ => 1
    simp only [mul_one, ih fun k => hT (others _ k)] at h
    rw [h, ← sum_div]
    exact div_self (sum_pos (fun i _ => hT i) univ_nonempty).ne'

/-- The rate of a set of banks after the draw of `p`. -/
theorem sum_preimage (T : Fin (n + 1) → ℝ) {p : Fin (n + 1)} {V : Finset (Fin (n + 1))}
    (hp : p ∉ V) : ∑ k ∈ univ.filter (fun k => others p k ∈ V), T (others p k) = ∑ v ∈ V, T v := by
  have h := sum_others p fun v => if v ∈ V then T v else 0
  rw [← sum_filter, ite_eq_right hp, zero_add, ← sum_filter, filter_mem_eq_inter,
    univ_inter] at h
  exact h.symm

theorem first_consOrder {p i : Fin (n + 1)} {V : Finset (Fin (n + 1))} (hp : p ∉ V) (hi : i ≠ p)
    (σ : Equiv.Perm (Fin n)) {k : Fin n} (hk : others p k = i) :
    (∀ v ∈ V, consOrder p σ i ≤ consOrder p σ v)
      ↔ ∀ l ∈ univ.filter (fun l => others p l ∈ V), σ k ≤ σ l := by
  subst hk
  rw [forall_others p]
  simp [hp, consOrder_others, Fin.succ_le_succ_iff]

/-- Draws outside `V`, all of which contribute the same value `R`. -/
theorem sum_outside (T : Fin n → ℝ) (V : Finset (Fin n)) (R : ℝ) :
    ∑ p, T p / (∑ v, T v) * (if p ∈ V then 0 else R)
      = ((∑ v, T v) - ∑ v ∈ V, T v) / (∑ v, T v) * R := by
  have h1 : ∑ v ∈ V, T v = ∑ v, if v ∈ V then T v else 0 := by simp
  have h2 : (∑ v, T v) - ∑ v ∈ V, T v = ∑ p, if p ∈ V then 0 else T p := by
    rw [h1, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by split_ifs <;> ring
  rw [h2, sum_div, sum_mul]
  exact sum_congr rfl fun p _ => by split_ifs <;> ring

/-- **First in a set**: bank `i ∈ V` precedes the rest of `V` with probability `T i / T V`. -/
theorem prob_first {T : Fin n → ℝ} (hT : ∀ i, 0 < T i) {V : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ V) : ∑ σ, plackettLuceWeight T σ * (if ∀ v ∈ V, σ i ≤ σ v then 1 else 0)
      = T i / ∑ v ∈ V, T v := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have hV : 0 < ∑ v ∈ V, T v := sum_pos (fun v _ => hT v) ⟨i, hi⟩
    have hsum : 0 < ∑ v, T v := sum_pos (fun v _ => hT v) univ_nonempty
    have hstep : ∀ p, ∑ σ, plackettLuceWeight (fun k => T (others p k)) σ
        * (if ∀ v ∈ V, consOrder p σ i ≤ consOrder p σ v then 1 else 0)
        = (if p ∈ V then 0 else T i / ∑ v ∈ V, T v) + if p = i then 1 else 0 := by
      intro p
      by_cases hpi : p = i
      · subst hpi
        simp [hi, consOrder_first, sum_plackettLuceWeight fun k => hT (others p k)]
      obtain ⟨k, hk⟩ := exists_others (Ne.symm hpi)
      by_cases hpV : p ∈ V
      · rw [ite_eq_left hpV, ite_eq_right hpi, add_zero]
        refine sum_eq_zero fun σ _ => ?_
        rw [ite_eq_right, mul_zero]
        intro h
        have := h p hpV
        rw [← hk, consOrder_others, consOrder_first] at this
        exact absurd (Fin.le_zero_iff.1 this) (Fin.succ_ne_zero _)
      · simp only [first_consOrder hpV (Ne.symm hpi) _ hk]
        rw [ih (fun k => hT (others p k)) (by simpa [hk] using hi), sum_preimage T hpV, hk]
        simp [hpV, hpi]
    rw [sum_orders]
    simp only [hstep, mul_add, sum_add_distrib]
    rw [sum_outside]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    field_simp; ring

/-- **First and second**: bank `i ∉ V` precedes `V`, and `y ∈ V` is the first bank of `V`. -/
theorem prob_first_second {T : Fin n → ℝ} (hT : ∀ i, 0 < T i) {V : Finset (Fin n)} {i y : Fin n}
    (hi : i ∉ V) (hy : y ∈ V) : ∑ σ, plackettLuceWeight T σ
      * (if (∀ v ∈ V, σ i ≤ σ v) ∧ ∀ v ∈ V, σ y ≤ σ v then 1 else 0)
      = T i / (T i + ∑ v ∈ V, T v) * (T y / ∑ v ∈ V, T v) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have hV : 0 < ∑ v ∈ V, T v := sum_pos (fun v _ => hT v) ⟨y, hy⟩
    have hsum : 0 < ∑ v, T v := sum_pos (fun v _ => hT v) univ_nonempty
    have hiy : y ≠ i := fun h => hi (h ▸ hy)
    set R := T i / (T i + ∑ v ∈ V, T v) * (T y / ∑ v ∈ V, T v) with hR
    have hstep : ∀ p, ∑ σ, plackettLuceWeight (fun k => T (others p k)) σ
        * (if (∀ v ∈ V, consOrder p σ i ≤ consOrder p σ v)
            ∧ ∀ v ∈ V, consOrder p σ y ≤ consOrder p σ v then 1 else 0)
        = (if p ∈ V then 0 else R) + if p = i then T y / (∑ v ∈ V, T v) - R else 0 := by
      intro p
      by_cases hpV : p ∈ V
      · have hpi : p ≠ i := fun h => hi (h ▸ hpV)
        obtain ⟨k, hk⟩ := exists_others (Ne.symm hpi)
        rw [ite_eq_left hpV, ite_eq_right hpi, add_zero]
        refine sum_eq_zero fun σ _ => ?_
        rw [ite_eq_right, mul_zero]
        intro h
        have := h.1 p hpV
        rw [← hk, consOrder_others, consOrder_first] at this
        exact absurd (Fin.le_zero_iff.1 this) (Fin.succ_ne_zero _)
      have hpy : y ≠ p := fun h => hpV (h ▸ hy)
      obtain ⟨l, hl⟩ := exists_others hpy
      have hl' : l ∈ univ.filter (fun k => others p k ∈ V) := by simpa [hl] using hy
      by_cases hpi : p = i
      · subst hpi
        have h1 : ∀ σ : Equiv.Perm (Fin n), ((∀ v ∈ V, consOrder p σ p ≤ consOrder p σ v)
            ∧ ∀ v ∈ V, consOrder p σ y ≤ consOrder p σ v)
            ↔ ∀ m ∈ univ.filter (fun k => others p k ∈ V), σ l ≤ σ m := fun σ => by
          rw [first_consOrder hpV hpy σ hl]
          exact and_iff_right fun v _ => by rw [consOrder_first]; exact Fin.zero_le _
        simp only [h1]
        rw [prob_first (fun k => hT (others p k)) hl', sum_preimage T hpV, hl]
        simp [hpV]
      · obtain ⟨k, hk⟩ := exists_others (Ne.symm hpi)
        simp only [first_consOrder hpV (Ne.symm hpi) _ hk, first_consOrder hpV hpy _ hl]
        rw [ih (fun k => hT (others p k)) (by simpa [hk] using hi) hl', sum_preimage T hpV, hk, hl]
        simp [hpV, hpi, hR]
    rw [sum_orders]
    simp only [hstep, mul_add, sum_add_distrib]
    rw [sum_outside]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    have := hT i
    have h3 : T i + ∑ v ∈ V, T v ≠ 0 := by linarith
    rw [hR]
    field_simp; ring

/-! ### Componentwise reversal of the record walk -/

/-- Backward update of a multiplier: the value at rank `t` after a visit of a bank of rank `m`. -/
def upd (b δ : ℝ) (M : ℕ → ℝ) (m t : ℕ) : ℝ := if t < m then b * M t else δ * M m

/-- Score of `T` steps of the backward walk from `x`, with multiplier `M` as a function of rank. -/
noncomputable def back (a b : ℝ) (σ : Equiv.Perm (Fin n)) : ℕ → (ℕ → ℝ) → Fin n → ℝ
  | 0, _, _ => 0
  | T + 1, M, x => ∑ y, U.Q x y *
      (U.k a b y * M (σ y) + back a b σ T (upd b (b - a) M (σ y)) y)

/-- Receipts missing at `x` when the banks of rank at least `m` default. -/
noncomputable def gap (a b : ℝ) (σ : Equiv.Perm (Fin n)) (m : ℕ) (x : Fin n) : ℝ :=
  U.inflow (U.short a b (Network.tail σ m) (U.sStar a b σ)) x

theorem gap_self (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (y : Fin n) :
    U.gap a b σ (σ y) y = U.sStar a b σ y := by
  rw [gap, Network.tail_eq_suffix, ← U.sStar_eq ha0 hb0 hb1]

theorem gap_rec (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n)) (m : ℕ) (x : Fin n) :
    U.gap a b σ m x = ∑ y, U.Q x y * (if m ≤ (σ y : ℕ) then
      U.k a b y - a * U.sStar a b σ y + b * U.gap a b σ m y else 0) := by
  rw [gap, inflow]
  refine sum_congr rfl fun y _ => ?_
  congr 1
  split_ifs with h
  · exact U.short_on hb0 hb1 _ (by simpa [Network.tail] using h)
  · exact U.short_off hb0 hb1 _ (by simpa [Network.tail] using h)

/-- Increment of a multiplier at rank `m`. -/
def jump (M : ℕ → ℝ) (m : ℕ) : ℝ := M m - if m = 0 then 0 else M (m - 1)

theorem sum_jump (M : ℕ → ℝ) (t : ℕ) : ∑ m ∈ range (t + 1), jump M m = M t := by
  induction t with
  | zero => simp [jump]
  | succ t ih => rw [sum_range_succ, ih, jump]; simp

theorem jump_upd (M : ℕ → ℝ) (r m : ℕ) : jump (upd b (b - a) M r) m
    = (if m ≤ r then b * jump M m else 0) - if m = r then a * M r else 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp [jump, upd]; ring
    · simp [jump, upd, hr, hr.ne]
  · rcases lt_trichotomy m r with h | h | h
    · simp only [jump, upd, h, h.le, h.ne, hm.ne', show m - 1 < r by omega, ite_true, ite_false]
      ring
    · subst h
      simp only [jump, upd, lt_irrefl, le_refl, hm.ne', show m - 1 < m by omega, ite_true,
        ite_false]
      ring
    · simp only [jump, upd, h.ne', not_lt.2 h.le, not_le.2 h, hm.ne',
        show ¬ m - 1 < r by omega, ite_false]
      ring

/-- The infinite-horizon backward score, written with the increments of the multiplier. -/
noncomputable def backLim (a b : ℝ) (σ : Equiv.Perm (Fin n)) (M : ℕ → ℝ) (x : Fin n) : ℝ :=
  ∑ m ∈ range n, jump M m * U.gap a b σ m x

theorem backLim_rec (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n))
    (M : ℕ → ℝ) (x : Fin n) : U.backLim a b σ M x = ∑ y, U.Q x y *
      (U.k a b y * M (σ y) + U.backLim a b σ (upd b (b - a) M (σ y)) y) := by
  have h1 : U.backLim a b σ M x = ∑ y, U.Q x y * ∑ m ∈ range n, jump M m *
      (if m ≤ (σ y : ℕ) then U.k a b y - a * U.sStar a b σ y + b * U.gap a b σ m y else 0) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [U.gap_rec hb0 hb1, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  rw [h1]
  refine sum_congr rfl fun y _ => ?_
  congr 1
  have h2 : ∑ m ∈ range n, (if m ≤ (σ y : ℕ) then jump M m else 0) = M (σ y) := by
    rw [← sum_filter, ← sum_jump M (σ y)]
    refine sum_congr ?_ fun _ _ => rfl
    ext m; have := (σ y).isLt; simp only [mem_filter, mem_range]; omega
  have h3 : U.backLim a b σ (upd b (b - a) M (σ y)) y
      = ∑ m ∈ range n, (if m ≤ (σ y : ℕ) then b * jump M m else 0) * U.gap a b σ m y
        - a * M (σ y) * U.sStar a b σ y := by
    rw [backLim, ← U.gap_self ha0 hb0 hb1 σ y]
    simp only [jump_upd, sub_mul, sum_sub_distrib]
    congr 1
    simp [ite_mul, sum_ite_eq']
  rw [h3]
  have h4 : ∀ m, jump M m * (if m ≤ (σ y : ℕ) then U.k a b y - a * U.sStar a b σ y
        + b * U.gap a b σ m y else 0)
      = (U.k a b y - a * U.sStar a b σ y) * (if m ≤ (σ y : ℕ) then jump M m else 0)
        + (if m ≤ (σ y : ℕ) then b * jump M m else 0) * U.gap a b σ m y := fun m => by
    split_ifs <;> ring
  simp only [h4, sum_add_distrib]
  rw [← mul_sum, h2]; ring

/-- Mass of the backward walk. -/
noncomputable def mass : ℕ → Fin n → ℝ
  | 0, _ => 1
  | T + 1, x => ∑ y, U.Q x y * mass T y

theorem mass_bounds (T : ℕ) : (∀ x, 0 ≤ U.mass T x) ∧ ∑ x, U.mass T x ≤ n := by
  induction T with
  | zero => simp [mass]
  | succ T ih =>
    refine ⟨fun x => sum_nonneg fun y _ => mul_nonneg (U.Q_nonneg x y) (ih.1 y), ?_⟩
    simp only [mass]
    rw [sum_comm]
    refine le_trans (sum_le_sum fun y _ => ?_) ih.2
    rw [← sum_mul]
    exact mul_le_of_le_one_left (ih.1 y) (U.Q_col_le y)

/-- The finite-horizon backward scores converge. -/
theorem tendsto_back (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n))
    {M : ℕ → ℝ} {B : ℝ} (hM : ∀ t, |M t| ≤ B) (x : Fin n) :
    Tendsto (fun T => U.back a b σ T M x) atTop (𝓝 (U.backLim a b σ M x)) := by
  have hb0 : 0 ≤ b := ha0.trans hab
  set K := ∑ x, ∑ m ∈ range n, 2 * |U.gap a b σ m x| with hK
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hlim : ∀ (M : ℕ → ℝ) (B : ℝ), (∀ t, |M t| ≤ B) → ∀ x, |U.backLim a b σ M x| ≤ B * K := by
    intro M B hM x
    have hB : 0 ≤ B := (abs_nonneg _).trans (hM 0)
    have h1 : ∀ m, |jump M m| ≤ 2 * B := fun m => by
      rw [jump]
      refine (abs_sub _ _).trans ?_
      have h2 : |if m = 0 then 0 else M (m - 1)| ≤ B := by
        split_ifs
        · simpa using hB
        · exact hM _
      linarith [hM m]
    have h3 : |U.backLim a b σ M x| ≤ B * ∑ m ∈ range n, 2 * |U.gap a b σ m x| := by
      rw [backLim, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
      rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_right (h1 m) (abs_nonneg (U.gap a b σ m x))]
    exact h3.trans (mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun x => ∑ m ∈ range n, 2 * |U.gap a b σ m x|)
      (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ x)) hB)
  have herr : ∀ (T : ℕ) (M : ℕ → ℝ) (B : ℝ), (∀ t, |M t| ≤ B) → ∀ x,
      |U.back a b σ T M x - U.backLim a b σ M x| ≤ b ^ T * (B * K) * U.mass T x := by
    intro T
    induction T with
    | zero => intro M B hM x; simpa [back, mass] using hlim M B hM x
    | succ T ih =>
      intro M B hM x
      have hB : 0 ≤ B := (abs_nonneg _).trans (hM 0)
      rw [U.backLim_rec ha0 hb0 hb1, back, ← sum_sub_distrib, mass, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      have hupd : ∀ t, |upd b (b - a) M (σ y) t| ≤ b * B := fun t => by
        rw [upd]
        split_ifs
        · rw [abs_mul, abs_of_nonneg hb0]; exact mul_le_mul_of_nonneg_left (hM _) hb0
        · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hab)]
          exact mul_le_mul (by linarith) (hM _) (abs_nonneg _) hb0
      rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_nonneg (U.Q_nonneg x y)]
      refine (mul_le_mul_of_nonneg_left (ih _ _ hupd y) (U.Q_nonneg x y)).trans (le_of_eq ?_)
      ring
  have hB : 0 ≤ B := (abs_nonneg _).trans (hM 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun T => b ^ T * (B * K * n)) (fun T => ?_) ?_
  · refine (herr T M B hM x).trans ?_
    have h1 := U.mass_bounds T
    have h2 : U.mass T x ≤ n := (single_le_sum (fun y _ => h1.1 y) (mem_univ x)).trans h1.2
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg hb0 T) (mul_nonneg hB hK0))
    linarith
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).mul_const (B * K * n)

/-- **Componentwise reversal.** The injection of bank `i` in the order `σ` is the limit of the
backward scores that start at `i` with the indicator of the ranks at or after `i`. -/
theorem tendsto_back_sStar (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : Tendsto (fun T => U.back a b σ T (fun t => if (σ i : ℕ) ≤ t then 1 else 0) i)
      atTop (𝓝 (U.sStar a b σ i)) := by
  have h := U.tendsto_back ha0 hab hb1 σ (M := fun t => if (σ i : ℕ) ≤ t then 1 else 0) (B := 1)
    (fun t => by split_ifs <;> simp) i
  have hj : ∀ m, jump (fun t => if (σ i : ℕ) ≤ t then (1 : ℝ) else 0) m
      = if m = (σ i : ℕ) then 1 else 0 := by
    intro m
    rw [jump]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [eq_comm]
    · rcases lt_trichotomy m (σ i : ℕ) with h | h | h
      · simp [hm.ne', h.ne, not_le.2 h, show ¬ (σ i : ℕ) ≤ m - 1 by omega]
      · simp [h, show ¬ (σ i : ℕ) ≤ (σ i : ℕ) - 1 by omega]
      · simp [hm.ne', h.ne', h.le, show (σ i : ℕ) ≤ m - 1 by omega]
  have e : U.backLim a b σ (fun t => if (σ i : ℕ) ≤ t then 1 else 0) i = U.sStar a b σ i := by
    rw [backLim]
    simp only [hj, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, (σ i).isLt, ite_true]
    exact U.gap_self ha0 (ha0.trans hab) hb1 σ i
  rwa [e] at h

theorem IsReduced.k_nonneg {U : OpenNetwork n} (hU : U.IsReduced) (hab : a ≤ b) (hb1 : b ≤ 1)
    (y : Fin n) : 0 ≤ U.k a b y := by
  rw [k]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 (hU.r_le_c y)),
    mul_nonneg (sub_nonneg.2 hb1) (U.c_nonneg y)]

theorem back_mono (hU : U.IsReduced) (hb0 : 0 ≤ b) (hab : a ≤ b) (hb1 : b ≤ 1)
    (σ : Equiv.Perm (Fin n)) (T : ℕ) {M M' : ℕ → ℝ} (h : ∀ t, M t ≤ M' t) (x : Fin n) :
    U.back a b σ T M x ≤ U.back a b σ T M' x := by
  induction T generalizing M M' x with
  | zero => exact le_rfl
  | succ T ih =>
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (h _) (hU.k_nonneg hab hb1 y)) (ih (fun t => ?_) y))
      (U.Q_nonneg x y)
    simp only [upd]
    split_ifs
    exacts [mul_le_mul_of_nonneg_left (h _) hb0,
      mul_le_mul_of_nonneg_left (h _) (sub_nonneg.2 hab)]

theorem back_smul (σ : Equiv.Perm (Fin n)) (T : ℕ) (s : ℝ) (M : ℕ → ℝ) (x : Fin n) :
    U.back a b σ T (fun t => s * M t) x = s * U.back a b σ T M x := by
  induction T generalizing M x with
  | zero => simp [back]
  | succ T ih =>
    simp only [back, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have : upd b (b - a) (fun t => s * M t) (σ y) = fun t => s * upd b (b - a) M (σ y) t := by
      funext t; simp only [upd]; split_ifs <;> ring
    rw [this, ih]; ring

/-! ### The two-level multiplier and the potential argument -/

/-- The two-level multiplier when the banks of `V` have been visited since the last visit of `i`. It
vanishes unless `i` precedes `V`. It is `1` from the rank of `i` to the first rank of `V`, and `ρ`
from there on. -/
noncomputable def lev (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) (V : Finset (Fin n)) (t : ℕ) :
    ℝ :=
  if (∀ v ∈ V, σ i < σ v) ∧ (σ i : ℕ) ≤ t then (if ∀ v ∈ V, t < (σ v : ℕ) then 1 else ρ) else 0

section Level

variable {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (σ : Equiv.Perm (Fin n)) {i y : Fin n}
  (V : Finset (Fin n))

include hρ0

theorem lev_nonneg (t : ℕ) : 0 ≤ lev ρ σ i V t := by
  unfold lev; split_ifs
  exacts [zero_le_one, hρ0, le_rfl]

omit hρ0 in
include hρ1 in
theorem lev_le_one (t : ℕ) : lev ρ σ i V t ≤ 1 := by
  unfold lev; split_ifs
  exacts [le_rfl, hρ1, zero_le_one]

include hρ1

omit hρ0 in
/-- A return to `i` restarts the multiplier. -/
theorem upd_return {δ : ℝ} (hδ : 0 ≤ δ) (t : ℕ) :
    upd b δ (lev ρ σ i V) (σ i) t ≤ δ * lev ρ σ i ∅ t := by
  rw [upd]
  split_ifs with h
  · simp [lev, not_le.2 h]
  · have : lev ρ σ i ∅ t = 1 := by simp [lev, not_lt.1 h]
    rw [this]; exact mul_le_mul_of_nonneg_left (lev_le_one hρ1 σ V _) hδ

/-- A visit of another bank keeps the two-level shape. -/
theorem upd_visit (hb0 : 0 ≤ b) {δ : ℝ} (hδ : b * ρ = δ) (hy : y ≠ i) (t : ℕ) :
    upd b δ (lev ρ σ i V) (σ y) t ≤ b * lev ρ σ i (insert y V) t := by
  have hR := mul_nonneg hb0 (lev_nonneg hρ0 σ (i := i) (insert y V) t)
  have hδ0 : 0 ≤ δ := hδ ▸ mul_nonneg hb0 hρ0
  by_cases hV : ∀ v ∈ V, σ i < σ v
  swap
  · have h0 : ∀ s, lev ρ σ i V s = 0 := fun s => by simp only [lev, hV, false_and, ite_false]
    simpa [upd, h0] using hR
  rcases lt_or_gt_of_ne (fun h => hy (σ.injective h)) with hyi | hyi
  · have h0 : ∀ s, s ≤ (σ y : ℕ) → lev ρ σ i V s = 0 := fun s hs => by
      have : ¬ (σ i : ℕ) ≤ s := by have : (σ y : ℕ) < σ i := hyi; omega
      simp only [lev, this, and_false, ite_false]
    rw [upd, h0 _ le_rfl]
    split_ifs with h
    · rw [h0 _ h.le]; simpa using hR
    · simpa using hR
  have hV' : ∀ v ∈ insert y V, σ i < σ v := by simpa using ⟨hyi, hV⟩
  rw [upd]
  split_ifs with h
  · refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hb0
    simp [lev, hyi, h]
  · have h1 : (σ i : ℕ) ≤ t := (show (σ i : ℕ) < σ y from hyi).le.trans (not_lt.1 h)
    have h2 : lev ρ σ i (insert y V) t = ρ := by
      rw [lev, ite_eq_left ⟨hV', h1⟩, ite_eq_right]
      exact fun h3 => h (h3 y (mem_insert_self y V))
    rw [h2, hδ]
    exact mul_le_of_le_one_right hδ0 (lev_le_one hρ1 σ V _)

omit hρ0 hρ1

theorem lev_at_self : lev ρ σ i V (σ i) = if ∀ v ∈ V, σ i < σ v then 1 else 0 := by
  by_cases h : ∀ v ∈ V, σ i < σ v
  · have h' : ∀ v ∈ V, (σ i : ℕ) < (σ v : ℕ) := h
    rw [lev, ite_eq_left ⟨h, le_rfl⟩, ite_eq_left h', ite_eq_left h]
  · simp only [lev, h, false_and, ite_false]

theorem lev_at_mem (hy : y ∈ V) :
    lev ρ σ i V (σ y) = ρ * if ∀ v ∈ V, σ i < σ v then 1 else 0 := by
  by_cases h : ∀ v ∈ V, σ i < σ v
  · have h1 : (σ i : ℕ) ≤ σ y := (h y hy).le
    rw [lev, ite_eq_left ⟨h, h1⟩, ite_eq_left h, ite_eq_right (fun h2 => lt_irrefl _ (h2 y hy)),
      mul_one]
  · simp only [lev, h, false_and, ite_false, mul_zero]

theorem lev_at_fresh (hyi : y ≠ i) (hy : y ∉ V) : lev ρ σ i V (σ y)
    = ρ * (if ∀ v ∈ insert y V, σ i < σ v then 1 else 0)
      + (1 - ρ) * if (∀ v ∈ insert y V, σ i ≤ σ v) ∧ ∀ v ∈ insert y V, σ y ≤ σ v
        then 1 else 0 := by
  have hne : ∀ v ∈ V, σ y ≠ σ v := fun v hv h => hy (σ.injective h ▸ hv)
  have h1 : (∀ v ∈ V, (σ y : ℕ) < σ v) ↔ ∀ v ∈ insert y V, σ y ≤ σ v := by
    constructor
    · intro h v hv
      rcases mem_insert.1 hv with rfl | hv
      exacts [le_rfl, (show σ y < σ v from h v hv).le]
    · exact fun h v hv => lt_of_le_of_ne (h v (mem_insert_of_mem hv)) 
        fun h' => hne v hv (Fin.ext h')
  have h2 : ((∀ v ∈ V, σ i < σ v) ∧ (σ i : ℕ) ≤ σ y) ↔ ∀ v ∈ insert y V, σ i < σ v := by
    rw [forall_mem_insert, and_comm]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => (show (σ i : ℕ) < σ y from h).le⟩
    exact lt_of_le_of_ne h fun h' => hyi (σ.injective h').symm
  rw [lev]
  simp only [h1, h2]
  by_cases h3 : ∀ v ∈ insert y V, σ i < σ v
  · have h4 : ∀ v ∈ insert y V, σ i ≤ σ v := fun v hv => (h3 v hv).le
    by_cases h5 : ∀ v ∈ insert y V, σ y ≤ σ v
    · rw [ite_eq_left h3, ite_eq_left h5, ite_eq_left h3, ite_eq_left ⟨h4, h5⟩]; ring
    · rw [ite_eq_left h3, ite_eq_right h5, ite_eq_left h3, ite_eq_right fun h => h5 h.2]; ring
  · have h4 : ¬ ((∀ v ∈ insert y V, σ i ≤ σ v) ∧ ∀ v ∈ insert y V, σ y ≤ σ v) := by
      rintro ⟨h5, h6⟩
      refine h3 fun v hv => ?_
      have h7 : σ i < σ y := lt_of_le_of_ne (h5 y (mem_insert_self y V))
        fun h' => hyi (σ.injective h').symm
      exact h7.trans_le (h6 v hv)
    simp only [ite_eq_right h3, ite_eq_right h4]; ring

end Level

/-- Bank `i ∉ V` precedes `V` with probability `T i / (T i + T V)`. -/
theorem prob_precedes {T : Fin n → ℝ} (hT : ∀ i, 0 < T i) {V : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ V) : ∑ σ, plackettLuceWeight T σ * (if ∀ v ∈ V, σ i < σ v then 1 else 0)
      = T i / (T i + ∑ v ∈ V, T v) := by
  rw [← sum_insert hi, ← prob_first hT (mem_insert_self i V)]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [forall_mem_insert]
  exact ⟨fun h => ⟨le_rfl, fun v hv => (h v hv).le⟩, fun h v hv =>
    lt_of_le_of_ne (h.2 v hv) fun h' => hi (σ.injective h' ▸ hv)⟩

/-- One step of the backward walk, averaged over the orders. -/
theorem step_le (w : Equiv.Perm (Fin n) → ℝ) (T : ℕ) (M : Equiv.Perm (Fin n) → ℕ → ℝ)
    (x : Fin n) {B : ℝ} (h : ∀ y, y ≠ x → ∑ σ, w σ * (U.k a b y * M σ (σ y)
      + U.back a b σ T (upd b (b - a) (M σ) (σ y)) y) ≤ U.c y * B) :
    ∑ σ, w σ * U.back a b σ (T + 1) (M σ) x ≤ U.r x * B := by
  have e : ∑ σ, w σ * U.back a b σ (T + 1) (M σ) x = ∑ y, U.Q x y * ∑ σ, w σ *
      (U.k a b y * M σ (σ y) + U.back a b σ T (upd b (b - a) (M σ) (σ y)) y) := by
    simp only [back, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun σ _ => by ring
  rw [e, ← U.inflow_c, inflow, sum_mul]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : y = x
  · subst hy; simp [Q_apply, U.P_diag]
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (U.Q_nonneg x y)

theorem IsReduced.r_eq {U : OpenNetwork n} (hU : U.IsReduced) (y : Fin n) :
    U.r y = U.c y * U.z y := by
  by_cases h : U.c y = 0
  · rw [h, zero_mul]; exact le_antisymm (h ▸ hU.r_le_c y) (U.r_nonneg y)
  · rw [z, mul_div_cancel₀ _ h]

theorem IsReduced.k_eq_z {U : OpenNetwork n} (hU : U.IsReduced) (y : Fin n) :
    U.k a b y = U.c y * (1 - a - (b - a) * U.z y) := by
  rw [k, hU.r_eq]; ring

/-- **The potential argument.** With the banks of `V ≠ ∅` visited since the last visit of `i`, the
expected remaining score is at most the potential. Started at `i` it is at most `C`. -/
theorem back_le (hU : U.IsReduced) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) (T : ℕ) :
    (∀ (i : Fin n) (V : Finset (Fin n)) (x : Fin n), V.Nonempty → i ∉ V →
      ∑ σ, plackettLuceWeight (fun v => clippedRate a b (U.z v)) σ
          * U.back a b σ T (lev ((b - a) / b) σ i V) x
        ≤ U.r x * (clippedRate a b (U.z i)
            / (clippedRate a b (U.z i) + ∑ v ∈ V, clippedRate a b (U.z v))
          * pot a b (twoBankConst a b) (U.z i) (clippedRate a b (U.z i))
              (clippedRate a b (U.z i) + ∑ v ∈ V, clippedRate a b (U.z v)))) ∧
    ∀ i : Fin n, ∑ σ, plackettLuceWeight (fun v => clippedRate a b (U.z v)) σ
        * U.back a b σ T (lev ((b - a) / b) σ i ∅) i ≤ U.r i * twoBankConst a b := by
  have hb0 : 0 < b := ha0.trans_lt hab
  have hA : 0 < 1 - a := by linarith
  have hB : 0 < 1 - a * b := by nlinarith
  have hδ0 : 0 ≤ b - a := sub_nonneg.2 hab.le
  have hz := hU.z_mem
  have hR : ∀ v, 0 < clippedRate a b (U.z v) := fun v =>
    clippedRate_pos ha0 hab hb1 (hz v).1 (hz v).2
  have hC : 0 ≤ twoBankConst a b :=
    (div_nonneg (mul_nonneg hA.le hB.le) (by linarith)).trans (three_le_const ha0 hab hb1)
  set C := twoBankConst a b
  set R : Fin n → ℝ := fun v => clippedRate a b (U.z v) with hRdef
  have hw : ∀ σ, 0 ≤ plackettLuceWeight R σ := plackettLuceWeight_nonneg hR
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b - a) / b := ⟨_, rfl⟩
  have eρ : b * ρ = b - a := by rw [hρ, mul_div_cancel₀ _ hb0.ne']
  have hρ0 : 0 ≤ ρ := hρ ▸ div_nonneg hδ0 hb0.le
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hpot : ∀ w I H, 0 ≤ pot a b C w I H := fun w I H => (hρ ▸ hρ0).trans (le_max_left _ _)
  rw [← hρ]
  -- comparison of the averaged tails with the multiplier bounds
  have hcmp : ∀ (T : ℕ) (y : Fin n) (M M' : Equiv.Perm (Fin n) → ℕ → ℝ) (s : ℝ),
      (∀ σ t, upd b (b - a) (M σ) (σ y) t ≤ s * M' σ t) →
      ∑ σ, plackettLuceWeight R σ * (U.k a b y * M σ (σ y)
          + U.back a b σ T (upd b (b - a) (M σ) (σ y)) y)
        ≤ U.k a b y * ∑ σ, plackettLuceWeight R σ * M σ (σ y)
          + s * ∑ σ, plackettLuceWeight R σ * U.back a b σ T (M' σ) y := by
    intro T y M M' s h
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun σ _ => ?_
    have h1 := U.back_mono hU hb0.le hab.le hb1.le σ T (h σ) y
    rw [back_smul] at h1
    have := mul_le_mul_of_nonneg_left h1 (hw σ)
    linarith
  induction T with
  | zero =>
    refine ⟨fun i V x _ _ => ?_, fun i => ?_⟩
    · simp only [back, mul_zero, sum_const_zero]
      exact mul_nonneg (U.r_nonneg x) (mul_nonneg (div_nonneg (hR i).le
        (add_nonneg (hR i).le (sum_nonneg fun v _ => (hR v).le))) (hpot _ _ _))
    · simp only [back, mul_zero, sum_const_zero]
      exact mul_nonneg (U.r_nonneg i) hC
  | succ T ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro i V x hV hi
      refine U.step_le _ T _ x fun y _ => ?_
      have hW0 : 0 < ∑ v ∈ V, R v := sum_pos (fun v _ => hR v) hV
      have hH0 : 0 < R i + ∑ v ∈ V, R v := add_pos (hR i) hW0
      have hc := U.c_nonneg y
      have hpre := prob_precedes (T := R) hR hi
      by_cases hyi : y = i
      · -- return to `i`
        subst hyi
        refine (hcmp T y _ (fun σ => lev ρ σ y ∅) (b - a)
          fun σ t => upd_return hρ1 σ V hδ0 t).trans ?_
        simp only [lev_at_self]
        rw [hpre, hU.k_eq_z]
        have h1 := mul_le_mul_of_nonneg_left (ih2 y) hδ0
        have h2 := mul_le_mul_of_nonneg_left (pot_return (a := a) (b := b) (C := C) (w := U.z y)
          (hR y) hH0) hc
        rw [hU.r_eq] at h1
        change _ ≤ U.c y * (R y / (R y + ∑ v ∈ V, R v) * _)
        linarith
      by_cases hyV : y ∈ V
      · -- revisit
        refine (hcmp T y _ (fun σ => lev ρ σ i V) b fun σ t => ?_).trans ?_
        · have := upd_visit hρ0 hρ1 σ V hb0.le eρ hyi t
          rwa [insert_eq_of_mem hyV] at this
        simp only [lev_at_mem _ V hyV]
        have e : ∑ σ, plackettLuceWeight R σ * (ρ * if ∀ v ∈ V, σ i < σ v then 1 else 0)
            = ρ * (R i / (R i + ∑ v ∈ V, R v)) := by
          rw [← hpre, mul_sum]; exact sum_congr rfl fun σ _ => by ring
        rw [e, hU.k_eq_z]
        have h1 := mul_le_mul_of_nonneg_left (ih1 i V y hV hi) hb0.le
        have h2 := mul_le_mul_of_nonneg_left (pot_revisit (C := C) (w := U.z i) (I := R i)
          (H := R i + ∑ v ∈ V, R v) ha0 hab hb1 (hz y).2) (mul_nonneg hc (div_pos (hR i) hH0).le)
        rw [hU.r_eq, ← hρ] at *
        change _ ≤ U.c y * (R i / (R i + ∑ v ∈ V, R v) * _)
        linarith
      · -- fresh bank
        have hi' : i ∉ insert y V := by simp [hi, Ne.symm hyi]
        refine (hcmp T y _ (fun σ => lev ρ σ i (insert y V)) b
          fun σ t => upd_visit hρ0 hρ1 σ V hb0.le eρ hyi t).trans ?_
        simp only [lev_at_fresh _ V hyi hyV]
        have e : ∑ σ, plackettLuceWeight R σ * (ρ * (if ∀ v ∈ insert y V, σ i < σ v then 1 else 0)
              + (1 - ρ) * if (∀ v ∈ insert y V, σ i ≤ σ v) ∧ ∀ v ∈ insert y V, σ y ≤ σ v
                then 1 else 0)
            = R i / (R i + ∑ v ∈ V, R v + R y)
              * (ρ + (1 - ρ) * (R y / (∑ v ∈ V, R v + R y))) := by
          have e1 := prob_precedes (T := R) hR hi'
          have e2 := prob_first_second (T := R) hR hi' (mem_insert_self y V)
          rw [sum_insert hyV, add_comm (R y), ← add_assoc] at e1 e2
          rw [mul_add, mul_left_comm (R i / _), ← e2, mul_comm (R i / _), ← e1, mul_sum, mul_sum,
            ← sum_add_distrib]
          exact sum_congr rfl fun σ _ => by ring
        rw [e, hU.k_eq_z]
        have h1 := mul_le_mul_of_nonneg_left (ih1 i (insert y V) y (insert_nonempty y V) hi') hb0.le
        have hWge : (1 - a) / (1 - a * b) ≤ ∑ v ∈ V, R v := by
          obtain ⟨v, hv⟩ := hV
          exact (clippedRate_ge ha0 hab hb1 (hz v).1 (hz v).2).trans
            (single_le_sum (f := R) (fun v _ => (hR v).le) hv)
        have hsl := clippedRate_slack ha0 hab hb1 (hz y).2
        have h2 := mul_le_mul_of_nonneg_left (pot_fresh ha0 hab hb1 hC (hz i).1 (hz i).2 (hR i)
          (clippedRate_slack ha0 hab hb1 (hz i).2).1 hWge (hR y) hsl.1 hsl.2 (hz y).2) hc
        have e3 : clippedRate a b (U.z i) + ∑ v ∈ insert y V, clippedRate a b (U.z v)
            = R i + ∑ v ∈ V, R v + R y := by rw [sum_insert hyV]; simp only [hRdef]; ring
        rw [e3, hU.r_eq] at h1
        rw [← hρ] at h2
        change _ ≤ U.c y * (R i / (R i + ∑ v ∈ V, R v) * _)
        change b * _ ≤ b * (U.c y * U.z y * (R i / (R i + ∑ v ∈ V, R v + R y)
          * pot a b C (U.z i) (R i) (R i + ∑ v ∈ V, R v + R y))) at h1
        linarith
    · intro i
      refine U.step_le _ T _ i fun y hyi => ?_
      have hc := U.c_nonneg y
      have hi' : i ∉ insert y (∅ : Finset (Fin n)) := by simp [Ne.symm hyi]
      refine (hcmp T y _ (fun σ => lev ρ σ i (insert y ∅)) b
        fun σ t => upd_visit hρ0 hρ1 σ ∅ hb0.le eρ hyi t).trans ?_
      have e : ∑ σ, plackettLuceWeight R σ * lev ρ σ i ∅ (σ y) = R i / (R i + R y) := by
        have e1 := prob_precedes (T := R) hR hi'
        rw [insert_empty_eq, sum_singleton] at e1
        rw [← e1]
        refine sum_congr rfl fun σ _ => ?_
        congr 1
        have : (σ i : ℕ) ≤ σ y ↔ σ i < σ y :=
          ⟨fun h => lt_of_le_of_ne h fun h' => hyi (σ.injective h').symm,
            fun h => (show (σ i : ℕ) < σ y from h).le⟩
        simp [lev, this]
      rw [e, hU.k_eq_z]
      have h1 := mul_le_mul_of_nonneg_left (ih1 i (insert y ∅) y (insert_nonempty y ∅) hi') hb0.le
      have h2 := mul_le_mul_of_nonneg_left
        (pot_first ha0 hab hb1 (hz i).1 (hz i).2 (hz y).1 (hz y).2) hc
      rw [insert_empty_eq, sum_singleton, hU.r_eq] at h1
      rw [insert_empty_eq]
      change U.c y * (R i / (R i + R y) * _) ≤ _ at h2
      change b * _ ≤ b * (U.c y * U.z y * (R i / (R i + R y) * _)) at h1
      linarith

/-! ### The bound for every bank and every network -/

/-- **The per-bank theorem.** Under the Plackett–Luce order with the clipped rates, no bank of a
reduced network expects to receive more than `twoBankConst a b` times its own interbank claims. -/
theorem perBank_expectation_le (hU : U.IsReduced) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1)
    (i : Fin n) :
    ∑ σ : Equiv.Perm (Fin n), plackettLuceWeight (fun v => clippedRate a b (U.z v)) σ
        * U.sStar a b σ i ≤ twoBankConst a b * U.r i := by
  refine le_of_tendsto' (tendsto_finsetSum _ fun σ _ =>
    (U.tendsto_back_sStar ha0 hab.le hb1 σ i).const_mul _) fun T => ?_
  have h := (U.back_le hU ha0 hab hb1 T).2 i
  have e : ∀ σ : Equiv.Perm (Fin n), lev ((b - a) / b) σ i ∅
      = fun t => if (σ i : ℕ) ≤ t then 1 else 0 := fun σ => by funext t; simp [lev]
  simp only [e] at h
  rw [mul_comm]; exact h

/-- The per-bank theorem as a sum over lists of banks: `π k` is the bank of rank `k`, and
`π.symm i` is the rank of bank `i`. -/
theorem perBank_expectation_le_list (hU : U.IsReduced) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1)
    (i : Fin n) :
    ∑ π : Equiv.Perm (Fin n), (∏ k, clippedRate a b (U.z (π k))
        / ∑ j ∈ Finset.Ici k, clippedRate a b (U.z (π j))) * U.sStar a b π.symm i
      ≤ twoBankConst a b * U.r i := by
  refine le_trans (le_of_eq ?_) (U.perBank_expectation_le hU ha0 hab hb1 i)
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) _)
  exact sum_congr rfl fun π _ => congrArg (· * U.sStar a b π.symm i)
    (plackettLuceWeight_symm (fun v => clippedRate a b (U.z v)) π).symm

/-- At `b = 1` the two-bank constant is `(1 - a) / 2`. -/
theorem twoBankConst_one (ha1 : a ≤ 1) : twoBankConst a 1 = (1 - a) / 2 := by
  rcases ha1.eq_or_lt with h | h
  · subst h; norm_num [twoBankConst, cConst]
  · have h1 : ¬ (1 : ℝ) * (1 + 1) * (1 - a) ≤ 1 - 1 := by linarith
    have h2 : (1 - 1 - 1 * (1 - a)) * (1 - a * 1) ^ 2 ≤ (1 : ℝ) ^ 2 * (1 - a) * (1 - a) ^ 2 := by
      nlinarith [pow_pos (sub_pos.2 h) 3]
    rw [twoBankConst, ite_eq_right h1, ite_eq_left h2]
    have : 1 - a ≠ 0 := by linarith
    rw [show 2 - a - a * 1 = 2 * (1 - a) by ring, mul_one]
    field_simp

/-- **The upper bound on the whole square**: every solvent network of every size, with arbitrary
outside assets, outside creditors and surplus, has `B ≤ twoBankConst a b * S`. -/
theorem bailoutCost_le_twoBankConst (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    U.bailoutCost a b ≤ twoBankConst a b * U.S := by
  rcases hb1.eq_or_lt with h | hb1'
  · subst h
    rw [twoBankConst_one ha1, mul_comm]; exact U.bailoutCost_boundary_le ha0 ha1
  rcases le_or_gt b a with hba | hab
  · have hI : b * (1 + b) * (b - a) ≤ 1 - b :=
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hba)).trans (by linarith)
    rw [twoBankConst, ite_eq_left hI, ← pairConst_phaseOne ha0 hb0 hb1' (Or.inr hI), mul_comm]
    exact U.bailoutCost_le ha0 ha1 hb0 hb1'
  · refine (U.bailoutCost_le_reduce ha0 ha1 hb0 hb1).trans ?_
    have hred := U.reduce_isReduced
    rw [← U.reduce_S]
    set N := U.reduce
    have hz := hred.z_mem
    have hR : ∀ v, 0 < clippedRate a b (N.z v) := fun v =>
      clippedRate_pos ha0 hab hb1' (hz v).1 (hz v).2
    have h1 : ∀ σ, N.bailoutCost a b ≤ N.orderCost a b σ := fun σ =>
      (N.isLeast_bailoutCost hred ha0 ha1 hb0 hb1').2 (N.orderCost_mem hred ha0 ha1 hb0 hb1' σ)
    calc N.bailoutCost a b
        = ∑ σ, plackettLuceWeight (fun v => clippedRate a b (N.z v)) σ * N.bailoutCost a b := by
          rw [← sum_mul, sum_plackettLuceWeight hR, one_mul]
      _ ≤ ∑ σ, plackettLuceWeight (fun v => clippedRate a b (N.z v)) σ * N.orderCost a b σ :=
          sum_le_sum fun σ _ =>
            mul_le_mul_of_nonneg_left (h1 σ) (plackettLuceWeight_nonneg hR σ)
      _ = ∑ i, ∑ σ, plackettLuceWeight (fun v => clippedRate a b (N.z v)) σ * N.sStar a b σ i := by
          simp only [orderCost, mul_sum]; exact sum_comm
      _ ≤ ∑ i, twoBankConst a b * N.r i :=
          sum_le_sum fun i _ => N.perBank_expectation_le hred ha0 hab hb1' i
      _ = twoBankConst a b * N.S := by rw [← mul_sum, hred.S_eq]

/-! ### Sharpness for every number of banks -/

section Pad

variable {m : ℕ} (N : OpenNetwork m) {f : Fin m → Fin n} (hf : Function.Injective f)

theorem sum_extend {f : Fin m → Fin n} (hf : Function.Injective f) (g : Fin m → ℝ) :
    ∑ j, Function.extend f g 0 j = ∑ k, g k :=
  (Fintype.sum_of_injective f hf g _ (fun j hj => by rw [Function.extend_apply' _ _ _ hj]; rfl)
    fun k => (hf.extend_apply _ _ _).symm).symm

theorem extend_nonneg {f : Fin m → Fin n} (hf : Function.Injective f) {g : Fin m → ℝ}
    (hg : ∀ k, 0 ≤ g k) (j : Fin n) : 0 ≤ Function.extend f g 0 j := by
  by_cases h : ∃ k, f k = j
  · obtain ⟨k, rfl⟩ := h; rw [hf.extend_apply]; exact hg k
  · rw [Function.extend_apply' _ _ _ h]; exact le_rfl

/-- The debts of the padded network. -/
noncomputable def padL (f : Fin m → Fin n) (i j : Fin n) : ℝ :=
  Function.extend f (fun k => Function.extend f (N.L k) 0 j) 0 i

theorem padL_left {i : Fin n} (hi : ¬ ∃ k, f k = i) (j : Fin n) : N.padL f i j = 0 := by
  rw [padL, Function.extend_apply' _ _ _ hi]; rfl

include hf

theorem padL_apply (k l : Fin m) : N.padL f (f k) (f l) = N.L k l := by
  rw [padL, hf.extend_apply, hf.extend_apply]

theorem padL_right {j : Fin n} (hj : ¬ ∃ k, f k = j) (i : Fin n) : N.padL f i j = 0 := by
  by_cases h : ∃ k, f k = i
  · obtain ⟨k, rfl⟩ := h
    rw [padL, hf.extend_apply, Function.extend_apply' _ _ _ hj]; rfl
  · exact N.padL_left h j

theorem padL_row (k : Fin m) (g : Fin m → ℝ) (g' : Fin n → ℝ) (hg : ∀ l, g' (f l) = g l) :
    ∑ j, N.padL f (f k) j * g' j = ∑ l, N.L k l * g l :=
  (Fintype.sum_of_injective f hf _ _ (fun j hj => by rw [N.padL_right hf hj, zero_mul])
    fun l => by rw [N.padL_apply hf, hg]).symm

theorem padL_col (k : Fin m) (g : Fin m → ℝ) (g' : Fin n → ℝ) (hg : ∀ l, g' (f l) = g l) :
    ∑ j, N.padL f j (f k) * g' j = ∑ l, N.L l k * g l :=
  (Fintype.sum_of_injective f hf _ _ (fun j hj => by rw [N.padL_left hj, zero_mul])
    fun l => by rw [N.padL_apply hf, hg]).symm

/-- A network with additional banks that have no assets and no debts. -/
noncomputable def pad : OpenNetwork n where
  L := N.padL f
  e := Function.extend f N.e 0
  d := Function.extend f N.d 0
  nonneg i j := extend_nonneg hf (fun k => extend_nonneg hf (N.nonneg k) j) i
  e_nonneg := extend_nonneg hf N.e_nonneg
  d_nonneg := extend_nonneg hf N.d_nonneg
  diag i := by
    by_cases h : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := h; rw [N.padL_apply hf, N.diag]
    · exact N.padL_left h i
  solvent i := by
    by_cases h : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := h
      have h1 := N.padL_row hf k (fun _ => 1) (fun _ => 1) fun _ => rfl
      have h2 := N.padL_col hf k (fun _ => 1) (fun _ => 1) fun _ => rfl
      simp only [mul_one] at h1 h2
      rw [h1, h2, hf.extend_apply, hf.extend_apply]; exact N.solvent k
    · simp [N.padL_left h, N.padL_right hf h, Function.extend_apply' _ _ _ h]

theorem pad_c (k : Fin m) : (N.pad hf).c (f k) = N.c k := by
  have h1 := N.padL_row hf k (fun _ => 1) (fun _ => 1) fun _ => rfl
  simp only [mul_one] at h1
  change ∑ j, N.padL f (f k) j + Function.extend f N.d 0 (f k) = _
  rw [h1, hf.extend_apply]; rfl

theorem pad_c_off {i : Fin n} (hi : ¬ ∃ k, f k = i) : (N.pad hf).c i = 0 := by
  change ∑ j, N.padL f i j + Function.extend f N.d 0 i = _
  simp [N.padL_left hi, Function.extend_apply' _ _ _ hi]

theorem pad_S : (N.pad hf).S = N.S := by
  refine (Fintype.sum_of_injective f hf _ _ (fun i hi => ?_) fun k => ?_).symm
  · change max ((N.pad hf).c i - Function.extend f N.e 0 i) 0 = 0
    rw [N.pad_c_off hf hi, Function.extend_apply' _ _ _ hi]; simp
  · change _ = max ((N.pad hf).c (f k) - Function.extend f N.e 0 (f k)) 0
    rw [N.pad_c, hf.extend_apply]

theorem pad_inflow (p : Fin m → ℝ) (k : Fin m) :
    (N.pad hf).inflow (Function.extend f p 0) (f k) = N.inflow p k := by
  refine (Fintype.sum_of_injective f hf _ _ (fun i hi => ?_) fun l => ?_).symm
  · rw [Function.extend_apply' _ _ _ hi]; simp
  · rw [hf.extend_apply]
    change N.L l k / N.c l * p l = N.padL f (f l) (f k) / (N.pad hf).c (f l) * p l
    rw [N.padL_apply hf, N.pad_c]

/-- Additional empty banks do not lower the bailout cost. -/
theorem bailoutCost_le_pad (a b : ℝ) : N.bailoutCost a b ≤ (N.pad hf).bailoutCost a b := by
  refine le_csInf ⟨_, (N.pad hf).clearingCosts_nonempty a b⟩ ?_
  rintro _ ⟨s, hs, hc, rfl⟩
  have h1 : ∑ k, s (f k) ≤ ∑ i, s i := by
    rw [← sum_extend hf fun k => s (f k)]
    refine sum_le_sum fun i _ => ?_
    by_cases h : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := h; rw [hf.extend_apply]
    · rw [Function.extend_apply' _ _ _ h]; exact hs i
  refine (csInf_le (N.bddBelow_clearingCosts a b) ⟨fun k => s (f k), fun k => hs _, ?_, rfl⟩).trans
    h1
  intro p hp0 hp1 hfix
  have h2 := hc (Function.extend f p 0) (extend_nonneg hf hp0) (fun i => ?_) ?_
  · funext k
    have := congrFun h2 (f k)
    rwa [hf.extend_apply, N.pad_c] at this
  · by_cases h : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := h; rw [hf.extend_apply, N.pad_c]; exact hp1 k
    · rw [Function.extend_apply' _ _ _ h, N.pad_c_off hf h]; exact le_rfl
  · funext i
    by_cases h : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := h
      have h3 := congrFun hfix k
      unfold Phi at h3 ⊢
      rw [N.pad_inflow, N.pad_c, hf.extend_apply,
        show (N.pad hf).e (f k) = N.e k from hf.extend_apply _ _ _]
      exact h3
    · unfold Phi
      rw [N.pad_c_off hf h, Function.extend_apply' _ _ _ h, ite_eq_left]
      · rfl
      · exact add_nonneg (add_nonneg ((N.pad hf).e_nonneg i) (hs i))
          ((N.pad hf).inflow_nonneg (extend_nonneg hf hp0) i)

end Pad

/-- **The exact constant on the whole square, for every number of banks.** For all recovery rates
`a, b ∈ [0, 1]` and every `n ≥ 2`, the supremum of `B / S` over the solvent networks with `n` banks
is the two-bank constant. -/
theorem isLUB_solvent_all (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {n : ℕ}
    (hn : 2 ≤ n) :
    IsLUB {x : ℝ | ∃ N : OpenNetwork n, 0 < N.S ∧ x = N.bailoutCost a b / N.S}
      (twoBankConst a b) := by
  constructor
  · rintro _ ⟨N, hS, rfl⟩
    rw [div_le_iff₀ hS]; exact N.bailoutCost_le_twoBankConst ha0 ha1 hb0 hb1
  · intro M hM
    have h : M ∈ upperBounds (twoBankRatios a b) := by
      rintro _ ⟨N, hS, rfl⟩
      have hf := Fin.castLE_injective hn
      have hS' : 0 < (N.pad hf).S := by rwa [N.pad_S]
      refine le_trans ?_ (hM ⟨N.pad hf, hS', rfl⟩)
      rw [N.pad_S]
      exact div_le_div_of_nonneg_right (N.bailoutCost_le_pad hf a b) hS.le
    rcases hb1.eq_or_lt with h1 | h1
    · subst h1
      rw [twoBankConst_one ha1]; exact (isLUB_boundary ha0 ha1).1.2 h
    · exact (isLUB_two_bank ha0 ha1 hb0 h1).2 h

/-- The supremum of `B / S` over the solvent networks of all sizes together. -/
theorem isLUB_ratios_all (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsLUB (ratios a b) (twoBankConst a b) := by
  constructor
  · rintro _ ⟨n, N, hS, rfl⟩
    rw [div_le_iff₀ hS]; exact N.bailoutCost_le_twoBankConst ha0 ha1 hb0 hb1
  · exact fun M hM => (isLUB_solvent_all ha0 ha1 hb0 hb1 le_rfl).2
      fun x ⟨N, h⟩ => hM ⟨2, N, h⟩

end OpenNetwork

end RogersVeraart
