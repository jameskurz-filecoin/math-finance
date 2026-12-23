module
public import DuffieZhu.Defs
public import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace DuffieZhu
open Real

theorem gaussian_cutoff {K : ℕ} (hk : 2 ≤ K) :
    4*(K:ℝ)-3 < (√(K:ℝ) + √((K:ℝ)-1))^2 ∧
    (√(K:ℝ) + √((K:ℝ)-1))^2 < 4*K-2 := by
  have H : (2:ℝ) ≤ K := by exact_mod_cast hk
  have s := sq_sqrt (show (0:ℝ) ≤ K by positivity)
  have t := sq_sqrt (show (0:ℝ) ≤ K-1 by linarith)
  have d : √((K:ℝ)-1) < √(K:ℝ) := sqrt_lt_sqrt (by linarith) (by linarith)
  constructor
  · nlinarith [mul_lt_mul_of_pos_right d (sqrt_pos.mpr (show 0 < (K:ℝ)-1 by linarith))]
  · nlinarith [sq_pos_of_pos (sub_pos.mpr d)]

/-- Numerators in order from -3 to 3 are 2,3,3,4,3,3,2. -/
def lattice : SymLaw where
  E f := (2*f (-3)+3*f (-2)+3*f (-1)+4*f 0+3*f 1+3*f 2+2*f 3)/20
  finite := by
    refine ⟨7, ![-3,-2,-1,0,1,2,3], ![2/20,3/20,3/20,4/20,3/20,3/20,2/20],
      ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · intro f; simp [Fin.sum_univ_succ]; ring
  symm f := by simp; ring

namespace LatticeWalk
/-- A row stores integer masses on consecutive lattice sites. -/
def evalRow : List ℕ → (ℝ → ℝ) → ℝ
  | [], _ => 0
  | a::l, f => a*f 0 + evalRow l (fun x => f (x+1))

def plus : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::plus as bs

theorem eval_plus (l r : List ℕ) (f : ℝ → ℝ) :
    evalRow (plus l r) f = evalRow l f + evalRow r f := by
  induction l generalizing r f with
  | nil => simp [plus, evalRow]
  | cons a l ih =>
    cases r with
    | nil => simp [plus, evalRow]
    | cons b r => simp only [plus, evalRow, ih, Nat.cast_add]; ring

def scale (n : ℕ) (l : List ℕ) := l.map (n * ·)

theorem eval_scale (n : ℕ) (l : List ℕ) (f : ℝ → ℝ) :
    evalRow (scale n l) f = n * evalRow l f := by
  unfold scale
  induction l generalizing f with
  | nil => simp [evalRow]
  | cons a l ih => simp only [List.map_cons, evalRow, ih, Nat.cast_mul]; ring

def conv (l : List ℕ) : List ℕ :=
  let a := scale 2 l
  let b := scale 3 l
  plus a (0::plus b (0::plus b (0::plus (scale 4 l) (0::plus b (0::plus b (0::a))))))

def Row (n : ℕ) (l : List ℕ) : Prop :=
  ∀ f : ℝ → ℝ, lattice.iid n f = evalRow l (fun x => f (x-3*n)) / 20^n

theorem next {n : ℕ} {l r : List ℕ} (hl : Row n l) (e : conv l = r) : Row (n+1) r := by
  subst r
  intro f
  rw [SymLaw.iid]
  change (2*lattice.iid n (fun s => f (-3+s))+3*lattice.iid n (fun s => f (-2+s))+3*lattice.iid n (fun s => f (-1+s))+4*lattice.iid n (fun s => f (0+s))+3*lattice.iid n (fun s => f (1+s))+3*lattice.iid n (fun s => f (2+s))+2*lattice.iid n (fun s => f (3+s)))/20 = _
  simp only [conv, eval_plus, evalRow, eval_scale, Nat.cast_zero, zero_mul, zero_add,
    Nat.cast_succ, pow_succ]
  unfold Row at hl
  simp only [hl]
  ring_nf
  simp only [show ∀ x y : ℝ, -3+x-y = -3-y+x by intros; ring]
  ring

theorem start : Row 0 [1] := by
  intro f
  simp [SymLaw.iid, evalRow]

def count : List ℕ → ℤ → ℕ
  | [], _ => 0
  | a::l, i => a*i.natAbs + count l (i+1)

theorem eval_count (l : List ℕ) (i : ℤ) :
    evalRow l (fun x => |x+i|) = ↑(count l i) := by
  induction l generalizing i with
  | nil => simp [evalRow, count]
  | cons a l ih =>
    rw [evalRow, count, ← show (fun x : ℝ => |x+↑(i+1)|) = fun x : ℝ => |x+1+i| by
      funext x; push_cast; ring_nf, ih]
    simp

theorem moment {n m : ℕ} {l : List ℕ} (hl : Row n l) (e : count l (-3*n) = m) :
    a lattice n = (m:ℝ)/20^n := by
  rw [a, hl, ← e, ← eval_count]
  push_cast
  simp only [sub_eq_add_neg, neg_mul]

/-- Each convolution row is checked against its predecessor by kernel reduction. -/
theorem row1 : Row 1
    [2, 3, 3, 4, 3, 3, 2]
    := next start (by decide +kernel)

theorem row2 : Row 2
    [4, 12, 21, 34, 45, 54, 60, 54, 45, 34, 21, 12, 4]
    := next row1 (by decide +kernel)

theorem row3 : Row 3
    [8, 36, 90, 183, 315, 477, 660, 819, 927, 970, 927, 819, 660, 477, 315, 183, 90, 36, 8]
    := next row2 (by decide +kernel)

theorem row4 : Row 4
    [16, 96, 312, 776, 1617, 2940, 4822, 7200, 9873, 12560, 14862, 16428, 16996, 16428, 14862,
     12560, 9873, 7200, 4822, 2940, 1617, 776, 312, 96, 16]
    := next row3 (by decide +kernel)

theorem row5 : Row 5
    [32, 240, 960, 2840, 6930, 14643, 27675, 47610, 75375, 110850, 152343, 196560, 238965, 274275,
     297720, 305964, 297720, 274275, 238965, 196560, 152343, 110850, 75375, 47610, 27675,
     14643, 6930, 2840, 960, 240, 32]
    := next row4 (by decide +kernel)

theorem row6 : Row 6
    [64, 576, 2736, 9408, 26316, 63252, 135093, 261774, 466407, 771754, 1194615, 1739340, 2392344,
     3118392, 3861729, 4552182, 5114853, 5483322, 5611686, 5483322, 5114853, 4552182, 3861729,
     3118392, 2392344, 1739340, 1194615, 771754, 466407, 261774, 135093, 63252, 26316, 9408,
     2736, 576, 64]
    := next row5 (by decide +kernel)

theorem row7 : Row 7
    [128, 1344, 7392, 29008, 91560, 246540, 586586, 1261431, 2489067, 4555943, 7798476, 12560520,
     19128298, 27648327, 38044947, 49959476, 62729289, 75425553, 86951676, 96189597,
     102172581, 104244522, 102172581, 96189597, 86951676, 75425553, 62729289, 49959476,
     38044947, 27648327, 19128298, 12560520, 7798476, 4555943, 2489067, 1261431, 586586,
     246540, 91560, 29008, 7392, 1344, 128]
    := next row6 (by decide +kernel)

theorem row8 : Row 8
    [256, 3072, 19200, 84736, 298080, 888768, 2329968, 5500368, 11884833, 23782040, 44460204,
     78177696, 129982022, 205214904, 308703240, 443700840, 610728561, 806548104, 1023542200,
     1249737960, 1469627382, 1665765760, 1820945124, 1920595752, 1954957860, 1920595752,
     1820945124, 1665765760, 1469627382, 1249737960, 1023542200, 806548104, 610728561,
     443700840, 308703240, 205214904, 129982022, 78177696, 44460204, 23782040, 11884833,
     5500368, 2329968, 888768, 298080, 84736, 19200, 3072, 256]
    := next row7 (by decide +kernel)

theorem row9 : Row 9
    [512, 6912, 48384, 237312, 921024, 3012768, 8626752, 22167216, 52002594, 112769571, 228174867,
     433890000, 779821443, 1330751133, 2164204440, 3364561980, 5012928540, 7173143541,
     9875436231, 13100303124, 16765982343, 20723028021, 24758749548, 28612770372, 32002781814,
     34657288182, 36350321508, 36932139736, 36350321508, 34657288182, 32002781814,
     28612770372, 24758749548, 20723028021, 16765982343, 13100303124, 9875436231, 7173143541,
     5012928540, 3364561980, 2164204440, 1330751133, 779821443, 433890000, 228174867,
     112769571, 52002594, 22167216, 8626752, 3012768, 921024, 237312, 48384, 6912, 512]
    := next row8 (by decide +kernel)

theorem row10 : Row 10
    [1024, 15360, 119040, 642560, 2728320, 9716352, 30171040, 83808000, 212009940, 494831580,
     1076095701, 2197031130, 4236678705, 7753986990, 13522525110, 22545010194, 36032644935,
     55335074130, 81811846230, 116645861250, 160612637355, 213833997570, 275557339080,
     344008307970, 416361964335, 488863868454, 557109231885, 616458851600, 662541335130,
     691768996860, 701785344340, 691768996860, 662541335130, 616458851600, 557109231885,
     488863868454, 416361964335, 344008307970, 275557339080, 213833997570, 160612637355,
     116645861250, 81811846230, 55335074130, 36032644935, 22545010194, 13522525110,
     7753986990, 4236678705, 2197031130, 1076095701, 494831580, 212009940, 83808000, 30171040,
     9716352, 2728320, 642560, 119040, 15360, 1024]
    := next row9 (by decide +kernel)

end LatticeWalk

open LatticeWalk in
theorem lattice_gain : G 3 10 lattice = -302163729/128000000000 := by
  rw [G, moment (m := 47025773098320) row10 (by decide +kernel),
    moment (m := 20232) row3 (by decide +kernel), show 3-1 = (2:ℕ) by decide,
    moment (m := 828) row2 (by decide +kernel)]
  norm_num

theorem lattice_negative : G 3 10 lattice < 0 := by
  rw [lattice_gain]
  norm_num

/-- Inclusion–exclusion expression for n independent uniforms on [-1,1]. -/
def uniformMoment (n : ℕ) : ℚ :=
  2 * (∑ k ∈ Finset.range ((n+1)/2),
    (-1:ℚ)^k * (n.choose k) * (n-2*(k:ℚ))^(n+1)) / ((n+1).factorial * (2:ℚ)^n)

def uniformGain (d : ℕ) : ℚ := 10*(uniformMoment (3*d)-uniformMoment (2*d))-uniformMoment (10*d)

theorem uniform_sign : uniformGain 1 = -1163/199584 ∧ uniformGain 1 < 0 := by
  norm_num [uniformGain, uniformMoment, Finset.sum_range_succ, Nat.factorial, Nat.choose]

theorem triangular_sign : uniformGain 2 = -514143048943631/29028944415744000 ∧ uniformGain 2 < 0 := by
  norm_num [uniformGain, uniformMoment, Finset.sum_range_succ, Nat.factorial, Nat.choose]

end DuffieZhu
