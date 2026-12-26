module

public import RogersVeraart.Main
public import RogersVeraart.FullSquare

/-!
# Transfer lemmas for the standalone Palomar statements

`PalomarSolution.lean` restates the definitions of the development from scratch, with its own copies
of the structures `Network` and `OpenNetwork`. The repackaging maps between the copies are
surjective, and every notion agrees with its counterpart after unfolding. The lemmas below carry the
theorems that quantify over all networks along any such surjective map `φ`; the statement about one
network needs no transfer.
-/

@[expose] public section

namespace RogersVeraart.PalomarBridge

/-- `isLUB_solvent_all` along a surjective reparametrization of the solvent networks. -/
theorem isLUB_solvent_all {n : ℕ} {ι : Type*} (φ : ι → OpenNetwork n) (hφ : φ.Surjective)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hn : 2 ≤ n) :
    IsLUB {ρ : ℝ | ∃ i, 0 < (φ i).S ∧ ρ = (φ i).bailoutCost a b / (φ i).S}
      (OpenNetwork.twoBankConst a b) := by
  have h := OpenNetwork.isLUB_solvent_all ha0 ha1 hb0 hb1 hn
  simpa only [hφ.exists] using h

/-- `balanced_survives_iff` along surjective reparametrizations of the solvent networks. -/
theorem balanced_survives_iff {ι : ℕ → Type*} (φ : ∀ n, ι n → OpenNetwork n)
    (hφ : ∀ n, (φ n).Surjective) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    cConst a b ∈ upperBounds
        {ρ : ℝ | ∃ (n : ℕ) (i : ι n), 0 < (φ n i).S ∧ ρ = (φ n i).bailoutCost a b / (φ n i).S} ↔
      a = 0 ∨ b * (1 + b) * (b - a) ≤ 1 - b := by
  have h := OpenNetwork.balanced_survives_iff ha0 ha1 hb0 hb1
  simpa only [OpenNetwork.ratios, (hφ _).exists] using h

/-- `sharp_constant` along surjective reparametrizations of the balanced networks. -/
theorem sharp_constant {ι : ℕ → Type*} (φ : ∀ n, ι n → Network n)
    (hφ : ∀ n, (φ n).Surjective) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    IsGreatest {ρ : ℝ | ∃ (n : ℕ) (i : ι n), ρ = (φ n i).bailoutCost a b / (φ n i).W}
      (worstRatio a b) := by
  have h := RogersVeraart.sharp_constant ha0 ha1 hb0 hb1
  simpa only [(hφ _).exists] using h

/-- `netted_corner` along surjective reparametrizations of the balanced networks. -/
theorem netted_corner {ι : ℕ → Type*} (φ : ∀ n, ι n → Network n)
    (hφ : ∀ n, (φ n).Surjective) :
    IsGreatest {ρ : ℝ | ∃ (n : ℕ) (i : ι n), (φ n i).IsNetted ∧
      ρ = (φ n i).bailoutCost 0 1 / (φ n i).W} (1 / 3) := by
  have h := RogersVeraart.netted_corner
  simpa only [(hφ _).exists] using h

end RogersVeraart.PalomarBridge
