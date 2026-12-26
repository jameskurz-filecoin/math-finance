module

public import RogersVeraart.ClearingEquiv

/-!
# Faithfulness of the padded resolvent

`Network.res` is defined on all banks, padded by the identity outside the suffix. It agrees with
the inverse of the principal submatrix used on paper.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace RogersVeraart.Network

variable {n : ℕ} (N : Network n) {b : ℝ}

/-- On `D` the zero-padded resolvent is the inverse of the genuine principal submatrix
`I - b Q_{DD}`. -/
theorem res_submatrix (hb0 : 0 ≤ b) (hb1 : b < 1) (D : Finset (Fin n)) :
    (N.res b D).submatrix (Subtype.val : D → Fin n) (Subtype.val : D → Fin n)
      = (1 - b • N.Q.submatrix (Subtype.val : D → Fin n) (Subtype.val : D → Fin n))⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (N.isUnit_res hb0 hb1 D)
  symm
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  have h1 : N.res b D * (1 - b • N.Qres D) = 1 := Matrix.nonsing_inv_mul _ hu
  have h2 := congrFun (congrFun h1 i) j
  rw [Matrix.mul_apply, ← sum_subset (subset_univ D), ← sum_coe_sort] at h2
  · rw [Matrix.mul_apply]
    have h3 : (1 : Matrix D D ℝ) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      simp [Matrix.one_apply]
    rw [h3, ← h2]
    refine sum_congr rfl fun k _ => ?_
    simp [Matrix.one_apply, Qres]
  · intro k _ hk
    have : k ≠ j := fun h => hk (h ▸ j.2)
    simp [this, Qres, hk]

end RogersVeraart.Network
