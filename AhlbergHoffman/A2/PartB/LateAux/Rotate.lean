/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux

/-!
# Rotating a canonical family

The quarter-turn transport of a canonical family used in the late-witness lemma. The slope is composed with the inverse
quarter turn, which is the third iterate of `planeRot`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartB.Late

theorem isCanonicalFamily_rotate (P : Measure Config) [IsProbabilityMeasure P]
    (hsym : IsLatticeSymmetric P)
    {F : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {q qU : Plane →L[ℝ] ℝ}
    (hF : IsCanonicalFamily P F q)
    (hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x)))) :
    IsCanonicalFamily P
      (fun ω x k => gridRot (F (rotateConfig ω) (gridRot.symm x) k)) qU := by
  let L : Plane →L[ℝ] Plane := -PartA.planeRotL
  have hadd : ∀ x y : ℤ × ℤ, gridRot (x + y) = gridRot x + gridRot y := by
    intro x y
    simp [gridRot]
    ring
  have hplane : ∀ z : ℤ × ℤ, toPlane (gridRot.symm z) = L (toPlane z) := by
    intro z
    rw [toPlane_gridRot_symm]
    change rotInvL (toPlane z) = -(PartA.planeRotL (toPlane z))
    rw [PartA.planeRotL_apply]
    ext i
    fin_cases i <;> simp [rotInvL_apply, planeRot]
  have hnorm : ∀ z : ℤ × ℤ, ‖toPlane (gridRot.symm z)‖ = ‖toPlane z‖ := by
    intro z
    rw [toPlane_gridRot_symm, norm_rotInvL]
  have hmp : MeasurePreserving (PartA.configMap gridRot) P P := by
    change MeasurePreserving rotateConfig P P
    exact hsym.1
  have hbase := PartA.isCanonicalFamily_map_configMap gridRot gridRot_zero hadd L
    hplane hnorm hmp hF
  have hrot3 : ∀ x : Plane, planeRot (planeRot (planeRot x)) = rotInvL x := by
    intro x
    rw [Convex.eq_iff]
    simp [planeRot, rotInvL_apply]
  have hslope : q.comp L = qU := by
    ext x
    change q (L x) = qU x
    rw [hqU x]
    apply congrArg q
    calc
      L x = rotInvL x := by
        ext i
        fin_cases i <;> simp [L, PartA.planeRotL_apply, rotInvL_apply, planeRot]
      _ = planeRot (planeRot (planeRot x)) := (hrot3 x).symm
  have hbase' : IsCanonicalFamily P
      (fun ω x k => gridRot (F (PartA.configMap gridRot ω) (gridRot.symm x) k)) qU := by
    rw [← hslope]
    exact hbase
  exact hbase'

end AhlbergHoffman.A2.PartB.Late
