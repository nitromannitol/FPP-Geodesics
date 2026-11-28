/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxMetric
public import AhlbergHoffman.Bridge.IsoWalk
public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux

/-! # Translation of restricted passage times -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private theorem fixedRay_walkCost_latticeShift (z : Z2) (ω : Config) {x y : Z2}
    (q : grid.Walk x y) :
    walkCost (latticeShift z ω) q = walkCost ω (q.map (gridTranslate z).toHom) := by
  have h := walkCost_map_configMap (gridTranslate z) ω q
  have hc : configMap (gridTranslate z) ω = latticeShift z ω := by
    rfl
  rw [hc] at h
  exact h.symm

private def fixedRayAdmissibleWalkShift {H : Set Z2} (z : Z2)
    (hH : ∀ x : Z2, x ∈ H ↔ x + z ∈ H) (x y : H) :
    {q : grid.Walk (x : Z2) (y : Z2) // ∀ w ∈ q.support, w ∈ H} ≃
      {q : grid.Walk ((⟨(gridTranslate z).toHom (x : Z2), by
          have hx := (hH (x : Z2)).1 x.property
          change (x : Z2) + z ∈ H
          exact hx⟩ : H) : Z2)
        ((⟨(gridTranslate z).toHom (y : Z2), by
          have hy := (hH (y : Z2)).1 y.property
          change (y : Z2) + z ∈ H
          exact hy⟩ : H) : Z2) //
        ∀ w ∈ q.support, w ∈ H} where
  toFun q := ⟨Bridge.walkEquivOfIso (gridTranslate z) (x : Z2) (y : Z2) q.1, by
    intro w hw
    rw [Bridge.support_walkEquivOfIso] at hw
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
    simpa [gridTranslate] using (hH v).1 (q.2 v hv)⟩
  invFun q := ⟨(Bridge.walkEquivOfIso (gridTranslate z) (x : Z2) (y : Z2)).symm q.1, by
    intro w hw
    have hw' : w ∈ (q.1.map (gridTranslate z).symm.toHom).support := by
      simpa [Bridge.walkEquivOfIso, SimpleGraph.Walk.support_copy] using hw
    rw [SimpleGraph.Walk.support_map] at hw'
    rcases List.mem_map.mp hw' with ⟨v, hv, rfl⟩
    apply (hH ((gridTranslate z).symm v)).2
    simpa [gridTranslate, Equiv.addRight_symm] using q.2 v hv⟩
  left_inv q := by
    apply Subtype.ext
    exact (Bridge.walkEquivOfIso (gridTranslate z) (x : Z2) (y : Z2)).left_inv q.1
  right_inv q := by
    apply Subtype.ext
    exact (Bridge.walkEquivOfIso (gridTranslate z) (x : Z2) (y : Z2)).right_inv q.1

theorem fixedRay_restrictedTime_latticeShift {H : Set Z2} (z : Z2)
    (hH : ∀ x : Z2, x ∈ H ↔ x + z ∈ H) (ω : Config) (x y : H) :
    fixedRestrictedTime (latticeShift z ω) H x y =
      fixedRestrictedTime ω H
        (⟨(gridTranslate z).toHom (x : Z2), by
          simpa [gridTranslate] using (hH (x : Z2)).1 x.property⟩ : H)
        (⟨(gridTranslate z).toHom (y : Z2), by
          simpa [gridTranslate] using (hH (y : Z2)).1 y.property⟩ : H) := by
  classical
  let e := fixedRayAdmissibleWalkShift z hH x y
  apply le_antisymm
  · apply le_iInf
    intro q
    let q₀ := e.symm q
    calc
      fixedRestrictedTime (latticeShift z ω) H x y ≤
          (walkCost (latticeShift z ω) q₀.1 : ℝ≥0∞) := iInf_le _ q₀
      _ = (walkCost ω q.1 : ℝ≥0∞) := by
        have hcost := fixedRay_walkCost_latticeShift z ω q₀.1
        have hmap : Bridge.walkEquivOfIso (gridTranslate z) (x : Z2) (y : Z2) q₀.1 = q.1 := by
          exact congrArg Subtype.val (e.apply_symm_apply q)
        rw [Bridge.walkEquivOfIso_apply] at hmap
        rw [hcost, hmap]
  · apply le_iInf
    intro q
    let q₁ := e q
    calc
      fixedRestrictedTime ω H
          (⟨(gridTranslate z).toHom (x : Z2), by
            have hx := (hH (x : Z2)).1 x.property
            change (x : Z2) + z ∈ H
            exact hx⟩ : H)
          (⟨(gridTranslate z).toHom (y : Z2), by
            have hy := (hH (y : Z2)).1 y.property
            change (y : Z2) + z ∈ H
            exact hy⟩ : H) ≤
          (walkCost ω q₁.1 : ℝ≥0∞) := iInf_le _ q₁
      _ = (walkCost (latticeShift z ω) q.1 : ℝ≥0∞) := by
        have hcost := fixedRay_walkCost_latticeShift z ω q.1
        have hmap : Bridge.walkEquivOfIso (gridTranslate z) (x : Z2) (y : Z2) q.1 = q₁.1 := rfl
        rw [Bridge.walkEquivOfIso_apply] at hmap
        rw [← hmap, ← hcost]

end AhlbergHoffman.A2.PartA
