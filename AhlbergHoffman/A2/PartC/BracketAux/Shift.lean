/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.Bridge.Shift

/-! # Translation covariance for finite geodesics -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

private theorem latticeShift_eq_comp_edgeShift (z : ℤ × ℤ) (ω : Config) :
    latticeShift z ω = ω ∘ Bridge.edgeShift z := by
  funext e
  apply congrArg ω
  apply Subtype.ext
  rfl

theorem isGeodesic_latticeShift_iff (z : ℤ × ℤ) (ω : Config) {u v : ℤ × ℤ}
    (p : grid.Walk u v) :
    IsGeodesic (latticeShift z ω) p ↔
      IsGeodesic ω (Bridge.walkEquivOfIso (Bridge.shiftIso z) u v p) := by
  unfold IsGeodesic
  rw [latticeShift_eq_comp_edgeShift, Bridge.walkCost_comp_edgeShift,
    Bridge.passageTime_comp_edgeShift]
  simp only [Bridge.shiftIso_apply]

theorem isMetricConfig_latticeShift {ω : Config} (hω : IsMetricConfig ω) (z : ℤ × ℤ) :
    IsMetricConfig (latticeShift z ω) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rw [latticeShift_eq_comp_edgeShift]
    exact hω.1 (Bridge.edgeShift z e)
  · intro x r
    have hfinite := hω.2.1 (x + z) r
    have hset : {y : ℤ × ℤ | (passageTime (latticeShift z ω) x y : ℝ) ≤ r} =
        (fun y : ℤ × ℤ => y + z) ⁻¹'
          {y : ℤ × ℤ | (passageTime ω (x + z) y : ℝ) ≤ r} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [AhlbergHoffman.A2.passageTime_latticeShift]
    rw [hset]
    exact Set.Finite.preimage (fun a ha b hb h => add_right_cancel h) hfinite
  · intro u v
    let e := Bridge.walkEquivOfIso (Bridge.shiftIso z) u v
    obtain ⟨p, hp, huniq⟩ := hω.2.2 (u + z) (v + z)
    let q := e.symm p
    have hq : IsGeodesic (latticeShift z ω) q := by
      apply (isGeodesic_latticeShift_iff z ω q).2
      change IsGeodesic ω (e q)
      rw [show e q = p by exact Equiv.apply_symm_apply e p]
      exact hp
    refine ⟨q, hq, ?_⟩
    intro q' hq'
    have hq'' : IsGeodesic ω (e q') := (isGeodesic_latticeShift_iff z ω q').1 hq'
    have heq : e q' = p := huniq (e q') hq''
    apply e.injective
    rw [heq, show e q = p by exact Equiv.apply_symm_apply e p]

theorem mem_geoSet_latticeShift_iff (z : ℤ × ℤ) (ω : Config) {x y w : ℤ × ℤ} :
    w ∈ geoSet (latticeShift z ω) x y ↔ w + z ∈ geoSet ω (x + z) (y + z) := by
  have hmain : w ∈ geoSet (latticeShift z ω) x y ↔
      w + z ∈ geoSet ω (Bridge.shiftIso z x) (Bridge.shiftIso z y) := by
    constructor
    · rintro ⟨q, hq, hw⟩
      let e := Bridge.walkEquivOfIso (Bridge.shiftIso z) x y
      refine ⟨e q, (isGeodesic_latticeShift_iff z ω q).1 hq, ?_⟩
      rw [Bridge.support_walkEquivOfIso, List.mem_map]
      exact ⟨w, hw, by simp [Bridge.shiftIso_apply]⟩
    · rintro ⟨p, hp, hw⟩
      let e := Bridge.walkEquivOfIso (Bridge.shiftIso z) x y
      let q := e.symm p
      have he : e q = p := Equiv.apply_symm_apply e p
      refine ⟨q, (isGeodesic_latticeShift_iff z ω q).2 ?_, ?_⟩
      · change IsGeodesic ω (e q)
        rw [he]
        exact hp
      · rw [← he, Bridge.support_walkEquivOfIso, List.mem_map] at hw
        obtain ⟨w', hw', hww'⟩ := hw
        have : w' = w := by
          have hh : w' + z = w + z := by simpa [Bridge.shiftIso_apply] using hww'
          exact add_right_cancel hh
        simpa [this] using hw'
  simpa only [Bridge.shiftIso_apply] using hmain

end AhlbergHoffman.A2.PartC
