/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.A2.Prescribed.Obligations.Terminal.CalibratingLimitFieldAux

/-!
# Prefix limits are rays calibrated by a limit of differences to terminals
Part III, Sections 2 and 5.1 (a prefix limit g of the geodesics to terminals z_n -> U is a ray calibrated by the limit b of the differences T(., z_n) - T(., z_n); the "rear evaluation").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Prefix limits are rays calibrated by a limit of differences to terminals** (Part III, Sections 2 and 5.1). On a metric configuration, for a nonempty compact set `U` of unit directions and `g ∈ D_x(U)`: `g` is a ray from
`x`, and there are terminals `z_n → U` and a dominated additive field `b` that calibrates `g` and is the pointwise limit of
the differences `T(a, z_n) - T(a', z_n)`. -/
theorem exists_calibrating_limit_field (ω : Config) (_hω : IsMetricConfig ω) (U : Set Plane)
    (_hUne : U.Nonempty) (_hU1 : ∀ u ∈ U, ‖u‖ = 1) (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ)
    (hg : g ∈ prefixLimitSet ω x U) :
    g ∈ rays ω x ∧ ∃ (z : ℕ → ℤ × ℤ) (b : ℤ × ℤ → ℤ × ℤ → ℝ), Tendsto z atTop (terminalFilter U) ∧
      IsCocycle b ∧ IsDominated ω b ∧ Calibrates ω b g ∧
      ∀ a a' : ℤ × ℤ, Tendsto (fun n => (passageTime ω a (z n) : ℝ) - passageTime ω a' (z n)) atTop
        (𝓝 (b a a')) := by
  have hmem := mem_prefixLimitSet_iff.1 hg
  choose z hz p hp hlen hagree using fun n : ℕ => hmem n n
  have hray : g ∈ rays ω x :=
    R418.Trap.mem_rays_of_approx fun k => ⟨z k, p k, hp k, (hlen k).le, hagree k⟩
  have hzt : Tendsto z atTop (terminalFilter U) := by
    refine (terminalFilter_hasBasis U).tendsto_right_iff.2 fun j _ => ?_
    exact eventually_atTop.2 ⟨j, fun n hn => terminalTail_succ_subset hn (hz n)⟩
  obtain ⟨φ, hφ, b, hb⟩ := calibratingLimit_exists_subseq ω z
  refine ⟨hray, z ∘ φ, b, hzt.comp hφ.tendsto_atTop, ?_, ?_, ?_, hb⟩
  · intro a a' a''
    have h1 := (hb a a').add (hb a' a'')
    have h2 := hb a a''
    refine tendsto_nhds_unique h2 (h1.congr fun n => ?_)
    ring
  · intro a a'
    refine le_of_tendsto ((hb a a').abs) (Eventually.of_forall fun n => ?_)
    exact calibratingLimit_abs_sub_le ω a a' (z (φ n))
  · intro i k hik
    refine tendsto_nhds_unique (hb (g i) (g k)) (tendsto_const_nhds.congr' ?_)
    refine eventually_atTop.2 ⟨k, fun n hn => ?_⟩
    have hkn : k ≤ φ n := hn.trans (hφ.id_le n)
    have h := calibratingLimit_sub_eq_of_isGeodesic (hp (φ n)) hik
    rw [hagree (φ n) i (hik.trans hkn), hagree (φ n) k hkn] at h
    exact h.symm

end AhlbergHoffman.A2.Prescribed
