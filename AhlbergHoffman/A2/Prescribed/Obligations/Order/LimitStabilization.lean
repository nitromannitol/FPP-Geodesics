/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.LimitStabilizationAux

/-!
# Convergence of families and stabilization of Busemann functions
Part III, Section 4.3 ("every prefix limit of the original H_i(x) is calibrated by B ... these rays too converge at every root to the unique tight word. At each fixed pair their prefixes eventually agree through a common merger of the limit rays, so B_{H_i}(x, y) = B(x, y) eventually").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Convergence of families and stabilization of Busemann functions** (Part III, Section 4.3). On a metric configuration, let `Hs n` and `H` be represented ends with Busemann functions `Bs n` and `B`, and
suppose `Bs n x y → B x y` at every pair. Then `Hs n x → H x` in finite prefixes at every root, and at every pair
`Bs n x y = B x y` for all large `n`. -/
theorem tendsto_family_and_eventually_eq_busemann (ω : Config) (hω : IsMetricConfig ω)
    (Hs : ℕ → ℤ × ℤ → ℕ → ℤ × ℤ) (H : ℤ × ℤ → ℕ → ℤ × ℤ) (hHs : ∀ n, IsRepresentedEnd ω (Hs n))
    (hH : IsRepresentedEnd ω H) (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBs : ∀ n, IsBusemann ω (Hs n 0) (Bs n)) (hB : IsBusemann ω (H 0) B)
    (hlim : ∀ x y : ℤ × ℤ, Tendsto (fun n => Bs n x y) atTop (𝓝 (B x y))) :
    (∀ x : ℤ × ℤ, Tendsto (fun n => Hs n x) atTop (𝓝 (H x))) ∧
      ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y := by
  refine ⟨fun x => tendsto_pi_nhds.mpr fun k => ?_, fun x y => ?_⟩
  · exact tendsto_const_nhds.congr'
      ((limitStabilization_eventually_prefix hω hHs hH hBs hB hlim x k).mono fun _ h => h.symm)
  · exact limitStabilization_eventually_eq hω hHs hH hBs hB hlim x y

end AhlbergHoffman.A2.Prescribed
