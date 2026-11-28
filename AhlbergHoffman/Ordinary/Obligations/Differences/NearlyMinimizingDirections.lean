/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.R418.Metric.Box
public import AhlbergHoffman.Ordinary.Obligations.Differences.UniformBound
public import AhlbergHoffman.Ordinary.Obligations.Differences.NearlyMinimizingDirectionsAuxAssembly

/-!
# Directions of nearly minimizing paths (7.5)

Source: Part I, Section 7 ((7.5): directions of nearly minimizing paths).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Directions of nearly minimizing paths (7.5)** (Part I, Section 7). Under the broader law, almost surely the
following holds for every compact set `K` of unit vectors at all of which `μ` has the same derivative `f`: if
`d_n = |w_n − x_n| → ∞`, `|x_n| = O(d_n)`, `|x_n| = o(|z_n|)`, `z_n → K` and the excess
`T(x_n, w_n) + T(w_n, z_n) − T(x_n, z_n)` is `o(d_n)`, then every limiting direction of `w_n − x_n` lies in the contact
of `f`. -/
theorem ae_mem_contactArc_of_passExcess (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (K : Set Plane) (f : Plane →L[ℝ] ℝ), IsCompact K →
      (∀ u ∈ K, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) f u) →
      ∀ x w z : ℕ → ℤ × ℤ,
        Tendsto (fun n => ‖toPlane (w n - x n)‖) atTop atTop →
        (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * ‖toPlane (w n - x n)‖) →
        Tendsto (fun n => ‖toPlane (x n)‖ / ‖toPlane (z n)‖) atTop (𝓝 0) →
        Tendsto z atTop (toContact K) →
        Tendsto (fun n => passExcess ω (w n) (x n) (z n) / ‖toPlane (w n - x n)‖) atTop (𝓝 0) →
        ∀ v : Plane, MapClusterPt v atTop (fun n => unitDir (w n - x n)) → v ∈ contactArc μ f := by
  obtain ⟨F, hF, hPF⟩ := hP.exists_isIIDWeights
  have hbox : ∀ᵐ ω ∂P, ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (Shape.supNorm x : ℝ) ≤ C * m → (Shape.supNorm y : ℝ) ≤ C * m →
        |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * m :=
    ae_all_iff.2 fun C => R418.ae_boxshape hPF hμ (C : ℝ)
  filter_upwards [hbox, ae_differenceBound P hP μ hμ] with ω hbox hdiff K f hK hKf x w z hd hC hxz hzK hexc v hv
  exact NearlyMinimizingDirectionsAux.mem_contactArc_of_pathwise μ ω hbox hdiff hK hKf hd hC hxz hzK hexc hv

end AhlbergHoffman.Ordinary
