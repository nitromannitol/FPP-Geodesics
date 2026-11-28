/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartA.DirAux
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.DirTranslation
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.DirectionSetAux
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.DirectionSetAuxEvents

/-!
# Deterministic direction set
Part II, (2.5) (connected limit set of an escaping path), Part III, Section 2 (deterministic direction set).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Deterministic direction set** (Part II, (2.5); Part III, Section 2). For a
covariant coalescing family there is a deterministic nonempty compact connected set `K` of directions such that,
almost surely, the direction set of every ray of the family is `K`. -/
theorem isCoalescingFamily_dir_deterministic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hG : IsCoalescingFamily P G) :
    ∃ K : Set Plane, IsCompact K ∧ IsConnected K ∧ ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K := by
  obtain ⟨hmeas, hrays, hcov, hcoal⟩ := hG
  have hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ (∀ x, G ω x ∈ rays ω x) ∧
      (∀ x y, Coalesce (G ω x) (G ω y)) ∧
      ∀ x z : ℤ × ℤ, G (latticeShift z ω) x = fun k => G ω (x + z) k - z := by
    filter_upwards [ae_isMetricConfig P hP, hrays, hcoal, hcov] with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨K, hK⟩ := dirSetAux_exists_ae_eq P (fun ω => dir (G ω 0)) (dirSetAuxEvent G)
    (measurableSet_dirSetAuxEvent hmeas)
    (measure_dirSetAuxEvent_zero_or_one P hP.ergodic hmeas hgood)
    (by
      filter_upwards [hgood] with ω h q
      exact mem_dirSetAuxEvent_iff h.1 h.2.1 q)
    (by
      filter_upwards [hgood] with ω h
      exact (PartA.dir_nonempty_isCompact_isConnected_aux h.1 (h.2.1 0)).2.1.isClosed)
  obtain ⟨ω₀, hω₀K, hω₀⟩ := (hK.and hgood).exists
  obtain ⟨-, hcomp, hconn⟩ := PartA.dir_nonempty_isCompact_isConnected_aux hω₀.1 (hω₀.2.1 0)
  refine ⟨K, hω₀K ▸ hcomp, hω₀K ▸ hconn, ?_⟩
  filter_upwards [hK, hgood] with ω hωK h x
  rw [dirSetAux_dir_root_eq h.1 h.2.1 h.2.2.1 x]
  exact hωK

end AhlbergHoffman.A2.Prescribed
