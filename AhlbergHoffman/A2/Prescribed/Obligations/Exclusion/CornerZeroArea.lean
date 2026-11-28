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
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.CornerZeroAreaAuxAssembly
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Zero face area for `H({u})` together with the two endpoint families at a corner
Part III, Section 4.3 (subsec:means: include the two families with H({u}) in the square comparison; v = a + beta b parallel to u, |beta| <= 1; every supporting form in I agrees on v; the moving-start test of subsec:finite gives eq:strip; every triple has zero area).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Zero face area for `H({u})` together with the two endpoint families at a corner** (Part III, Section 4.3). In the statement, the second alternative is membership in the two
endpoint families of Part III, Section 4.3.
Let `u` be a corner direction and `(H, B)` a measurably enumerated covariant collection of represented ends in which
every member is either the joint prefix limit of geodesics to terminals tending to `{u}`, or equal to one of two
families `G₁`, `G₂`, whose Busemann functions are linear to supporting forms in the segment `I_{u / μ(u)}`. Then
almost surely the face supremum vanishes on every unit face. -/
theorem ae_faceSup_eq_zero_of_corner (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane)
    (hu : IsCornerDirection μ u) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B)
    (G₁ G₂ : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG₁ : ∀ᵐ ω ∂P, ∃ ρ ∈ supportSet μ ((μ.1 u)⁻¹ • u), BusemannLinearTo ω (G₁ ω 0) ρ)
    (hG₂ : ∀ᵐ ω ∂P, ∃ ρ ∈ supportSet μ ((μ.1 u)⁻¹ • u), BusemannLinearTo ω (G₂ ω 0) ρ)
    (hmem : ∀ᵐ ω ∂P, ∀ i : ℕ,
      (∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (terminalFilter {u}) ∧
        ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧
          m < p.length ∧ ∀ l ≤ m, p.getVert l = H i ω x l) ∨
      H i ω = G₁ ω ∨ H i ω = G₂ ω) :
    ∀ᵐ ω ∂P, ∀ c : ℤ × ℤ, faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace c) = 0 := by
  -- `hmem` in the form: members of the second kind are linear to a supporting form
  have hmem' : ∀ᵐ ω ∂P, ∀ i : ℕ, CornerZeroAreaAuxFirstKind ω H u i ∨
      ∃ ρ ∈ supportSet μ ((μ.1 u)⁻¹ • u), BusemannLinearTo ω (H i ω 0) ρ := by
    filter_upwards [hmem, hG₁, hG₂] with ω hm h1 h2 i
    rcases hm i with h | h | h
    · exact Or.inl h
    · rw [h]
      exact Or.inr h1
    · rw [h]
      exact Or.inr h2
  -- the Busemann functions of the two families: a ray has only one Busemann function
  have hfin : ∀ᵐ ω ∂P, {b : ℤ × ℤ → ℤ × ℤ → ℝ | ∃ i : ℕ,
      ¬ CornerZeroAreaAuxFirstKind ω H u i ∧ b = B i ω}.Finite := by
    filter_upwards [hmem, hHB.2.2.1] with ω hm hrep
    have hsub : ∀ g : ℕ → ℤ × ℤ, {b : ℤ × ℤ → ℤ × ℤ → ℝ | IsBusemann ω g b}.Subsingleton :=
      fun g b hb b' hb' => R418.isBusemann_unique hb hb'
    refine ((hsub (G₁ ω 0)).finite.union (hsub (G₂ ω 0)).finite).subset ?_
    rintro b ⟨i, hi, rfl⟩
    rcases hm i with h | h | h
    · exact absurd h hi
    · left
      show IsBusemann ω (G₁ ω 0) (B i ω)
      rw [← h]
      exact (hrep i).2
    · right
      show IsBusemann ω (G₂ ω 0) (B i ω)
      rw [← h]
      exact (hrep i).2
  exact cornerZeroAreaAux_ae_faceSup_eq_zero_of_finite_nonfirst_kind P hP μ hμ u hu H B hHB hmem' hfin

end AhlbergHoffman.A2.Prescribed
