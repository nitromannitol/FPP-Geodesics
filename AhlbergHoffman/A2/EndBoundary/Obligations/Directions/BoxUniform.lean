/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Prescribed.Main.AllRaysBusemannLinear
public import AhlbergHoffman.A2.EndBoundary.Obligations.Directions.BoxUniformAux

/-!
# Equation `eq:two-bounds`, box-uniform form
Part IV, Section 3 (eq:two-bounds, in the uniform form used by Part IV, Sections 4 to 6), derived from the A2 root all_rays_busemann_linear.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **Equation `eq:two-bounds`, box-uniform form** (Part IV, Section 3), from the A2
root `all_rays_busemann_linear`. Almost surely, for every fixed `A`, `sup |B_g(y, z) - ρ_g(z - y)| = o(N)` over all
roots `x`, all rays `g` from `x` with Busemann function `B_g` and linear asymptote `ρ_g`, and all `y, z ∈ K_{AN}`. -/
theorem ae_rays_busemann_box_uniform (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
      ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B → ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω g ρ →
        ∀ y z : ℤ × ℤ, max |y.1| |y.2| ≤ (A * N : ℕ) → max |z.1| |z.2| ≤ (A * N : ℕ) →
          |B y z - ρ (toPlane z - toPlane y)| ≤ ε * N := by
  filter_upwards [AhlbergHoffman.A2.Prescribed.Main.all_rays_busemann_linear P hP μ hμ] with ω hω
  intro A ε hε
  obtain ⟨-, hunif⟩ := hω
  set ε' : ℝ := ε / (8 * ((A : ℝ) + 1)) with hε'
  have hA1 : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hε'pos : 0 < ε' := by positivity
  have hε'A : ε' * ((A : ℝ) + 1) = ε / 8 := by
    rw [hε']
    field_simp
  obtain ⟨N₀, hN₀⟩ := hunif 0 ε' hε'pos
  obtain ⟨C, hC0, hC⟩ :=
    boxUniformAux_bound ω N₀ ε' hε'pos.le (fun y g hg => hN₀ y g hg)
  filter_upwards [eventually_ge_atTop ⌈4 * C / ε⌉₊] with N hN
  intro x g hg B hB ρ hρ y z hy hz
  have hNC : 4 * C / ε ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hNC' : 4 * C ≤ ε * N := by
    rw [div_le_iff₀ hε] at hNC
    linarith
  have hadd := R418.isBusemann_add hB 0 y z
  have hsub : ρ (toPlane z - toPlane y) = ρ (toPlane z) - ρ (toPlane y) := map_sub ρ _ _
  have hyz : B y z - ρ (toPlane z - toPlane y) =
      (B 0 z - ρ (toPlane z)) - (B 0 y - ρ (toPlane y)) := by
    rw [hsub]
    linarith
  have hnorm : ∀ w : ℤ × ℤ, max |w.1| |w.2| ≤ ((A * N : ℕ) : ℤ) →
      ‖toPlane w‖ ≤ 2 * ((A : ℝ) * N) := by
    intro w hw
    have h1 : |w.1| ≤ ((A * N : ℕ) : ℤ) := (le_max_left _ _).trans hw
    have h2 : |w.2| ≤ ((A * N : ℕ) : ℤ) := (le_max_right _ _).trans hw
    have h1' : |(w.1 : ℝ)| ≤ (A : ℝ) * N := by exact_mod_cast h1
    have h2' : |(w.2 : ℝ)| ≤ (A : ℝ) * N := by exact_mod_cast h2
    have := R418.norm_toPlane_le_abs_add_abs w
    linarith
  have hz' := hC x g hg B hB ρ hρ z
  have hy' := hC x g hg B hB ρ hρ y
  have hzn := hnorm z hz
  have hyn := hnorm y hy
  have hzb : ε' * ‖toPlane z‖ ≤ ε' * (2 * ((A : ℝ) * N)) := by gcongr
  have hyb : ε' * ‖toPlane y‖ ≤ ε' * (2 * ((A : ℝ) * N)) := by gcongr
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hAN : ε' * ((A : ℝ) * N) ≤ ε' * (((A : ℝ) + 1) * N) := by
    gcongr
    linarith
  have hfin : ε' * (((A : ℝ) + 1) * N) = ε / 8 * N := by
    rw [← mul_assoc, hε'A]
  rw [hyz]
  obtain ⟨a1, a2⟩ := abs_le.mp hz'
  obtain ⟨b1, b2⟩ := abs_le.mp hy'
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end AhlbergHoffman.A2.EndBoundary
