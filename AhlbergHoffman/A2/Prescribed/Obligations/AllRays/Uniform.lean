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
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Shape.Roots
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.SlopeSetEq
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.UniformCore
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.FixedSlope
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.CyclicOrder
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.CanonicalAllRoots
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.CountableSkeleton
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique

/-!
# Equation `eq:all-uniform`
Part III, Section 5.3 (eq:all-uniform).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Equation `eq:all-uniform`** (Part III, Section 5.3). Almost surely, for every fixed `A`,
`sup |B_g(y, z) - r(g)(z - y)| = o(N)` over all roots `x`, all rays `g` from `x` and all `y, z ∈ K_{AN}`, where
`r(g)` is the linear asymptote of `B_g`. -/
theorem ae_rays_busemann_uniform (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
      ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B → ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω g ρ →
        ∀ y z : ℤ × ℤ, max |y.1| |y.2| ≤ (A * N : ℕ) → max |z.1| |z.2| ≤ (A * N : ℕ) →
          |B y z - ρ (toPlane z - toPlane y)| ≤ ε * N := by
  obtain ⟨Q, hQc, hQE, hdense, hend⟩ := exists_countable_skeleton μ
  have hex : ∀ q : Plane →L[ℝ] ℝ, ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ,
      q ∈ Q → IsCanonicalFamily P G q := by
    intro q
    by_cases hq : q ∈ Q
    · have hqs : q ∈ slopeSet P := by
        rw [slopeSet_eq_extremeSlopes P hP μ hμ]
        exact hQE hq
      obtain ⟨G, hG⟩ := hqs
      exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ _ _ => 0, fun h => absurd h hq⟩
  choose G hG using hex
  have hQae : ∀ᵐ ω ∂P, ∀ q ∈ Q, (∀ x : ℤ × ℤ, G q ω x ∈ rays ω x) ∧
      (∀ x y : ℤ × ℤ, Coalesce (G q ω x) (G q ω y)) ∧
      (∀ x : ℤ × ℤ, BusemannLinearTo ω (G q ω x) q) ∧
      (∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, BusemannLinearTo ω g q → g = G q ω v) := by
    rw [ae_ball_iff hQc]
    intro q hq
    have hGq := hG q hq
    filter_upwards [hGq.1.2.1, hGq.1.2.2.2,
      isCanonicalFamily_busemannLinearTo P (G q) q hGq,
      fixed_slope_uniqueness_extreme P hP μ hμ q (hQE hq) (G q) hGq] with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  filter_upwards [A2.ae_isShapeConfig P hP hμ, A2.ae_remote_roots_of_isShapeNorm hP.ergodic hμ,
    ae_rays_busemannLinear_extreme P hP μ hμ, hQae,
    cyclic_order_extreme P hP μ hμ Q hQc hQE G hG] with ω hS hfar hlin hQ hord
  have hbox : ∀ R η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) → (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
        |(passageTime ω x y : ℝ) - μ.1 (toPlane (y - x))| ≤ η * n := fun R η hη =>
    A2.moving_roots_of_remote_roots ω (fun z => μ.1 (toPlane z)) hfar hS.2 R η hη
  have hext : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω g ρ →
      ρ ∈ extremeSlopes μ := by
    intro x g hg ρ hρ
    obtain ⟨ρ', hρ', hlin', -⟩ := hlin x g hg
    rw [← busemannLinearTo_unique ω g ρ' ρ hlin' hρ]
    exact hρ'
  exact uniform_busemann_of_skeleton μ ω hS hbox Q hQE hdense hend (fun q x => G q ω x)
    (fun q hq x => (hQ q hq).1 x) (fun q hq x y => (hQ q hq).2.1 x y)
    (fun q hq x => (hQ q hq).2.2.1 x) (fun q hq x g hg hl => (hQ q hq).2.2.2 x g hg hl)
    (fun x q₁ h₁ q₂ h₂ q₃ h₃ => hord x q₁ h₁ q₂ h₂ q₃ h₃) hext

end AhlbergHoffman.A2.Prescribed
