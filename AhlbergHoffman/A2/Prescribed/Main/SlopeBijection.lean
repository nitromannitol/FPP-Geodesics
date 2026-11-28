/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.CanonicalAllRoots
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.FixedSlope
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.CoalescingCanonical
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.DirectionSet
public import AhlbergHoffman.A2.PartA.Obligations.Ancestry

/-!
# Proof of `AhlbergHoffman.A2.coalescingFamily_slope_bijection`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/SlopeBijection.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Theorem A (i)**. Under A2, every environmental coalescing family has an
asymptotic slope; two families with the same slope agree almost surely at every root; and every
family `G_r` with slope `r` has, almost surely, directions in the contact arc `S_r` and finite
ancestor sets at every vertex, and a deterministic common direction set, a nonempty compact
connected subset of `S_r`. -/
theorem coalescingFamily_slope_bijection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    (∀ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCoalescingFamily P G →
      ∃ r : Plane →L[ℝ] ℝ, IsCanonicalFamily P G r) ∧
    (∀ (G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ), IsCanonicalFamily P G r →
      IsCanonicalFamily P H r → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x) ∧
    ∀ (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ), IsCanonicalFamily P G r →
      (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r) ∧
      (∀ᵐ ω ∂P, ∀ y : ℤ × ℤ, {x : ℤ × ℤ | ∃ k : ℕ, G ω x k = y}.Finite) ∧
      ∃ K ⊆ contactArc μ r, IsCompact K ∧ IsConnected K ∧
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K :=
  by
  have : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  -- the direction set of a canonical family lies in the contact arc of its slope
  have hdir : ∀ (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ), IsCanonicalFamily P G r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r := by
    intro G r hG
    filter_upwards [Prescribed.ae_rays_busemannLinear_extreme P hP μ hμ,
      Prescribed.isCanonicalFamily_busemannLinearTo P G r hG, hG.1.2.1] with ω h3 h16 hrays x
    obtain ⟨ρ, -, hρ, hsub⟩ := h3 x (G ω x) (hrays x)
    rwa [Prescribed.busemannLinearTo_unique ω (G ω x) ρ r hρ (h16 x)] at hsub
  refine ⟨fun G hG => Prescribed.isCoalescingFamily_isCanonical P hP G hG,
    fun G H r hG hH => ?_, fun G r hG => ⟨hdir G r hG, ?_, ?_⟩⟩
  · have hr := mem_extremeSlopes_of_isCanonicalFamily P hP μ hμ hG
    filter_upwards [Prescribed.fixed_slope_uniqueness_extreme P hP μ hμ r hr G hG,
      Prescribed.isCanonicalFamily_busemannLinearTo P H r hH, hH.1.2.1] with ω hu hl hrays x
    exact (hu x (H ω x) (hrays x) (hl x)).symm
  · exact A2.PartA.ae_finite_ancestors P hP hG.1
  · obtain ⟨K, hKc, hKconn, hK⟩ := Prescribed.isCoalescingFamily_dir_deterministic P hP G hG.1
    obtain ⟨ω, hωK, hωd⟩ := (hK.and (hdir G r hG)).exists
    refine ⟨K, ?_, hKc, hKconn, hK⟩
    rw [← hωK 0]
    exact hωd 0

end AhlbergHoffman.A2.Prescribed.Main
