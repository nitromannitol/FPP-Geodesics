/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.Connected.Basic
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.PartA

/-!
# Proof of `AhlbergHoffman.A2.coalescingFamily_slope_bijection`

From `PartA.exists_isCanonicalFamily_of_isCoalescingFamily` (every family has a slope),
`PartA.ae_eq_of_isCanonicalFamily` (uniqueness), `PartA.ae_dir_subset_contactArc` (directions),
`PartA.ae_finite_ancestors` (finite ancestors) and `PartA.exists_common_dir` (the common direction
set).
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Providers.SlopeBijection

/-- **Coalescing families and their slopes.** Under A2, every environmental coalescing family has an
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
  ⟨fun _ hG => PartA.exists_isCanonicalFamily_of_isCoalescingFamily P hP hG,
    fun _ _ _ hG hH => PartA.ae_eq_of_isCanonicalFamily P hP hG hH,
    fun _ _ hG => ⟨PartA.ae_dir_subset_contactArc P hP μ hμ hG, PartA.ae_finite_ancestors P hP hG.1,
      PartA.exists_common_dir P hP μ hμ hG⟩⟩

end AhlbergHoffman.A2.Providers.SlopeBijection
