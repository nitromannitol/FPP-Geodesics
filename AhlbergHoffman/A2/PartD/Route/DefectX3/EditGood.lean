/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectX3.EditTail
public import AhlbergHoffman.A2.PartD.Route.DefectX3.EditSlope
public import AhlbergHoffman.A2.PartA.Obligations.FixedSlope
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.A2.PartB.TransferAux.Output

/-! # A common full event for finite-edit invariance (X3 S4) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- X3 S4: pathwise finite-edit invariance follows from fixed-slope uniqueness. -/
theorem exists_finite_edit_good_set (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) :
    ∃ Ω₀ : Set Config, MeasurableSet Ω₀ ∧ (∀ᵐ ω ∂P, ω ∈ Ω₀) ∧
      (∀ ω ∈ Ω₀, IsMetricConfig ω ∧ (∀ x, G ω x ∈ rays ω x) ∧
        ∀ x y, Coalesce (G ω x) (G ω y)) ∧
      ∀ ω ∈ Ω₀, ∀ ω' ∈ Ω₀, ∀ F : Finset Edge, (∀ e, e ∉ F → ω e = ω' e) →
        ∀ x y, Coalesce (G ω x) (G ω' y) := by
  let Ω₁ : Set Config := {ω | IsMetricConfig ω ∧ (∀ x, G ω x ∈ rays ω x) ∧
    (∀ x y, Coalesce (G ω x) (G ω y)) ∧
    ∀ v : ℤ × ℤ, BusemannLinearTo ω (G ω v) r ∧
      ∀ g ∈ rays ω v, BusemannLinearTo ω g r → g = G ω v}
  have hfull : ∀ᵐ ω ∂P, ω ∈ Ω₁ := by
    filter_upwards [ae_isMetricConfig P hP, hG.1.2.1, hG.1.2.2.2,
      PartA.ae_fixed_slope_unique P hP hG] with ω hm hr hc hf
    exact ⟨hm, hr, hc, hf⟩
  obtain ⟨Ω₀, hmeas, hsub, hfull₀⟩ := PartB.Transfer.exists_measurable_full_subset P hfull
  refine ⟨Ω₀, hmeas, hfull₀, fun ω hω => ?_, ?_⟩
  · have h := hsub hω
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro ω hω ω' hω' F hF x y
    obtain ⟨hm, hr, hc, hf⟩ := hsub hω
    obtain ⟨hm', hr', _, hf'⟩ := hsub hω'
    obtain ⟨m, htail⟩ := exists_tail_mem_rays_of_eqOn F hF hm' (hr' y)
    have hlin := busemannLinearTo_tail_of_eqOn F hF htail (hf' y).1
    have heq := (hf (G ω' y m)).2 _ htail hlin
    have hcoal : Coalesce (G ω' y) (G ω (G ω' y m)) :=
      ⟨m, 0, fun k => by simpa only [Nat.zero_add] using congrFun heq k⟩
    exact PartA.coalesce_trans (hc x (G ω' y m)) (PartA.coalesce_symmetric hcoal)

end AhlbergHoffman.A2.PartD
