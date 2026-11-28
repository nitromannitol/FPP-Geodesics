/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Mean
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation

/-!
# The mean boundary increments of a variation path family

The boundary cocycles `Ba`, `Bb` of a measurable variation path family are the canonical Busemann
cocycles of the two boundary families, so their means are the slopes `a`, `b`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The mean of the boundary cocycle at an endpoint: the slope of its canonical family. -/
theorem integral_boundary_cocycle
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → Vertex → Ray} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (Bc : Config → Cocycle)
    (hB : ∀ᵐ ω ∂P, IsBusemann ω (G ω 0) (Bc ω))
    (hdom : ∀ᵐ ω ∂P, ∀ x y, |Bc ω x y| ≤ (passageTime ω x y : ℝ))
    (hmeas : ∀ x y, Measurable (fun ω => Bc ω x y))
    (hcov : ∀ z, ∀ᵐ ω ∂P, ∀ x y, Bc (latticeShift z ω) x y = Bc ω (x + z) (y + z)) (z : Vertex) :
    ∫ ω, Bc ω 0 z ∂P = r (toPlane z) :=
  integral_canonicalBusemann_eq_slope P hP hG Bc hB hdom hmeas hcov z

theorem integrable_boundary_cocycle
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (Bc : Config → Cocycle)
    (hdom : ∀ᵐ ω ∂P, ∀ x y, |Bc ω x y| ≤ (passageTime ω x y : ℝ))
    (hmeas : ∀ x y, Measurable (fun ω => Bc ω x y)) (x y : Vertex) :
    Integrable (fun ω => Bc ω x y) P := by
  refine (integrable_passageTime_of_moment' hP.moment x y).mono'
    (hmeas x y).aestronglyMeasurable ?_
  filter_upwards [hdom] with ω hω
  rw [Real.norm_eq_abs]; exact hω x y

/-- The mean boundary increment of a measurable variation path family is `b - a`. -/
theorem integral_boundary_sub
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (z : Vertex) :
    ∫ ω, Bb ω 0 z - Ba ω 0 z ∂P = (b - a) (toPlane z) := by
  have hdomA : ∀ᵐ ω ∂P, ∀ x y, |Ba ω x y| ≤ (passageTime ω x y : ℝ) := by
    filter_upwards [hpath] with ω h x y
    have := h.dominated 0 ⟨le_rfl, h.length_pos.le⟩ x y
    rwa [h.left_endpoint] at this
  have hdomB : ∀ᵐ ω ∂P, ∀ x y, |Bb ω x y| ≤ (passageTime ω x y : ℝ) := by
    filter_upwards [hpath] with ω h x y
    have := h.dominated (L ω) ⟨h.length_pos.le, le_rfl⟩ x y
    rwa [h.right_endpoint] at this
  have hcovA : ∀ w, ∀ᵐ ω ∂P, ∀ x y,
      Ba (latticeShift w ω) x y = Ba ω (x + w) (y + w) := by
    intro w
    have hq := (hP.ergodic.1 w).quasiMeasurePreserving.ae hpath
    filter_upwards [hpath, hq, hfam.coordinate_covariant w] with ω h h' hc x y
    have h0 := hc 0 ⟨le_rfl, h.length_pos.le⟩ x y
    rw [rParam_zero, h'.left_endpoint, h.left_endpoint] at h0
    exact h0
  have hcovB : ∀ w, ∀ᵐ ω ∂P, ∀ x y,
      Bb (latticeShift w ω) x y = Bb ω (x + w) (y + w) := by
    intro w
    have hq := (hP.ergodic.1 w).quasiMeasurePreserving.ae hpath
    filter_upwards [hpath, hq, hfam.coordinate_covariant w, hfam.param_length w] with
      ω h h' hc hl x y
    have h0 := hc (L ω) ⟨h.length_pos.le, le_rfl⟩ x y
    rw [hl, h'.right_endpoint, h.right_endpoint] at h0
    exact h0
  have hA := integral_boundary_cocycle P hP hGa Ba (hpath.mono fun _ h => h.left_busemann) hdomA
    hfam.left_measurable hcovA z
  have hB := integral_boundary_cocycle P hP hGb Bb (hpath.mono fun _ h => h.right_busemann) hdomB
    hfam.right_measurable hcovB z
  rw [integral_sub (integrable_boundary_cocycle P hP Bb hdomB hfam.right_measurable 0 z)
    (integrable_boundary_cocycle P hP Ba hdomA hfam.left_measurable 0 z), hA, hB]
  simp

end AhlbergHoffman.A2.PartB.CornerFlux
