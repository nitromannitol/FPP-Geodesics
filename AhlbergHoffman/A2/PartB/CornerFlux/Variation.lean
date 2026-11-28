/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.A2.PartB.CornerFlux.CommonLattice
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Affine
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Coefficients
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Completion
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Data
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.EndpointVariation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Endpoints
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Expectation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.FiniteVariation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IntegralVariation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Nonempty
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Parameter
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Selections
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.SelectedParameters
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.TranslateOrder
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The interface of the corner variation path

The fields below retain the selected end order and the variation of every
cocycle coordinate. These are conclusions required of the construction, not
additional inputs in `GapFacts`. The measurable-family interface binds `P`
explicitly and includes the reparametrization endpoint and image identities.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- An ordered variation path, with its selected interior rays and endpoint cocycles. -/
structure VariationPath (ω : Config) (Ga Gb : Config → Vertex → Ray)
    (L : ℝ) (B : ℝ → Cocycle) (τ : ℕ → ℝ) (σ : ℕ → Ray)
    (Ba Bb : Cocycle) : Prop where
  length_pos : 0 < L
  params_bounded : closure (Set.range τ) ⊆ Set.Icc 0 L
  lower_param_mem : 0 ∈ closure (Set.range τ)
  upper_param_mem : L ∈ closure (Set.range τ)
  additive : ∀ t, t ∈ Set.Icc 0 L → Additive (B t)
  dominated : ∀ t, t ∈ Set.Icc 0 L → ∀ x y,
    |B t x y| ≤ (passageTime ω x y : ℝ)
  left_busemann : IsBusemann ω (Ga ω 0) Ba
  right_busemann : IsBusemann ω (Gb ω 0) Bb
  left_endpoint : B 0 = Ba
  right_endpoint : B L = Bb
  selected_interior : ∀ n, τ n ∈ Set.Ioo 0 L ∧ Interior Ga Gb ω (σ n 0) (σ n)
  selected_busemann : ∀ n, ∃ C : Cocycle,
    IsBusemann ω (σ n) C ∧ B (τ n) = C
  selected_order : ∀ i j, τ i < τ j → EndsCCW (Ga ω 0) (σ i) (σ j)
  coordinate_variation : ∀ x y,
    eVariationOn (fun t => B t x y) (Set.Icc 0 L) ≤
      ENNReal.ofReal (4 * (passageTime ω x y : ℝ))
  edge_lipschitz : ∀ e s t, s ∈ Set.Icc 0 L → t ∈ Set.Icc 0 L →
    |edgeValue (B s) e - edgeValue (B t) e| ≤
      (edgeCoeff e)⁻¹ * |s - t|
  variation_identity : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
    (t - s) = ∑' e : EdgeIndex,
      edgeCoeff e * ∫ r in s..t, |deriv (fun q => edgeValue (B q) e) r|
  affine_on_parameter_gaps : ∀ s t, s ∈ closure (Set.range τ) →
    t ∈ closure (Set.range τ) → s < t →
    (Set.Ioo s t ∩ closure (Set.range τ) = ∅) →
    ∀ r, r ∈ Set.Icc s t → ∀ x y,
      B r x y = ((t-r)/(t-s)) * B s x y + ((r-s)/(t-s)) * B t x y

/-- Measurability and covariance, including the full change of parameter. -/
structure MeasurablePathFamily (P : Measure Config)
    (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (τ : Config → ℕ → ℝ) (σ : Config → ℕ → Ray)
    (Ba Bb : Config → Cocycle) : Prop where
  length_measurable : Measurable L
  coordinate_measurable : ∀ x y, Measurable (fun p : Config × ℝ => B p.1 p.2 x y)
  param_measurable : ∀ n, Measurable (fun ω => τ ω n)
  ray_measurable : ∀ n k, Measurable (fun ω => σ ω n k)
  left_measurable : ∀ x y, Measurable (fun ω => Ba ω x y)
  right_measurable : ∀ x y, Measurable (fun ω => Bb ω x y)
  coordinate_covariant : ∀ z, ∀ᵐ ω ∂P, ∀ t, t ∈ Set.Icc 0 (L ω) → ∀ x y,
    B (latticeShift z ω) (rParam L B ω z t) x y = B ω t (x + z) (y + z)
  param_zero : ∀ z, ∀ᵐ ω ∂P, rParam L B ω z 0 = 0
  param_length : ∀ z, ∀ᵐ ω ∂P,
    rParam L B ω z (L ω) = L (latticeShift z ω)
  param_monotone : ∀ z, ∀ᵐ ω ∂P, MonotoneOn (rParam L B ω z) (Set.Icc 0 (L ω))
  param_image : ∀ z, ∀ᵐ ω ∂P,
    rParam L B ω z '' Set.Icc 0 (L ω) = Set.Icc 0 (L (latticeShift z ω))
  deriv_measurable : ∀ x y,
    Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2)

namespace VariationPath

variable {ω : Config} {Ga Gb : Config → Vertex → Ray}
  {L : ℝ} {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}

/-- The closed selected-parameter set is compact. -/
theorem isCompact_parameters (h : VariationPath ω Ga Gb L B τ σ Ba Bb) :
    IsCompact (closure (Set.range τ)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure h.params_bounded

/-- Each selected point is a genuine Busemann coordinate of its ray. -/
theorem isBusemann_selected (h : VariationPath ω Ga Gb L B τ σ Ba Bb) (n : ℕ) :
    IsBusemann ω (σ n) (B (τ n)) := by
  obtain ⟨C, hC, heq⟩ := h.selected_busemann n
  rw [heq]
  exact hC

/-- The amended coordinate estimate gives bounded variation. -/
theorem boundedVariation_coordinate (h : VariationPath ω Ga Gb L B τ σ Ba Bb)
    (x y : Vertex) : BoundedVariationOn (fun t => B t x y) (Set.Icc 0 L) :=
  ne_of_lt ((h.coordinate_variation x y).trans_lt ENNReal.ofReal_lt_top)

/-- Potentials determine every additive coordinate. -/
theorem coordinate_eq_sub (h : VariationPath ω Ga Gb L B τ σ Ba Bb)
    {t : ℝ} (ht : t ∈ Set.Icc 0 L) (x y : Vertex) :
    B t x y = B t 0 y - B t 0 x := by
  have hxy := h.additive t ht 0 x y
  linarith only [hxy]

/-- There are selected parameters below every positive parameter. -/
theorem exists_selected_lt (h : VariationPath ω Ga Gb L B τ σ Ba Bb)
    {t : ℝ} (ht : 0 < t) : ∃ n, τ n < t := by
  by_contra hnone
  have hge : Set.range τ ⊆ Set.Ici t := by
    rintro _ ⟨n, rfl⟩
    exact le_of_not_gt (fun hlt => hnone ⟨n, hlt⟩)
  have hclosed := closure_minimal hge isClosed_Ici
  exact (not_le_of_gt ht) (hclosed h.lower_param_mem)

/-- There are selected parameters above every parameter less than the length. -/
theorem exists_lt_selected (h : VariationPath ω Ga Gb L B τ σ Ba Bb)
    {t : ℝ} (ht : t < L) : ∃ n, t < τ n := by
  by_contra hnone
  have hle : Set.range τ ⊆ Set.Iic t := by
    rintro _ ⟨n, rfl⟩
    exact le_of_not_gt (fun hlt => hnone ⟨n, hlt⟩)
  have hclosed := closure_minimal hle isClosed_Iic
  exact (not_le_of_gt ht) (hclosed h.upper_param_mem)

/-- Two fixed selected parameters bracket any interior parameter. -/
theorem exists_selected_brackets (h : VariationPath ω Ga Gb L B τ σ Ba Bb)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 L) :
    ∃ i j, τ i < t ∧ t < τ j ∧ EndsCCW (Ga ω 0) (σ i) (σ j) := by
  obtain ⟨i, hi⟩ := h.exists_selected_lt ht.1
  obtain ⟨j, hj⟩ := h.exists_lt_selected ht.2
  exact ⟨i, j, hi, hj, h.selected_order i j (hi.trans hj)⟩

end VariationPath

end AhlbergHoffman.A2.PartB.CornerFlux
