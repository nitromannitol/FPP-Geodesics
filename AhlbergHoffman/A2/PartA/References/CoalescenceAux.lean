/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.PartA.References.WeakLimitAux
public import AhlbergHoffman.A2.PartA.References.TransportAux2

/-!
# Endpoint slopes, reference construction: coalescence of the hitting limit

Conditional on the dominated measure with finite lower ancestors (the hypothesis `h10`), the arrows of
the weak limit coalesce almost surely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)
local notation "X" => R418.Exist.Xsp
local notation "πX" => R418.Exist.envOf
local notation "τX" => R418.Exist.shiftX
local notation "bX" => R418.Exist.bX
local notation "dX" => (fun (ξ : X) (x : Z2) => R418.Exist.succX ξ x - x)

theorem ae_hitting_limit_coalesces_of_lower_ancestors
    (h10 : ∀ (P : Measure Config) [IsProbabilityMeasure P], AssumptionA2 P →
      ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ (r : Plane →L[ℝ] ℝ), IsSupporting μ r →
      ∀ {ν : ProbabilityMeasure X} {φ : ℕ → ℕ}, StrictMono φ →
      Tendsto (fun k => R418.Exist.lawPM r P (φ k)) atTop (𝓝 ν) →
      (∀ᵐ ξ ∂(ν : Measure X), ∀ x, dir (arrowPath (dX ξ) x) ⊆ contactArc μ r) →
      ¬ (∀ᵐ ξ ∂(ν : Measure X), ∀ x y,
        Coalesce (arrowPath (dX ξ) x) (arrowPath (dX ξ) y)) →
      ∃ (R : Measure X) (n : Z2) (N : ℤ) (K : Finset Z2) (x : Z2),
      R ≪ (ν : Measure X) ∧ 0 < R Set.univ ∧ n ≠ 0 ∧ normalCoord n x ≤ N ∧
      ∀ᵐ ξ ∂R, ∀ k : ℕ, ∀ z ∈ ancestors (arrowPath (dX ξ)) (arrowPath (dX ξ) x k),
      normalCoord n z ≤ N → z ∈ K)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r) {ν : ProbabilityMeasure X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hν : Tendsto (fun k => R418.Exist.lawPM r P (φ k)) atTop (𝓝 ν)) (hdir : ∀ᵐ ξ ∂(ν : Measure X), ∀ x, dir (arrowPath (dX ξ) x) ⊆ contactArc μ r) :
    ∀ᵐ ξ ∂(ν : Measure X), ∀ x y,
      Coalesce (arrowPath (dX ξ) x) (arrowPath (dX ξ) y) := by
  by_contra hnc
  obtain ⟨R, n, N, K, x, hRν, hRpos, hn, hxN, hK⟩ := h10 P hP μ hμ r hr hφ hν hdir hnc
  obtain ⟨hE, -, hgeo, -, -⟩ := stationary_hitting_limit_properties P hP μ hμ r hr hφ hν
  have hd : ∀ x, Measurable fun ξ : X => dX ξ x := fun x =>
    (R418.Exist.measurable_succX x).sub measurable_const
  have hcov : ∀ᵐ ξ ∂(ν : Measure X), ∀ z x, dX (τX z ξ) x = dX ξ (x + z) := by
    refine Eventually.of_forall fun ξ z x => ?_
    simp only [R418.Exist.succX_shiftX]
    abel
  have h12 := ae_not_finite_lower_ancestors_along_ray (d := dX) hP hE hd hcov hgeo n hn
  have h12R := hRν.ae_le h12
  have : ∀ᵐ ξ ∂R, False := by
    filter_upwards [h12R, hK] with ξ h1 h2
    exact h1 ⟨N, K, x, hxN, h2⟩
  rw [Filter.eventually_false_iff_eq_bot] at this
  have hR0 := ae_eq_bot.1 this
  rw [hR0] at hRpos
  simp at hRpos
end AhlbergHoffman.A2.PartA
