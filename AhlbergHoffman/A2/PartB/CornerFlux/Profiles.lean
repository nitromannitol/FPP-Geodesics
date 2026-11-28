/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Closure
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IntegralVariation

/-! # The derivative integrals of a variation path -/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The derivative profile difference is the almost-everywhere derivative of the coordinate;
its absolute integral is at most `4 T(x, y)` and its integral is the endpoint difference. -/
theorem derivative_integrals
    {ω : Config} {Ga Gb : Config → Vertex → Ray}
    {L : ℝ} {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray}
    {Ba Bb : Cocycle}
    (hpath : VariationPath ω Ga Gb L B τ σ Ba Bb) :
    ∀ x y,
      (∫ t in (0:ℝ)..L, |Profile (fun _ r => B r) ω t y -
        Profile (fun _ r => B r) ω t x|) ≤
        4 * (passageTime ω x y : ℝ) ∧
      (∫ t in (0:ℝ)..L, Profile (fun _ r => B r) ω t y -
        Profile (fun _ r => B r) ω t x) = Bb x y - Ba x y := by
  intro x y
  have hL : 0 ≤ L := hpath.length_pos.le
  have hLip := fun a b => exists_lipschitzOnWith_coordinate
    (s := Icc 0 L) hpath.additive (fun e u v hu hv => hpath.edge_lipschitz e u v hu hv) a b
  obtain ⟨K, hK⟩ := hLip x y
  have hbx := hpath.boundedVariation_coordinate 0 x
  have hby := hpath.boundedVariation_coordinate 0 y
  have hbx' : BoundedVariationOn (fun t => B t 0 x) (uIcc 0 L) := by
    rwa [uIcc_of_le hL]
  have hby' : BoundedVariationOn (fun t => B t 0 y) (uIcc 0 L) := by
    rwa [uIcc_of_le hL]
  have hae : ∀ᵐ t ∂volume, t ∈ Ioo 0 L →
      Profile (fun _ r => B r) ω t y - Profile (fun _ r => B r) ω t x =
        deriv (fun r => B r x y) t := by
    filter_upwards [hbx'.ae_differentiableAt_of_mem_uIcc,
      hby'.ae_differentiableAt_of_mem_uIcc] with t hx hy ht
    have htm : t ∈ uIcc 0 L := by rw [uIcc_of_le hL]; exact ⟨ht.1.le, ht.2.le⟩
    have heq : (fun r => B r x y) =ᶠ[𝓝 t] fun r => B r 0 y - B r 0 x := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      exact hpath.coordinate_eq_sub hr x y
    rw [heq.deriv_eq]
    exact ((hy htm).hasDerivAt.sub (hx htm).hasDerivAt).deriv.symm
  have hcongr : (∫ t in (0:ℝ)..L, Profile (fun _ r => B r) ω t y -
        Profile (fun _ r => B r) ω t x) = ∫ t in (0:ℝ)..L, deriv (fun r => B r x y) t := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ L := by
      simpa using (Set.countable_singleton L).ae_notMem (volume : Measure ℝ)
    filter_upwards [hae, hne] with t ht hne htm
    rw [uIoc_of_le hL] at htm
    exact ht ⟨htm.1, lt_of_le_of_ne htm.2 hne⟩
  have hac : AbsolutelyContinuousOnInterval (fun r => B r x y) 0 L := by
    have : LipschitzOnWith K (fun r => B r x y) (uIcc 0 L) := by rwa [uIcc_of_le hL]
    exact this.absolutelyContinuousOnInterval
  have hvar := eVariationOn_eq_integral_abs_deriv hL hK
  have hcoord := hpath.coordinate_variation x y
  have hT : 0 ≤ 4 * (passageTime ω x y : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have habs : (∫ t in (0:ℝ)..L, |Profile (fun _ r => B r) ω t y -
        Profile (fun _ r => B r) ω t x|) = ∫ t in (0:ℝ)..L, |deriv (fun r => B r x y) t| := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ L := by
        simpa using (Set.countable_singleton L).ae_notMem (volume : Measure ℝ)
      filter_upwards [hae, hne] with t ht hne htm
      rw [uIoc_of_le hL] at htm
      rw [ht ⟨htm.1, lt_of_le_of_ne htm.2 hne⟩]
    rw [habs]
    rw [hvar] at hcoord
    exact (ENNReal.ofReal_le_ofReal_iff hT).mp hcoord
  · rw [hcongr, hac.integral_deriv_eq_sub, hpath.right_endpoint, hpath.left_endpoint]

end AhlbergHoffman.A2.PartB.CornerFlux
