/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Measurable arrow paths and common cocycles on stationary extensions

These facts require neither independence nor ergodicity. The deterministic uniform
asymptote is inherited from the specified Busemann-linear ray at the origin.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartA

theorem measurable_arrowPath {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (x : ℤ × ℤ) (k : ℕ) : Measurable fun w => arrowPath (d w) x k := by
  exact R418.measurable_forwardPath
    (fun y => measurable_const.add (hd y)) x k

theorem arrowPath_covariant {d e : ℤ × ℤ → ℤ × ℤ} {z : ℤ × ℤ}
    (h : ∀ x, e x = d (x + z)) (x : ℤ × ℤ) (k : ℕ) :
    arrowPath e x k = arrowPath d (x + z) k - z := by
  apply R418.forwardPath_covariant
  intro y
  rw [h]
  abel

theorem exists_common_busemann_cocycle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π)
    {G : Ω → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : R418.IsCoalescingRayFamily Q τ π G)
    {r : Plane →L[ℝ] ℝ}
    (hr : ∀ᵐ w ∂Q, BusemannLinearTo (π w) (G w 0) r) :
    ∃ b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ, R418.IsDominatedCocycle Q τ π b ∧
      ∀ᵐ w ∂Q, (∀ x, IsBusemann (π w) (G w x) (b w)) ∧
        R418.AsympLinearTo (b w 0) r := by
  classical
  let B : Ω → ℤ × ℤ → ℤ × ℤ → ℝ := fun w x y =>
    limUnder atTop fun k =>
      (passageTime (π w) x (G w 0 k) : ℝ) - passageTime (π w) y (G w 0 k)
  have hBus : ∀ᵐ w ∂Q, ∀ x, IsBusemann (π w) (G w x) (B w) := by
    filter_upwards [hG.ae_mem_rays, hG.ae_coalesce] with w hgeo hcoal x
    obtain ⟨C, hC⟩ := R418.exists_isBusemann (π w) (hgeo 0).2
    have hB : IsBusemann (π w) (G w 0) (B w) := by
      intro u v
      change Tendsto _ _ (nhds (limUnder atTop _))
      rw [(hC u v).limUnder_eq]
      exact hC u v
    exact R418.IsBusemann.of_coalesce hB (hcoal 0 x)
  have hTm : ∀ x k, Measurable fun w => (passageTime (π w) x (G w 0 k) : ℝ) := by
    intro x k
    have hU : Measurable fun p : Config × (ℤ × ℤ) => (passageTime p.1 x p.2 : ℝ) :=
      measurable_from_prod_countable_left fun v => Shape.measurable_passageTime_real x v
    exact hU.comp (hE.measurable_factor.prodMk (hG.measurable 0 k))
  have hm : ∀ x y, AEMeasurable (fun w => B w x y) Q := by
    intro x y
    refine aemeasurable_of_tendsto_metrizable_ae'
      (fun k => ((hTm x k).sub (hTm y k)).aemeasurable) ?_
    filter_upwards [hBus] with w hw
    exact hw 0 x y
  have hcov : ∀ z, ∀ᵐ w ∂Q, ∀ x y, B (τ z w) x y = B w (x + z) (y + z) := by
    intro z
    filter_upwards [hBus, hE.ae_act z hBus] with w h₁ h₂ x y
    refine tendsto_nhds_unique (h₂ 0 x y) ((h₁ z (x + z) (y + z)).congr fun k => ?_)
    simp only [hG.covariant, zero_add, hE.passageTime_factor_act, sub_add_cancel]
  obtain ⟨b, hbm, hbc, hbae⟩ := hE.exists_covariant_cocycle hm hcov
  have hbBus : ∀ᵐ w ∂Q, ∀ x, IsBusemann (π w) (G w x) (b w) := by
    filter_upwards [hBus, hbae] with w h₁ h₂
    rwa [h₂]
  refine ⟨b, ⟨hbm, hbc, ?_, ?_⟩, ?_⟩
  · filter_upwards [hbBus] with w hw x y z
    exact R418.isBusemann_add (hw 0) x y z
  · filter_upwards [hbBus] with w hw x y
    exact R418.isBusemann_abs_le (hw 0) x y
  · filter_upwards [hbBus, hr] with w hw hlin
    refine ⟨hw, ?_⟩
    obtain ⟨C, hC, hCr⟩ := hlin
    rwa [R418.isBusemann_unique hC (hw 0)] at hCr

theorem exists_coalescing_arrowPath_modification {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π) {d : Ω → ℤ × ℤ → ℤ × ℤ}
    (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    (hcoal : ∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y)) :
    ∃ G : Ω → ℤ × ℤ → ℕ → ℤ × ℤ, R418.IsCoalescingRayFamily Q τ π G ∧
      ∀ᵐ w ∂Q, G w = arrowPath (d w) := by
  have hc : ∀ z, ∀ᵐ w ∂Q, ∀ x k,
      arrowPath (d (τ z w)) x k = arrowPath (d w) (x + z) k - z := by
    intro z
    filter_upwards [hcov] with w hw x k
    exact arrowPath_covariant (hw z) x k
  obtain ⟨G, hGm, hGc, hGeq⟩ := hE.exists_covariant_family
    (fun x k => (measurable_arrowPath hd x k).aemeasurable) hc
  refine ⟨G, ⟨⟨hGm, hGc, ?_⟩, ?_⟩, hGeq⟩
  · filter_upwards [hGeq, hgeo] with w he h
    rwa [he]
  · filter_upwards [hGeq, hcoal] with w he h
    rwa [he]

end AhlbergHoffman.A2.PartA
