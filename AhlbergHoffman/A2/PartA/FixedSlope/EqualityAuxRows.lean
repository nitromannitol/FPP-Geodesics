/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxDrift
public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAux
public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxStabilization
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.R418.Rayb.Cocycle
public import AhlbergHoffman.R418.Trap.Shift

/-!
# Fixed-slope uniqueness: pointwise facts for columns of the discrepancy array

Deterministic statements about one environment: the order of a candidate against the reference
ray, the comparability of two candidates, and the drift of tails of the canonical ray.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

/-- Nonnegativity of an ordered column against the reference. -/
theorem fixed_row_nonneg {ω : Config} (hω : IsMetricConfig ω) (hties : fixedNoTies ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (g R0 : ℕ → fixedHalfPlane n a) (Bg Bref : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hg : IsRay ω (fixedUnderlying g))
    (hgf : Tendsto (fun k => normalCoord n (g k : Z2)) atTop atTop)
    (hBg : fixedRestrictedLimits ω (fixedHalfPlane n a) g Bg)
    (hR0 : fixedRestrictedRay ω (fixedHalfPlane n a) R0)
    (hR0f : Tendsto (fun k => normalCoord n (R0 k : Z2)) atTop atTop)
    (hBref : fixedRestrictedLimits ω (fixedHalfPlane n a) R0 Bref)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (i : ℤ)
    (hi : 0 < σ * (Bg (p i) (p (i + 1)) - Bref (p i) (p (i + 1)))) :
    ∀ k : ℤ, 0 ≤ σ * (Bg (p k) (p (k + 1)) - Bref (p k) (p (k + 1))) := by
  have ho1 := fixed_restricted_order hω hties n hn a p hp g R0
    (fixedRestrictedRay_of_isRay hg) hR0 hgf hR0f Bg Bref hBg hBref
  have ho2 := fixed_restricted_order hω hties n hn a p hp R0 g hR0
    (fixedRestrictedRay_of_isRay hg) hR0f hgf Bref Bg hBref hBg
  intro k
  rcases hσ with rfl | rfl
  · rcases ho1.1 with h | h
    · have := ho1.2 h i (i + 1) (by omega)
      linarith
    · have := ho2.2 h k (k + 1) (by omega)
      linarith
  · rcases ho1.1 with h | h
    · have := ho1.2 h k (k + 1) (by omega)
      linarith
    · have := ho2.2 h i (i + 1) (by omega)
      linarith

/-- Two columns are comparable. -/
theorem fixed_row_compare {ω : Config} (hω : IsMetricConfig ω) (hties : fixedNoTies ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (g₁ g₂ : ℕ → fixedHalfPlane n a) (B₁ B₂ Bref : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hg₁ : IsRay ω (fixedUnderlying g₁)) (hg₂ : IsRay ω (fixedUnderlying g₂))
    (hf₁ : Tendsto (fun k => normalCoord n (g₁ k : Z2)) atTop atTop)
    (hf₂ : Tendsto (fun k => normalCoord n (g₂ k : Z2)) atTop atTop)
    (hB₁ : fixedRestrictedLimits ω (fixedHalfPlane n a) g₁ B₁)
    (hB₂ : fixedRestrictedLimits ω (fixedHalfPlane n a) g₂ B₂)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (∀ k : ℤ, σ * (B₁ (p k) (p (k + 1)) - Bref (p k) (p (k + 1))) ≤
        σ * (B₂ (p k) (p (k + 1)) - Bref (p k) (p (k + 1)))) ∨
      (∀ k : ℤ, σ * (B₂ (p k) (p (k + 1)) - Bref (p k) (p (k + 1))) ≤
        σ * (B₁ (p k) (p (k + 1)) - Bref (p k) (p (k + 1)))) := by
  have ho1 := fixed_restricted_order hω hties n hn a p hp g₁ g₂
    (fixedRestrictedRay_of_isRay hg₁) (fixedRestrictedRay_of_isRay hg₂) hf₁ hf₂ B₁ B₂ hB₁ hB₂
  have ho2 := fixed_restricted_order hω hties n hn a p hp g₂ g₁
    (fixedRestrictedRay_of_isRay hg₂) (fixedRestrictedRay_of_isRay hg₁) hf₂ hf₁ B₂ B₁ hB₂ hB₁
  rcases ho1.1 with h | h
  · have hle : ∀ k : ℤ, B₁ (p k) (p (k + 1)) ≤ B₂ (p k) (p (k + 1)) :=
      fun k => ho1.2 h k (k + 1) (by omega)
    rcases hσ with rfl | rfl
    · exact Or.inl (fun k => by linarith [hle k])
    · exact Or.inr (fun k => by linarith [hle k])
  · have hle : ∀ k : ℤ, B₂ (p k) (p (k + 1)) ≤ B₁ (p k) (p (k + 1)) :=
      fun k => ho2.2 h k (k + 1) (by omega)
    rcases hσ with rfl | rfl
    · exact Or.inr (fun k => by linarith [hle k])
    · exact Or.inl (fun k => by linarith [hle k])

/-- Boundary drift of a restricted ray that coalesces with a linear full ray. -/
theorem fixed_drift_of_coalesce_linear
    {ω : Config} (hω : IsMetricConfig ω) (μ : PlaneNorm)
    (hshape : R418.UniformShape μ ω) (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (n : Z2) (hn : n ∈ eightNormals)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (κ : ℝ) (hκ : 0 < κ)
    (hgap : ∀ s : ℝ, κ * |s| ≤ μ.1 (s • toPlane (fixedTau n)) - r (s • toPlane (fixedTau n)))
    (a : Z2) (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (S : ℤ → ℝ)
    (hbound : ∀ i j : ℤ, i ≤ j →
      (fixedRestrictedTime ω (fixedHalfPlane n a) (p i) (p j)).toReal ≤ S j - S i)
    (hS : ∃ m : ℝ, Tendsto (fun j : ℤ => (S j - m * j) / |(j : ℝ)|) cofinite (𝓝 0))
    (G0 : ℕ → Z2) (hG0 : G0 ∈ rays ω (G0 0)) (hlin : BusemannLinearTo ω G0 r)
    (h : ℕ → fixedHalfPlane n a) (hc : Coalesce (fixedUnderlying h) G0)
    (Bh : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hBh : fixedRestrictedLimits ω (fixedHalfPlane n a) h Bh) :
    fixedBoundaryDrift r n p Bh := by
  obtain ⟨i, j, hij⟩ := hc
  let g' : ℕ → fixedHalfPlane n a := fun k => h (i + k)
  have hu : fixedUnderlying g' = fun k => G0 (j + k) := by
    funext k
    exact hij k
  have hray : IsRay ω (fixedUnderlying g') := by
    rw [hu]
    exact (R418.Trap.mem_rays_suffix hG0 j).2
  have hcoal : Coalesce (fixedUnderlying h) (fixedUnderlying g') := ⟨i, 0, fun k => by
    simp [g', fixedUnderlying]⟩
  have hlin' : BusemannLinearTo ω (fixedUnderlying g') r := by
    obtain ⟨b, hb, hbl⟩ := hlin
    refine ⟨b, ?_, hbl⟩
    rw [hu]
    exact R418.IsBusemann.of_coalesce hb ⟨j, 0, fun k => by simp⟩
  exact fixed_drift_of_linear hω μ hshape r hr n hn hpos κ hκ hgap a p hp S hbound hS g' hray
    hlin' Bh (fixedRestrictedLimits_of_coalesce hBh hcoal)

end AhlbergHoffman.A2.PartA
