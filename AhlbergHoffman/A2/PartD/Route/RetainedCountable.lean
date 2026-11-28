/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.SkeletonAux
public import AhlbergHoffman.A2.Surface.Main.FixedSlopeUniqueness
public import AhlbergHoffman.A2.Surface.Main.RetainedLinear
public import AhlbergHoffman.Infra.Shape.Theorem

/-!
# Retained rays are countable when `D` is countable

Each retained ray is Busemann-linear to its label in `D`, and a ray Busemann-linear to a slope
in the countable set `D` is the canonical ray of that slope, so the retained rays at a root lie
in a countable image.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman AhlbergHoffman.A2

private theorem retainedCountable_busemannLinearTo (ω : Config) (g : ℕ → ℤ × ℤ)
    (r : Plane →L[ℝ] ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧
      ∀ z : ℤ × ℤ, N ≤ ‖toPlane z‖ → |B 0 (0 + z) - r (toPlane z)| ≤ ε * ‖toPlane z‖)
    : BusemannLinearTo ω g r := by
  obtain ⟨N₁, B, hB, -⟩ := h 1 one_pos
  refine ⟨B, hB, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, B', hB', hN⟩ := h (ε / 2) (half_pos hε)
  have hBB : B' = B := by
    funext x y
    exact tendsto_nhds_unique (hB' x y) (hB x y)
  subst hBB
  filter_upwards [tendsto_atTop.1 Shape.tendsto_norm_toPlane_cofinite (max N 1)] with z hz
  have h1 : N ≤ ‖toPlane z‖ := le_trans (le_max_left _ _) hz
  have hpos : 0 < ‖toPlane z‖ := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hz)
  have := hN z h1
  rw [zero_add] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hpos]
  nlinarith

theorem ae_countable_retained_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hD : (slopeSet P).Countable) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ slopeSet P, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ IsRetained (slopeSet P) G ω g}.Countable := by
  obtain ⟨Q, -, hQ, -⟩ := AhlbergHoffman.A2.PartA.exists_labelSkeleton_canonical P hP
  have h1 := retained_busemann_linear P hP Q hQ G (fun q hq => hG q (hQ.1 hq))
  have h2 := fixed_slope_uniqueness P hP (slopeSet P) hD G hG
  filter_upwards [h1, h2] with ω hω hu x
  obtain ⟨hl, hb, -⟩ := hω
  refine (hD.image (fun r => G r ω x)).mono ?_
  rintro g ⟨hg, hret⟩
  obtain ⟨r, hr, -⟩ := hl x g hg hret
  refine ⟨r, hr.1, ?_⟩
  symm
  refine hu r hr.1 x g hg ?_
  refine retainedCountable_busemannLinearTo ω g r fun ε hε => ?_
  obtain ⟨N, hN⟩ := hb 0 ε hε
  obtain ⟨B, hB, hBN⟩ := hN x g hg hret
  exact ⟨N, B, hB, fun z hz => hBN r hr z hz⟩

end AhlbergHoffman.A2.PartD
