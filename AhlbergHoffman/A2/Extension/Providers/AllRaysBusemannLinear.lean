/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.PartA
public import AhlbergHoffman.A2.PartE.Obligations.GapEmptiness
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Main.RetainedLinear
public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxMain
public import AhlbergHoffman.A2.PartA.RecoveringSupportAux
public import AhlbergHoffman.A2.PartA.SkeletonAux
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# Proof of `AhlbergHoffman.A2.all_rays_busemann_linear`

Theorem 2.5 of Ahlberg and Hoffman under A2. Take the canonical families `G` of a label skeleton
`Q` (`PartA.exists_labelSkeleton_canonical`). Every complementary end interval is almost surely
empty, so every ray at every root is retained, and `retained_busemann_linear` gives each ray a
label `ℓ ∈ D` with a linearity bound uniform over all roots and rays. At the test root `0` this
bound shows that `B_g` is asymptotically linear to `ℓ`; the supporting and contact-arc properties
follow from the calibrated cocycle lemma of `PartA`, and the slope is unique
(`PartA.busemannLinearTo_unique`).
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Extension.Providers.AllRaysBusemannLinear

/-- **Theorem 2.5 of Ahlberg and Hoffman under A2.** Under A2, almost surely:
every ray `g` from every root has a unique slope `ρ ∈ D` that is supporting, to which `B_g` is
asymptotically linear, and whose contact arc `S_ρ` contains `Dir(g)`; and for each test root `x`
and `ε > 0` there is `N` with `|B_g(x, x + z) − ρ(z)| ≤ ε |z|` for `|z| ≥ N`, for every ray `g`
from every root and every slope `ρ` to which `B_g` is asymptotically linear. -/
theorem all_rays_busemann_linear (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P,
      (∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∃! ρ : Plane →L[ℝ] ℝ, ρ ∈ slopeSet P ∧ IsSupporting μ ρ ∧
        BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ) ∧
      ∀ x : ℤ × ℤ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y,
        ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧ ∀ ρ : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω g ρ → ∀ z : ℤ × ℤ, N ≤ ‖toPlane z‖ →
            |B x (x + z) - ρ (toPlane z)| ≤ ε * ‖toPlane z‖ :=
  by
  obtain ⟨Q, G, hQ, hG⟩ := PartA.exists_labelSkeleton_canonical P hP
  have hGgap : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b :=
    fun a b hab => ⟨hG a hab.1, hG b hab.2.1⟩
  -- the end intervals of this version `G` are empty (the proof of `gap_end_intervals_empty`, repeated
  -- here): for each component, then on one event for the countably many components
  have hT0 : ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x) := by
    have hgap : ∀ ab ∈ {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap (slopeSet P) ab.1 ab.2},
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G ab.1 ω x) g (G ab.2 ω x) := by
      rintro ⟨a, b⟩ hab
      exact PartE.gap_end_interval_empty P hP hab (hGgap a b hab).1 (hGgap a b hab).2
    filter_upwards [(MeasureTheory.ae_ball_iff (PartA.countable_isGap P hP)).2 hgap] with ω hω a b hab
    exact hω (a, b) hab
  have hGQ : ∀ q ∈ Q, IsCanonicalFamily P (G q) q := fun q hq => hG q (hQ.1 hq)
  have hμ' : ∀ᵐ ω ∂P, Filter.Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| /
      ‖toPlane z‖) Filter.cofinite (nhds 0) := hμ
  filter_upwards [hT0, retained_busemann_linear P hP Q hQ G hGQ, ae_isMetricConfig P hP, hμ']
    with ω h0 hret hmet hshape
  -- every ray at every root is retained since the end intervals are empty
  have hR : ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, IsRetained (slopeSet P) G ω g := fun y g hg a b hab => by
    rw [show g 0 = y from hg.1]
    exact h0 a b hab y g hg
  -- the label of a retained ray is its asymptotic slope (uniform clause at the test root 0)
  have hlab : ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∀ ℓ, IsLabel (slopeSet P) Q G ω g ℓ →
      BusemannLinearTo ω g ℓ := by
    intro y g hg ℓ hℓ
    obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
    refine ⟨B, hB, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hret.2.1 0 (ε / 2) (half_pos hε)
    obtain ⟨C, hC, hbound⟩ := hN y g hg (hR y g hg)
    have he : C = B := R418.isBusemann_unique hC hB
    filter_upwards [R418.tendsto_norm_toPlane_cofinite.eventually (Filter.eventually_ge_atTop N),
      R418.tendsto_norm_toPlane_cofinite.eventually (Filter.eventually_gt_atTop 0)] with z hz hn
    have herr := hbound ℓ hℓ z hz
    rw [he, zero_add] at herr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))]
    exact lt_of_le_of_lt ((div_le_iff₀ hn).mpr herr) (half_lt_self hε)
  refine ⟨fun y g hg => ?_, fun x ε hε => ?_⟩
  · obtain ⟨ℓ, hℓ, -⟩ := hret.1 y g hg (hR y g hg)
    obtain ⟨B, hB, hBlin⟩ := hlab y g hg ℓ hℓ
    obtain ⟨hsup, hdir⟩ := PartA.isSupporting_contactArc_of_calibratedCocycleRay μ hmet hshape
      (isCocycle_of_isBusemann hB) (isDominated_of_isBusemann hB) hBlin (g := g) ⟨rfl, hg.2⟩
      (fun i j hij => R418.isBusemann_calibration hB hg.2 hij)
    exact ⟨ℓ, ⟨hℓ.1, hsup, ⟨B, hB, hBlin⟩, hdir⟩,
      fun ρ hρ => PartA.busemannLinearTo_unique hρ.2.2.1 ⟨B, hB, hBlin⟩⟩
  · obtain ⟨N, hN⟩ := hret.2.1 x ε hε
    refine ⟨N, fun y g hg => ?_⟩
    obtain ⟨B, hB, hbound⟩ := hN y g hg (hR y g hg)
    refine ⟨B, hB, fun ρ hρ z hz => ?_⟩
    obtain ⟨ℓ, hℓ, -⟩ := hret.1 y g hg (hR y g hg)
    rw [PartA.busemannLinearTo_unique hρ (hlab y g hg ℓ hℓ)]
    exact hbound ℓ hℓ z hz

end AhlbergHoffman.A2.Extension.Providers.AllRaysBusemannLinear
