/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.MonotoneLimitAuxVariation
public import AhlbergHoffman.A2.PartA.MonotoneLimitAuxCocycle

/-!
# The environmental graph of a limiting slope

The graph is obtained from the pointwise limiting cocycle by choosing tight
successors. Its coalescence is proved separately, for graphs in one contact sector.
All lemmas in this module are independent of that result.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem exists_calibrated_limit_graph (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {s : ℕ → Plane →L[ℝ] ℝ} {r : Plane →L[ℝ] ℝ}
    (hs : ∀ n, s n ∈ slopeSet P)
    (ho : StrictMono (fun n => (slopeComplex (s n)).arg) ∨
      StrictAnti (fun n => (slopeComplex (s n)).arg))
    (hlim : Tendsto s atTop (𝓝 r)) :
    ∃ (b : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
      (d : Config → (ℤ × ℤ) → (ℤ × ℤ)),
      R418.IsDominatedCocycle P R418.envAct id b ∧
      (∀ x, Measurable fun ω => d ω x) ∧
      (∀ ω z x, d (R418.envAct z ω) x = d ω (x + z)) ∧
      (∀ᵐ ω ∂P, ∀ x, arrowPath (d ω) x ∈ rays ω x) ∧
      (∀ᵐ ω ∂P, ∀ x i j, i ≤ j →
        b ω (arrowPath (d ω) x i) (arrowPath (d ω) x j) =
          (passageTime ω (arrowPath (d ω) x i) (arrowPath (d ω) x j) : ℝ)) ∧
      (∀ᵐ ω ∂P, R418.AsympLinearTo (b ω 0) r) ∧
      IsSupporting μ r ∧
      ∀ᵐ ω ∂P, ∀ x, dir (arrowPath (d ω) x) ⊆ contactArc μ r := by
  classical
  choose G hG using hs
  choose B hB hBrec hBmean using fun n => exists_canonical_busemann_cocycle P hP (hG n)
  have hconv : ∀ᵐ ω ∂P, ∀ x y, ∃ c : ℝ, Tendsto (fun n => B n ω x y) atTop (𝓝 c) :=
    ae_busemann_tendsto_of_strict_arg P hP hG ho
      (fun n => (hBrec n).mono fun _ hω => hω.1 0)
  obtain ⟨b, hb, hrec, -, hasym, -⟩ := exists_environmental_cocycle_limit P hP hB
    (fun n => (hBrec n).mono fun _ hω => hω.2) hconv hBmean hlim
  let d : Config → (ℤ × ℤ) → (ℤ × ℤ) := fun ω => firstTightDisplacement ω (b ω)
  have hd (x : ℤ × ℤ) : Measurable fun ω => d ω x :=
    measurable_firstTightDisplacement measurable_id hb.measurable x
  have hcov (ω : Config) (z x : ℤ × ℤ) : d (R418.envAct z ω) x = d ω (x + z) :=
    firstTightDisplacement_covariant (hb.covariant ω z) x
  have hpaths : ∀ᵐ ω ∂P, ∀ x,
      arrowPath (d ω) x ∈ rays ω x ∧
      ∀ i j, i ≤ j → b ω (arrowPath (d ω) x i) (arrowPath (d ω) x j) =
        (passageTime ω (arrowPath (d ω) x i) (arrowPath (d ω) x j) : ℝ) := by
    filter_upwards [hb.ae_additive, hb.ae_abs_le, hrec] with ω ha hdom hr x
    exact firstTightGraph_geodesic ha hdom hr x
  have hprops : ∀ᵐ ω ∂P, IsSupporting μ r ∧
      ∀ x, dir (arrowPath (d ω) x) ⊆ contactArc μ r := by
    filter_upwards [ae_isMetricConfig P hP, hμ, hb.ae_additive, hb.ae_abs_le, hrec,
      hasym, hpaths] with ω hω hshape ha hdom hr hlin hp
    have hsupport := isSupporting_of_isRecovering μ hω hshape ha hdom hr hlin
    refine ⟨hsupport.1, fun x => hsupport.2 _ ?_ (hp x).2⟩
    simpa only [arrowPath_zero] using (hp x).1
  have hr : IsSupporting μ r := hprops.exists.choose_spec.1
  exact ⟨b, d, hb, hd, hcov, hpaths.mono (fun _ hp x => (hp x).1),
    hpaths.mono (fun _ hp x => (hp x).2), hasym, hr, hprops.mono (fun _ hp => hp.2)⟩

theorem isCanonicalFamily_of_calibrated_arrowGraph (P : Measure Config)
    {d : Config → (ℤ × ℤ) → (ℤ × ℤ)}
    (hd : ∀ x, Measurable fun ω => d ω x)
    (hcov : ∀ᵐ ω ∂P, ∀ z x, d (R418.envAct z ω) x = d ω (x + z))
    (hgeo : ∀ᵐ ω ∂P, ∀ x, arrowPath (d ω) x ∈ rays ω x)
    (hcoal : ∀ᵐ ω ∂P, ∀ x y, Coalesce (arrowPath (d ω) x) (arrowPath (d ω) y))
    {b : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hcoc : ∀ᵐ ω ∂P, IsCocycle (b ω))
    (hcal : ∀ᵐ ω ∂P, ∀ x i j, i ≤ j →
      b ω (arrowPath (d ω) x i) (arrowPath (d ω) x j) =
        (passageTime ω (arrowPath (d ω) x i) (arrowPath (d ω) x j) : ℝ))
    {r : Plane →L[ℝ] ℝ} (hasym : ∀ᵐ ω ∂P, R418.AsympLinearTo (b ω 0) r) :
    IsCanonicalFamily P (fun ω => arrowPath (d ω)) r := by
  refine ⟨⟨measurable_pi_iff.mpr (fun x => measurable_pi_iff.mpr
    (fun k => measurable_arrowPath hd x k)), hgeo, ?_, hcoal⟩, ?_⟩
  · filter_upwards [hcov] with ω hω x z
    funext k
    rw [latticeShift_eq_shift]
    exact arrowPath_covariant (hω z) x k
  · filter_upwards [hgeo, hcoal, hcoc, hcal, hasym] with ω hg hco ha hca hl
    exact ⟨b ω, isBusemann_of_calibrated_coalescing hg hco ha hca 0, hl⟩

end AhlbergHoffman.A2.PartA
