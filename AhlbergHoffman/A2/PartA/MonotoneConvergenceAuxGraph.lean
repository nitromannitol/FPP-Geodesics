/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.MonotoneConvergenceAuxVariation
public import AhlbergHoffman.A2.PartA.MonotoneLimitAux

/-!
# The calibrated limit graph, retaining convergence of the given families' cocycles

This is the cocycle construction used for the limit of a monotone sequence of slopes,
now for the whole monotone sequence
and with its pointwise convergence retained. Coalescence is not asserted here.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem exists_calibrated_monotone_limit_graph (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {s : ℕ → Plane →L[ℝ] ℝ} {r : Plane →L[ℝ] ℝ}
    {Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGs : ∀ n, IsCanonicalFamily P (Gs n) (s n)) (hG : IsCanonicalFamily P G r)
    (hmono : (∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n))
    (hlim : Tendsto s atTop (𝓝 r)) :
    ∃ (B : ℕ → Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
      (b : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
      (d : Config → (ℤ × ℤ) → (ℤ × ℤ)),
      (∀ n, ∀ᵐ ω ∂P, IsBusemann ω (Gs n ω 0) (B n ω)) ∧
      R418.IsDominatedCocycle P R418.envAct id b ∧
      (∀ x, Measurable fun ω => d ω x) ∧
      (∀ ω z x, d (R418.envAct z ω) x = d ω (x + z)) ∧
      (∀ᵐ ω ∂P, ∀ x, arrowPath (d ω) x ∈ rays ω x) ∧
      (∀ᵐ ω ∂P, ∀ x i j, i ≤ j →
        b ω (arrowPath (d ω) x i) (arrowPath (d ω) x j) =
          (passageTime ω (arrowPath (d ω) x i) (arrowPath (d ω) x j) : ℝ)) ∧
      (∀ᵐ ω ∂P, R418.AsympLinearTo (b ω 0) r) ∧
      IsSupporting μ r ∧
      (∀ᵐ ω ∂P, ∀ x, dir (arrowPath (d ω) x) ⊆ contactArc μ r) ∧
      ∀ᵐ ω ∂P, ∀ x y, Tendsto (fun n => B n ω x y) atTop (𝓝 (b ω x y)) := by
  classical
  choose B hB hBrec hBmean using fun n => exists_canonical_busemann_cocycle P hP (hGs n)
  have hBus (n : ℕ) : ∀ᵐ ω ∂P, IsBusemann ω (Gs n ω 0) (B n ω) :=
    (hBrec n).mono fun _ hω => hω.1 0
  have hconv := ae_busemann_tendsto_of_monotone P hP hGs hG hmono hBus
  obtain ⟨b, hb, hrec, hclim, hasym, -⟩ := exists_environmental_cocycle_limit P hP hB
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
  have hdir : ∀ᵐ ω ∂P, ∀ x, dir (arrowPath (d ω) x) ⊆ contactArc μ r := by
    filter_upwards [ae_isMetricConfig P hP, hμ, hb.ae_additive, hb.ae_abs_le, hrec,
      hasym, hpaths] with ω hω hshape ha hdom hr hlin hp x
    have hsupport := isSupporting_of_isRecovering μ hω hshape ha hdom hr hlin
    exact hsupport.2 _ (by simpa only [arrowPath_zero] using (hp x).1) (hp x).2
  exact ⟨B, b, d, hBus, hb, hd, hcov, hpaths.mono (fun _ hp x => (hp x).1),
    hpaths.mono (fun _ hp x => (hp x).2), hasym,
    isSupporting_of_isCanonicalFamily P hP μ hμ hG, hdir, hclim⟩

end AhlbergHoffman.A2.PartA
