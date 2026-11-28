/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.InnerSupport
public import AhlbergHoffman.A2.PartC.Barrier.InnerGapRays
public import AhlbergHoffman.A2.PartC.Barrier.EndIntervals

/-! # Inner rays converging to the endpoint canonical rays

The canonical-slope construction uses the contact-arc statement for canonical rays, the
comparison of the order of ends with the order of slopes, and the convergence statement for
monotone slope sequences only through the displayed hypotheses. The nonempty-gap construction
uses the rooted gap approximation and the dichotomy for gaps, on one common full event for every
approximation index.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem expectation_canonical_inner_approximation (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (μ : PlaneNorm)
    (hA15 : ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
        EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hA31 : ∀ (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ), (∀ n, s n ∈ slopeSet P) →
      ((∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
        ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n)) →
      Tendsto s atTop (𝓝 r) →
      ∀ (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        (∀ n, IsCanonicalFamily P (Gs n) (s n)) → IsCanonicalFamily P G r →
        ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, Tendsto (fun n => Gs n ω x) atTop (𝓝 (G ω x))) ∧
          ∃ (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
            (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) ∧ IsBusemann ω (G ω 0) B ∧
            ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y)
    {p : Plane} (hcorner : IsCorner μ p)
    {rm rp r : Plane →L[ℝ] ℝ}
    {Gm Gp G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm rm) (hGp : IsCanonicalFamily P Gp rp)
    (hG : IsCanonicalFamily P G r) (s : ℕ → Plane →L[ℝ] ℝ)
    (hs : ∀ n, s n ∈ slopeSet P ∩ supportInterior μ p ∧ SlopeCCW rm (s n) rp)
    (hmono : (∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n))
    (hlim : Tendsto s atTop (𝓝 r)) :
    ∃ K : ℕ → Config → ℕ → ℤ × ℤ,
      (∀ n k, Measurable fun ω => K n ω k) ∧
      (∀ᵐ ω ∂P, ∀ n, K n ω ∈ rays ω 0 ∧ dir (K n ω) = {‖p‖⁻¹ • p} ∧
        EndsCCW (Gm ω 0) (K n ω) (Gp ω 0)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => K n ω) atTop (𝓝 (G ω 0)) := by
  classical
  choose Gs hGs using fun n => (hs n).1.1
  let K : ℕ → Config → ℕ → ℤ × ℤ := fun n ω => Gs n ω 0
  refine ⟨K, fun n k => (measurable_pi_apply k).comp
    ((measurable_pi_apply 0).comp (hGs n).1.1), ?_, ?_⟩
  · have hgeo := ae_all_iff.mpr fun n => (hGs n).1.2.1
    have hdir := ae_all_iff.mpr fun n => hA15 (hGs n)
    have horder := ae_all_iff.mpr fun n => hA21 hGm (hGs n) hGp
    filter_upwards [ae_isMetricConfig P hP, hgeo, hdir, horder] with ω hω hg hd ho n
    have hsingle := Barrier.contactArc_eq_singleton_of_supportInterior_corner hcorner (hs n).1.2
    have hKdir : dir (K n ω) = {‖p‖⁻¹ • p} := by
      apply (R418.Sector.dir_nonempty
        (Glue.isRay_planar hω.1 (hg n 0).2).tendsto_cofinite).subset_singleton_iff.mp
      rw [← hsingle]
      exact hd n 0
    exact ⟨hg n 0, hKdir, (ho n 0).mpr (hs n).2⟩
  · exact (hA31 s r (fun n => (hs n).1.1) hmono hlim Gs G hGs hG).mono
      (fun _ h => h.1 0)

end AhlbergHoffman.A2.PartC
