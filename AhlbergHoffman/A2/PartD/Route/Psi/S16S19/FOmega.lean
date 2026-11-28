/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.LabelVersion

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartD.Route.Psi.S3S4
public import AhlbergHoffman.A2.PartD.Route.Psi.S11S13

/-!
# Pointwise properties of `F_ω`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set

namespace AhlbergHoffman.A2.PartD

theorem fOmegaVersion_congr_coalesce (κ : Kernel Config FlowSpace)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (ω : Config) {h h' : ℕ → ℤ × ℤ} (hc : Coalesce h h') :
    fOmegaVersion κ gmax Ga Gb Gm ω h = fOmegaVersion κ gmax Ga Gb Gm ω h' := by
  unfold fOmegaVersion
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  have hr : ∀ g : ℕ → ℤ × ℤ, Coalesce g g := fun g => ⟨0, 0, fun _ => rfl⟩
  refine exists_congr fun w => exists_congr fun Q => ?_
  rw [endsLE_congr (hr (Gm ω 0)) hc (hr (gmax w Q ω))]

theorem fOmegaVersion_mono (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (ω : Config) {h h' : ℕ → ℤ × ℤ} (hle : EndsLE (Gm ω 0) h h')
    (hne : ∃ (w : ℤ × ℤ) (Q : List (ℤ × ℤ)), 1 ≤ Q.length ∧ (cyl ω w Q).Nonempty ∧
      Q ≠ pathPrefix (Gm ω w) Q.length ∧ EndsCCW (Ga ω w) (gmax w Q ω) (Gb ω w) ∧
      EndsLE (Gm ω 0) h' (gmax w Q ω)) :
    fOmegaVersion κ gmax Ga Gb Gm ω h ≤ fOmegaVersion κ gmax Ga Gb Gm ω h' := by
  unfold fOmegaVersion
  obtain ⟨w, Q, h1, h2, h3, h4, h5⟩ := hne
  refine csInf_le_csInf ⟨0, ?_⟩ ⟨_, w, Q, h1, h2, h3, h4, h5, rfl⟩ ?_
  · rintro x ⟨w, Q, -, -, -, -, -, rfl⟩
    exact (phiMeanVersion_mem_Icc κ ω w _).1
  · rintro x ⟨w, Q, a1, a2, a3, a4, a5, a6⟩
    exact ⟨w, Q, a1, a2, a3, a4, hle.trans a5, a6⟩

theorem fOmegaVersion_eq_phiMeanVersion_of_isGoodRay {κ : Kernel Config FlowSpace} [IsMarkovKernel κ]
    {gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ} {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {ω : Config} (hω : IsMetricConfig ω) (hgood : ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ))
    (hmax : ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω))
    {u : ℤ × ℤ} {k : ℕ} {g : ℕ → ℤ × ℤ} (hk : 1 ≤ k) (hg : IsGoodRay (Gm ω u) ω u k g)
    (hgJ : EndsCCW (Ga ω u) g (Gb ω u)) :
    fOmegaVersion κ gmax Ga Gb Gm ω g = phiMeanVersion κ ω u g := by
  have hcyl : g ∈ cyl ω u (pathPrefix g k) := mem_cyl_pathPrefix hg.1 k
  have hlen : (pathPrefix g k).length = k := by simp [pathPrefix]
  have hne : pathPrefix g k ≠ pathPrefix (Gm ω u) (pathPrefix g k).length := by
    rw [hlen]; exact hg.2.1
  obtain ⟨hm1, hm2⟩ := hmax u (pathPrefix g k) ⟨g, hcyl⟩ hne
  have hgm : gmax u (pathPrefix g k) ω = g := by
    exact eq_of_isGoodRay_of_isMax hω hg hm1 hm2
  have hrefl : EndsLE (Gm ω 0) g g := Or.inl ⟨0, 0, fun _ => rfl⟩
  have hbdd : BddBelow {x | ∃ (w : ℤ × ℤ) (Q : List (ℤ × ℤ)), 1 ≤ Q.length ∧ (cyl ω w Q).Nonempty ∧
      Q ≠ pathPrefix (Gm ω w) Q.length ∧ EndsCCW (Ga ω w) (gmax w Q ω) (Gb ω w) ∧
      EndsLE (Gm ω 0) g (gmax w Q ω) ∧ x = phiMeanVersion κ ω w (gmax w Q ω)} := by
    refine ⟨0, ?_⟩
    rintro x ⟨w, Q, -, -, -, -, -, rfl⟩
    exact (phiMeanVersion_mem_Icc κ ω w _).1
  unfold fOmegaVersion
  apply le_antisymm
  · refine csInf_le hbdd ⟨u, pathPrefix g k, by rw [hlen]; exact hk, ⟨g, hcyl⟩, hne, ?_, ?_, ?_⟩
    · rw [hgm]; exact hgJ
    · rw [hgm]; exact hrefl
    · rw [hgm]
  · refine le_csInf ⟨phiMeanVersion κ ω u g, u, pathPrefix g k, by rw [hlen]; exact hk, ⟨g, hcyl⟩, hne,
      ?_, ?_, ?_⟩ ?_
    · rw [hgm]; exact hgJ
    · rw [hgm]; exact hrefl
    · rw [hgm]
    · rintro x ⟨w, Q, a1, a2, a3, a4, a5, rfl⟩
      obtain ⟨b1, b2⟩ := hmax w Q a2 a3
      have hgw : IsGoodRay (Gm ω w) ω w Q.length (gmax w Q ω) := isGoodRay_of_isMax a3 b1 b2
      exact phiMeanVersion_mono_of_stabGood hgood hk a1 hg hgw a5

end AhlbergHoffman.A2.PartD
