/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.FlowValue

/-!
# Measurable extensions for kernel integrals and countable infima

These functions are versions used in measurability arguments. `phiMeanVersion` agrees
with the mean of the flow limit on its domain. `fOmegaVersion` agrees with the infimum `fOmega`
when every coded ray in the formula has an almost surely existing flow limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set

namespace AhlbergHoffman.A2.PartD

/-- The integral of the measurable flow-limit version. -/
noncomputable def phiMeanVersion (κ : Kernel Config FlowSpace) (ω : Config) (u : ℤ × ℤ)
    (g : ℕ → ℤ × ℤ) : ℝ := ∫ φ, psiVersion φ u g ∂(κ ω)

/-- The countable infimum formula with the kernel-integral version and the convention `inf ∅ = 0`. -/
noncomputable def fOmegaVersion (κ : Kernel Config FlowSpace)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) (h : ℕ → ℤ × ℤ) : ℝ :=
  sInf {x | ∃ (w : ℤ × ℤ) (Q : List (ℤ × ℤ)), 1 ≤ Q.length ∧ (cyl ω w Q).Nonempty ∧
    Q ≠ pathPrefix (Gm ω w) Q.length ∧ EndsCCW (Ga ω w) (gmax w Q ω) (Gb ω w) ∧
    EndsLE (Gm ω 0) h (gmax w Q ω) ∧ x = phiMeanVersion κ ω w (gmax w Q ω)}

/-- On configurations where every coded good ray has a limit, the infimum version is the infimum `fOmega`. -/
theorem fOmegaVersion_eq_of_domain (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) (h : ℕ → ℤ × ℤ)
    (hd : ∀ (w : ℤ × ℤ) (Q : List (ℤ × ℤ)), 1 ≤ Q.length → (cyl ω w Q).Nonempty →
      Q ≠ pathPrefix (Gm ω w) Q.length →
      ∀ᵐ φ ∂(κ ω), ∃ y, IsPsiLimit φ w (gmax w Q ω) y)
    (hne : (fIndex κ gmax Ga Gb Gm ω h).Nonempty) :
    fOmegaVersion κ gmax Ga Gb Gm ω h = fOmega κ gmax Ga Gb Gm ω h hne := by
  unfold fOmegaVersion fOmega
  congr 1
  ext x
  constructor
  · rintro ⟨w, Q, h1, h2, h3, h4, h5, h6⟩
    exact ⟨w, Q, h1, h2, h3, h4, h5, hd w Q h1 h2 h3, h6⟩
  · rintro ⟨w, Q, h1, h2, h3, h4, h5, _, h6⟩
    exact ⟨w, Q, h1, h2, h3, h4, h5, h6⟩

theorem ae_exists_isPsiLimit_of_stabGood {κ : Kernel Config FlowSpace}
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config}
    (hgood : ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ)) {u : ℤ × ℤ} {k : ℕ} {g : ℕ → ℤ × ℤ}
    (hk : 1 ≤ k) (hg : IsGoodRay (Gm ω u) ω u k g) :
    ∀ᵐ φ ∂(κ ω), ∃ y, IsPsiLimit φ u g y := by
  have ha : grid.Adj (g (k - 1)) (g k) := by
    simpa [Nat.sub_add_cancel hk] using hg.1.2.1 (k - 1)
  exact hgood.mono fun φ hφ => ⟨_, isPsiLimit_of_stabGood hφ hk hg ⟨_, ha⟩ rfl⟩

end AhlbergHoffman.A2.PartD
