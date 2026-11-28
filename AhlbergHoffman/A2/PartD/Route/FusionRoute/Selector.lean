/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.FailureNull
public import AhlbergHoffman.A2.PartD.Route.FusionAllRootSelect

/-!
# All-root fusion selectors

The simultaneous no-failure event supplies an all-root family through every nonempty cylinder.
The version restricted to cylinders inside a canonical gap follows immediately.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

/-- One measurable rule for every rooted cylinder, on a common full event. -/
theorem exists_fusion_selector_all (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ Hsel : ℤ × ℤ → List (ℤ × ℤ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
      (∀ v Q x k, Measurable fun ω => Hsel v Q ω x k) ∧
      ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
        IsAllRootFamily ω (Hsel v Q ω) ∧ Hsel v Q ω v ∈ cyl ω v Q := by
  choose H hm hs using exists_borel_allRootFamily_proof
  refine ⟨H, hm, ?_⟩
  filter_upwards [ae_not_fusionFailure P hP] with ω hω
  intro v Q hne
  exact hs v Q ω hne (hω v Q)

/-- The same selector serves every cylinder lying inside a canonical gap. -/
theorem exists_fusion_selector_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ) :
    ∃ Hsel : ℤ × ℤ → List (ℤ × ℤ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
      (∀ v Q x k, Measurable fun ω => Hsel v Q ω x k) ∧
      ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b → ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)),
        (cyl ω v Q).Nonempty → (∀ g ∈ cyl ω v Q, EndsCCW (G a ω v) g (G b ω v)) →
        IsAllRootFamily ω (Hsel v Q ω) ∧ Hsel v Q ω v ∈ cyl ω v Q := by
  obtain ⟨H, hm, hs⟩ := exists_fusion_selector_all P hP
  refine ⟨H, hm, ?_⟩
  filter_upwards [hs] with ω hω
  intro a b hab v Q hne _hinside
  exact hω v Q hne

end AhlbergHoffman.A2.PartD
