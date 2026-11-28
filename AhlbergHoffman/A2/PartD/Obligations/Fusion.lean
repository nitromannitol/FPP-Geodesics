/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.GapFamily
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.Selector

/-!
# Capped connector fusion and the all-root family `H_1^{J,-}`

Only two uses of fusion are stated: fusion for the classes given by a prefix cylinder inside some `𝒪_J`
without caps or connector conditions, with its Borel selector anchored at the root of the cylinder; and the
existence of the all-root family `H_1^{J,-}`.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

/-- **The family `H_1^{J,-}`**: under A2, for a component
`J = (a, b)` of `𝒮 \ D` with canonical families `G_a, G_b` there is a Borel family `H(ω) = (H ω x)_x`,
anchored at root `0`, which almost surely, whenever `𝒪_J(0)` is nonempty, is an all-root coalescent family
in `𝒪_J` (two root-`0` rays of `𝒪_J`; a prefix cylinder around one of them inside `𝒪_J`;
capped connector fusion's anchored Borel selector). -/
theorem exists_allRootFamily_in_gap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∃ H : Config → ℤ × ℤ → ℕ → ℤ × ℤ, (∀ x k, Measurable fun ω => H ω x k) ∧
      ∀ᵐ ω ∂P, (∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gb ω 0)) →
        IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0) := by
  exact exists_allRootFamily_in_gap_proof P hP hGa hGb

/-- **Capped connector fusion, for prefix cylinders**: under A2,
for canonical families `G` at the endpoints of every component of `𝒮 \ D`, there is a rule `Hsel v Q`,
Borel in `ω` for every root `v` and finite path `Q` from `v`, such that almost surely, for every component
`J = (a, b)`, every root `v` and every path `Q` whose cylinder `Cyl_v(Q)` is nonempty and lies in `𝒪_J(v)`,
`Hsel v Q ω` is an all-root coalescent family whose ray from `v` lies in `Cyl_v(Q)` (the constrained class
of the fusion proposition with no caps and no connector conditions; its common-tail calibration gives unique tight
successors). -/
theorem exists_fusion_selector (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (_hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    ∃ Hsel : ℤ × ℤ → List (ℤ × ℤ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
      (∀ v Q x k, Measurable fun ω => Hsel v Q ω x k) ∧
      ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b → ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)),
        (cyl ω v Q).Nonempty → (∀ g ∈ cyl ω v Q, EndsCCW (G a ω v) g (G b ω v)) →
        IsAllRootFamily ω (Hsel v Q ω) ∧ Hsel v Q ω v ∈ cyl ω v Q := by
  exact exists_fusion_selector_proof P hP G

end AhlbergHoffman.A2.PartD
