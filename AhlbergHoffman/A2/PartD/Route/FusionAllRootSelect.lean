/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.FusionAllRootBorel
public import AhlbergHoffman.A2.PartD.Route.FusionClassBorel
public import AhlbergHoffman.A2.PartD.Route.FusionClassSelect

/-!
# Borel selection of the all-root family

The construction of `exists_borel_allRootFamily_of_classes` with the Borel nonemptiness test and the Borel
lexicographically least member of the fusion classes (`measurableSet_fusionClass_nonempty_proof`,
`exists_borel_lexLeast_fusionClass_proof`).
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

/-- **Borel selection of the all-root family**, anchored at the root of the cylinder. -/
theorem exists_borel_allRootFamily_proof (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) :
    ∃ Hrule : Config → ℤ × ℤ → ℕ → ℤ × ℤ, (∀ x k, Measurable fun ω => Hrule ω x k) ∧
      ∀ ω, (cyl ω v Q).Nonempty → (∀ (C : List Connector) (x : ℤ × ℤ), ¬ FusionFailure ω v Q C x) →
        IsAllRootFamily ω (Hrule ω) ∧ Hrule ω v ∈ cyl ω v Q :=
  exists_borel_allRootFamily_of_classes v Q (measurableSet_fusionClass_nonempty_proof v Q)
    (exists_borel_lexLeast_fusionClass_proof v Q)

end AhlbergHoffman.A2.PartD
