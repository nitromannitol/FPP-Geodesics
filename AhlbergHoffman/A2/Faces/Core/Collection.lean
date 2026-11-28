/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsBusemann

/-!
# Measurably enumerated translation-covariant collections of ends

Part III, Lemma 2.1 (the collection `𝓗(U)` of Lemma `lem:collection`), Part III, Sections 4.2 and 4.3 (finite
unions and additional prescribed covariant families), and Part IV, Section 2.1
(the collection `𝓗` of both ends of the selected lines, indexed by site and sign).

A collection is enumerated by `ℕ` (repetitions allowed). `H i ω x` is the representative from `x` of the
`i`-th end in the configuration `ω`, and `B i ω` its Busemann function. The collection is measurable,
almost surely every member is a represented end (a ray from every vertex, all coalescing) with Busemann
function `B i ω`, and translating the weights permutes the members: every member of the translated
collection is a translate of a member, and conversely.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- `(H, B)` is a measurably enumerated translation-covariant collection of represented ends with their
Busemann functions (Part III, Lemma 2.1; Part II, Section 5.1; Part IV, Section 2.1). -/
def IsEndCollection (P : Measure Config) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) : Prop :=
  (∀ i, Measurable (H i)) ∧ (∀ i x y, Measurable fun ω => B i ω x y) ∧
    (∀ᵐ ω ∂P, ∀ i, IsRepresentedEnd ω (H i ω) ∧ IsBusemann ω (H i ω 0) (B i ω)) ∧
    (∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (i : ℕ), ∃ j : ℕ,
      ∀ x k, H j (latticeShift z ω) x k = H i ω (x + z) k - z) ∧
    ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (j : ℕ), ∃ i : ℕ,
      ∀ x k, H j (latticeShift z ω) x k = H i ω (x + z) k - z

end AhlbergHoffman.A2
