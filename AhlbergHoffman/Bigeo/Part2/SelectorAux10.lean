/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.SelectorAux9
public import AhlbergHoffman.Bigeo.Part2.SelectorAux4
public import AhlbergHoffman.Bigeo.Part2.LabelMeasAux2

/-!
# Selector helpers 10: the selector from a closed family (topic `Selector`, P2-13, step S3)

`exists_selector_of_facts`: given P1-12 for the alphabet `Fin 16 ≃ Fin 4 × Fin 4`, measurable reference rays
`a, b`, and the almost sure facts `SelFacts`, there is a measurable selector `sel` with its label `lab`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The equivalence between the alphabets. -/
def alph : Fin 16 ≃ Fin 4 × Fin 4 := (finProdFinEquiv (m := 4) (n := 4)).symm

/-- The family over the alphabet `Fin 16`. -/
def selF16 (J : Chart μ D₀) (H₀ : ℕ) (a b : Config → ℕ → ℤ × ℤ) (ω : Config) : Set (ℕ → Fin 16) :=
  {ξ | (fun n => alph (ξ n)) ∈ selF J H₀ a b ω}

theorem isFClosed_selF16 (J : Chart μ D₀) (H₀ : ℕ) {a b : Config → ℕ → ℤ × ℤ}
    (ha : ∀ n, Measurable fun ω => a ω n) (hb : ∀ n, Measurable fun ω => b ω n) :
    IsFClosed (fun ω => selF16 J H₀ a b ω) := by
  refine ⟨fun k u => selE J H₀ a b k (fun i => alph (u i)), fun k u => measurableSet_selE J H₀ ha hb k _,
    fun ω => ?_⟩
  ext ξ
  have := selF_eq J H₀ a b ω
  have h2 : ξ ∈ selF16 J H₀ a b ω ↔ (fun n => alph (ξ n)) ∈ selF J H₀ a b ω := Iff.rfl
  rw [h2, this]
  rfl

end AhlbergHoffman.Bigeo.Part2
