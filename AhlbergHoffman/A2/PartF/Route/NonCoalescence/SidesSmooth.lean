/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Sides
public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction

/-!
# The non-coalescence bound: the slope is smooth and accumulated from the right

* `Route.F446`: a bad slope `ρ ∈ D_bad ∩ int(J)` has `G_{ρ+} = G_ρ`, and the
  canonical rays `G_ρ(x₁)`, `G_ρ(x₂)` coalesce (simultaneously for the countably many bad slopes), so
  `end(g₂) = end(g₁)`, which contradicts the strict cut order; hence `ρ ∈ D_sm`, and a smooth slope of `int(J)` is
  accumulated from the right.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace NonCoalescenceAux

/-- The bad slopes are slopes of the slope set. -/
theorem badSlopes_subset {μ : PlaneNorm} {D Q : Set Slope} (hQ : Q ⊆ D) : badSlopes μ D Q ⊆ D := by
  rintro r ((⟨h, -⟩ | ⟨h, -⟩) | h)
  · exact h
  · exact h
  · exact hQ h

end NonCoalescenceAux

/-- **The slope `ρ` is smooth and accumulated from the right.** -/
theorem Route.F446 (hF134 : Stmt.F134) (hF213 : Stmt.F213) (hF218 : Stmt.F218) : Stmt.F446 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have hcount : (badSlopes μ (slopeSet P) Q ∩ J.int μ).Countable :=
    ((hF134 P hP hμ hQ).2.2.2).mono Set.inter_subset_left
  have hcoal : ∀ᵐ ω ∂P, ∀ r ∈ badSlopes μ (slopeSet P) Q ∩ J.int μ,
      ∀ x y : Vertex, Coalesce (C.G r ω x) (C.G r ω y) := by
    rw [ae_ball_iff hcount]
    intro r hr
    filter_upwards [(hC r (NonCoalescenceAux.badSlopes_subset hQ.1 hr.1)).1.1.2.2.2] with ω h x y
    exact h x y
  filter_upwards [hF218 P hP hμ hQ hC hJ hO, hcoal] with ω h218 hc
  intro ρ hρ x₁ x₂ hlt
  by_cases hbad : ρ ∈ badSlopes μ (slopeSet P) Q
  · exfalso
    have hr : ρ ∈ badSlopes μ (slopeSet P) Q ∩ J.int μ := ⟨hbad, hρ.2⟩
    have h1 := (h218 ρ hr x₁ x₁).1
    have h2 := (h218 ρ hr x₂ x₂).1
    rw [h1, h2] at hlt
    exact NonCoalescenceAux.not_coalesce_of_cutLT hlt (PartA.coalesce_symmetric (hc ρ hr x₁ x₂))
  · have hsm : ρ ∈ smoothSlopes μ (slopeSet P) Q := ⟨hρ.1, hbad⟩
    exact ⟨hsm, ((hF213 P hP hμ hQ hJ.isChartArc).1 ⟨hsm, hρ.2⟩).2⟩

end AhlbergHoffman.A2.PartF
