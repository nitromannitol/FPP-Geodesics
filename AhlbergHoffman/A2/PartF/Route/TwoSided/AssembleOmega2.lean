/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.TwoSided

/-!
# Assembly of the full event

Reflection and countable intersections of translated null events.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- The reflected right event is null. -/
theorem Route.F441 (hF439 : Stmt.F439) (hF440 : Stmt.F440) : Stmt.F441 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc Er El hEr hEl H₀ hH₀ α β hI
  obtain ⟨J', C', α', β', hJ', hC', hI', heq⟩ :=
    hF440 P hP hμ hQ hC hJ hc Er El hEr hEl hI
  rw [heq H₀ hH₀]
  exact hF439 P hP hμ hQ hC' hJ' hc Er El hEr H₀ hH₀ hI'

/-- All rational bins and all lattice translates avoid both null events. -/
theorem Route.F442 (hF432 : Stmt.F432) (hF439 : Stmt.F439)
    (hF441 : Stmt.F441) : Stmt.F442 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc Er El hEr hEl
  have hnull : ∀ᵐ ω ∂P, ∀ H₀ : ℕ, 1 ≤ H₀ → ∀ x : Vertex,
      ∀ α ∈ Q, ∀ β ∈ Q, IsRationalBin μ Q J α β →
        latticeShift x ω ∉ Er J C H₀ 0 α β ∧
        latticeShift x ω ∉ El J C H₀ 0 α β := by
    apply ae_all_iff.mpr
    intro H₀
    apply ae_all_iff.mpr
    intro hH₀
    apply ae_all_iff.mpr
    intro x
    apply (ae_ball_iff hQ.2.1).mpr
    intro α hα
    apply (ae_ball_iff hQ.2.1).mpr
    intro β hβ
    apply ae_all_iff.mpr
    intro hI
    have hr := measure_eq_zero_iff_ae_notMem.mp
      (hF439 P hP hμ hQ hC hJ hc Er El hEr H₀ hH₀ hI)
    have hl := measure_eq_zero_iff_ae_notMem.mp
      (hF441 P hP hμ hQ hC hJ hc Er El hEr hEl H₀ hH₀ hI)
    exact (hP.ergodic.1 x).quasiMeasurePreserving.ae (hr.and hl)
  filter_upwards [hnull, hF432 P hP hμ hQ hC hJ hc Er El hEr hEl] with ω hn hs
  intro H₀ hH₀ x α β hI
  have hn' := hn H₀ hH₀ x α hI.1 β hI.2.2.1 hI
  have hs' := hs H₀ hH₀ x α β hI
  exact ⟨fun h => hn'.1 (hs'.1.mp h), fun h => hn'.2 (hs'.2.mp h)⟩

end AhlbergHoffman.A2.PartF
