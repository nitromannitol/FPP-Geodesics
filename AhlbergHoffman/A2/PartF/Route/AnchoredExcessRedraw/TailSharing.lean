/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcessRedraw
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartE.Infra.Excess.Lowering

/-!
# Passage times past a lowered edge

Apply the deterministic passage-time identity to the
canonical ray, on a Borel full event.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

namespace AnchoredExcessRedrawAux

/-- An almost sure predicate holds throughout a Borel full subevent. -/
theorem exists_borel_full_predicate {P : Measure Config} [IsProbabilityMeasure P]
    {p : Config → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∃ E : Set Config, MeasurableSet E ∧ P E = 1 ∧ ∀ ω ∈ E, p ω := by
  let E := (toMeasurable P {ω | ¬ p ω})ᶜ
  have hnull : P (toMeasurable P {ω | ¬ p ω}) = 0 := by
    rw [measure_toMeasurable]
    exact hp
  refine ⟨E, (measurableSet_toMeasurable P _).compl, ?_, ?_⟩
  · exact (mem_ae_iff_prob_eq_one (measurableSet_toMeasurable P _).compl).1
      (by simpa only [mem_ae_iff, compl_compl] using hnull)
  · intro ω hω
    by_contra hn
    exact hω (subset_toMeasurable P _ hn)

end AnchoredExcessRedrawAux

theorem Route.F660 (hF219 : Stmt.F219) : Stmt.F660 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs
  have hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧
      ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x, O.Gp ρ ω x ∈ rays ω x := by
    filter_upwards [ae_isMetricConfig P hP, hF219 P hP hμ hQ hC hJ hO] with ω hmet hcal
    refine ⟨hmet, fun ρ hρ => ?_⟩
    exact (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp only [mem_insert_iff, mem_singleton_iff, true_or])).2.2.1
  obtain ⟨E, hE, hEP, hgoodE⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  refine ⟨E, hE, hEP, ?_⟩
  intro ω hω ω' _ x₁ w₀ P₂ ρ n e s hρ _ _ _ _ _ _ _ heq _ _ hs _ j hj m hm
  subst ω'
  change (passageTime (Function.update ω e s) x₁ (O.Gp ρ ω x₁ m) : ℝ) = _
  exact PartE.passageTime_update_ray_of_edge (hgoodE ω hω).1 hs
    ((hgoodE ω hω).2 ρ hρ x₁) hj hm

end AhlbergHoffman.A2.PartF
