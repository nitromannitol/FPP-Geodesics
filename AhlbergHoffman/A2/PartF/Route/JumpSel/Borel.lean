/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.Interface
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicMeasurable
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux

/-!
# Borel selection events for jumps

Substitution of a measurable slope selector into the jointly Borel one-sided
coordinates, on their Borel domain. These are helper implications from the
explicit hypotheses of the statements.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpSelAux

/-- Pull back a Borel predicate along a slope selector on its admissible domain. -/
theorem measurableSet_jump_selector_pullback {E : Set Config} {I : Set Slope}
    (hE : MeasurableSet E) (hI : MeasurableSet I) {r : Config → Slope}
    (hr : Measurable r) {f : Config → Slope → Prop}
    (hf : MeasurableSet {v : E × I | f v.1 v.2}) :
    MeasurableSet {ω | ω ∈ E ∧ r ω ∈ I ∧ f ω (r ω)} := by
  let K := E ∩ r ⁻¹' I
  have hK : MeasurableSet K := hE.inter (hI.preimage hr)
  let pair : K → E × I := fun ω => (⟨ω.val, ω.property.1⟩, ⟨r ω, ω.property.2⟩)
  have hpair : Measurable pair := measurable_subtype_coe.subtype_mk.prodMk
    ((hr.comp measurable_subtype_coe).subtype_mk)
  have hh := MeasurableSet.subtype_image hK (hf.preimage hpair)
  convert hh using 1
  ext ω
  constructor
  · rintro ⟨he, hi, hfω⟩
    exact ⟨⟨ω, he, hi⟩, hfω, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.property.1, v.property.2, hv⟩

/-- The selection events of the jump selector are Borel on a common full event. -/
theorem selectedJumpBorel (hF213 : Stmt.F213) (hF214 : Stmt.F214)
    (hF222 : Stmt.F222) : SelectedJumpBorel := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO r hr
  have hI := AnchoredExcessRedrawAux.measurableSet_slope_domain hF213 hF214 P hP hμ hQ hJ
  obtain ⟨E, hE, hPE, hjoint⟩ := hF222 P hP hμ hQ hC hJ hO
  refine ⟨E, hE, (mem_ae_iff_prob_eq_one hE).1 (ae_iff.2 hPE), ?_⟩
  intro a b r₁ r₂ c
  apply measurableSet_jump_selector_pullback hE hI hr
    (f := fun ω σ => (r₁ : ℝ) < Chart.r σ ∧ Chart.r σ < (r₂ : ℝ) ∧
      c < O.Bp σ ω a b - O.Bm σ ω a b)
  have hcoord : Measurable (fun v : E × ↥(slopeSet P ∩ J.int μ) => Chart.r v.2) :=
    OneSidedLimitsAux.continuous_r.measurable.comp (measurable_subtype_coe.comp measurable_snd)
  exact (measurableSet_lt measurable_const hcoord).inter
    ((measurableSet_lt hcoord measurable_const).inter
      (measurableSet_lt measurable_const ((hjoint a b).2.2.1.sub (hjoint a b).2.2.2.1)))

end JumpSelAux
end AhlbergHoffman.A2.PartF
