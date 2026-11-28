/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.Telescoping.Basic

/-!
# Jump support and recurrence

Bad slopes are excluded using equality of the two cocycles.
Poincaré recurrence is applied to height sublevel sets.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F530 (hF218 : Stmt.F218) (hF213 : Stmt.F213) : Stmt.F530 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF218 P hP hμ hQ hC hJ hO] with ω hω
  intro ρ hρ
  have hsm : ρ ∈ smoothSlopes μ (slopeSet P) Q := by
    refine ⟨hρ.1, ?_⟩
    intro hb
    apply hρ.2.2
    funext x y
    obtain ⟨_, _, hp, hm, _⟩ := hω ρ ⟨hb, hρ.2.1⟩ x y
    exact hp.trans hm.symm
  have ha := (hF213 P hP hμ hQ hJ.isChartArc).1 ⟨hsm, hρ.2.1⟩
  exact ⟨⟨⟨hsm, hρ.2.1⟩, ha.1⟩, ha.2⟩

theorem Route.F537 (hF233 : Stmt.F233) : Stmt.F537 := by
  intro P _ hP μ hμ Q hQ C hC J hJ H₀
  obtain ⟨hcov, hmeas⟩ := hF233 P hP hμ hQ hC hJ
  have hrec : ∀ H' : ℕ, ∀ᵐ ω ∂P,
      coneHeight C J ω 0 ≤ ((H' : ℝ) : EReal) →
      ∃ᶠ M : ℕ in atTop, coneHeight C J
        ((latticeShift (((ell (H₀ : ℝ) : ℤ), 0) : Vertex))^[M] ω) 0 ≤
          ((H' : ℝ) : EReal) := by
    intro H'
    exact (hP.ergodic.1 (((ell (H₀ : ℝ) : ℤ), 0) : Vertex)).conservative.ae_mem_imp_frequently_image_mem
        (measurableSet_le (hmeas 0) measurable_const).nullMeasurableSet
  filter_upwards [hcov, ae_all_iff.2 hrec] with ω hc hr H' hH'
  apply (hr H' hH').mono
  intro M hM
  rw [TelescopingAux.iterate_latticeShift] at hM
  rw [hc]
  convert hM using 1; congr 2
  ext <;> simp [mul_comm]

end AhlbergHoffman.A2.PartF
