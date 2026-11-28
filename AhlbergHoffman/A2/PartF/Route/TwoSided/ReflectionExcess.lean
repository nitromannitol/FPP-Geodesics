/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.TwoSided.ReflectionEvents
public import AhlbergHoffman.A2.PartF.Stmt.Telescoping
public import AhlbergHoffman.A2.PartF.Route.Telescoping.Basic

/-!
# Crossing excess for the heavy-bin family

Apply the first telescoping statement on an invariant measurable restriction, transfer
the relation back almost surely, and convert its integral bound to a lower integral.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Measurable crossing-excess functions with the telescoping bound. -/
theorem Route.F434 (hF321 : Stmt.F321) (hF233 : Stmt.F233)
    (hF330 : Stmt.F330) (hF231 : Stmt.F231) : Stmt.F434 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc Bfam hBfam H₀ hH₀
  have hH : (1 : ℝ) ≤ H₀ := by exact_mod_cast hH₀
  have hex : ∀ α β : Slope, IsRationalBin μ Q J α β →
      ∃ X : Config → ℝ, Measurable X ∧
        (∀ᵐ ω ∂P, 0 ≤ X ω ∧ IsCrossingExcess (H₀ : ℝ) C α β
          (Bfam (H₀ : ℝ) (J.openBin μ α β)) 0 ω (X ω)) ∧
        ∫⁻ ω, ENNReal.ofReal (X ω) ∂P ≤
          ENNReal.ofReal ((ell (H₀ : ℝ) : ℝ) * (Chart.r β - Chart.r α)) := by
    intro α β hI
    obtain ⟨B, hB, heq⟩ := TwoSidedAux.exists_binEventFamily_ae_eq hF233 hF330
      P hP hμ hQ hC hJ hc hI hH (TwoSidedAux.openBin_subset_int_of_homeomorph hF231 hJ hI)
    obtain ⟨_, hnonneg, X, hXm, hXrel, hXi, hXbound⟩ := hF321 P hP hμ hQ hC hJ hI hH hB
    have hpoint : ∀ᵐ ω ∂P, 0 ≤ X ω ∧ IsCrossingExcess (H₀ : ℝ) C α β
        (Bfam (H₀ : ℝ) (J.openBin μ α β)) 0 ω (X ω) := by
      filter_upwards [heq, hXrel, hnonneg] with ω heq hX hnn
      have hmem : ∀ y, ω ∈ B y ↔ ω ∈ Bfam (H₀ : ℝ) (J.openBin μ α β) y := by
        intro y
        rw [hBfam]
        exact heq y
      exact ⟨(hnn 0 (TelescopingAux.zero_mem_horizLattice _) _ hX).1,
        (TwoSidedAux.isCrossingExcess_congr hmem 0 (X ω)).mp hX⟩
    refine ⟨X, hXm, hpoint, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hXi (hpoint.mono fun _ h => h.1)]
    exact ENNReal.ofReal_le_ofReal hXbound
  have hchoose : ∀ α β : Slope, ∃ X : Config → ℝ, IsRationalBin μ Q J α β →
      Measurable X ∧
        (∀ᵐ ω ∂P, 0 ≤ X ω ∧ IsCrossingExcess (H₀ : ℝ) C α β
          (Bfam (H₀ : ℝ) (J.openBin μ α β)) 0 ω (X ω)) ∧
        ∫⁻ ω, ENNReal.ofReal (X ω) ∂P ≤
          ENNReal.ofReal ((ell (H₀ : ℝ) : ℝ) * (Chart.r β - Chart.r α)) := by
    intro α β
    by_cases hI : IsRationalBin μ Q J α β
    · obtain ⟨X, hX⟩ := hex α β hI
      exact ⟨X, fun _ => hX⟩
    · exact ⟨fun _ => 0, fun h => False.elim (hI h)⟩
  choose X hX using hchoose
  exact ⟨X, hX⟩

end AhlbergHoffman.A2.PartF
