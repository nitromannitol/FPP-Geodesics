/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Stmt.Multiplicity

/-!
# Two-sided infinitude of the horizontal slope sets

The proof is conditional on the avoidance of the two events, the simultaneous full event and the finiteness of vertex slope sets.
Instantiate the right-empty and left-empty events by their defining formulas,
apply the statement on infinitely many heavy sites on the simultaneous full event, and intersect with the
vertex finiteness event.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- The statement follows from the event reduction, simultaneous event exclusion,
and finite vertex slope multiplicity. -/
theorem Route.F430 (hF431 : Stmt.F431) (hF442 : Stmt.F442)
    (hF342 : Stmt.F342) : Stmt.F430 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc
  let Er : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config :=
    fun J C H₀ x α β => {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧
        ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ x.1 < y.1}
  let El : Chart → Canon → ℕ → Vertex → Slope → Slope → Set Config :=
    fun J C H₀ x α β => {ω | ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
      ∃ ρ₀, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ₀} ∧
        ρ₀ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
        ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ₀ ω, ¬ y.1 < x.1}
  have hreduce := hF431 P hP hμ hQ hC hJ hc Er El
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  have hexclude := hF442 P hP hμ hQ hC hJ hc Er El
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  have hfinite := (hF342 P hP hμ hQ hC hJ hc).2
  filter_upwards [hfinite, hreduce, hexclude] with ω hfin hred hexc
  exact ⟨hfin.1, hred hexc⟩

end AhlbergHoffman.A2.PartF
