/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Detour

/-!
# Removing the Borel modification from the detour window

The raw window differs from its Borel
modification only on the complement of a measurable full event.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

theorem Route.F422 (hF412 : Stmt.F412) (hF413 : Stmt.F413)
    (hF421 : Stmt.F421) : Stmt.F422 := by
  intro P _ hP μ hμ Q hQ J hJ α β hI Pstar hPstar t₀ δ₀ γ hc M hM
  let E₁ : Set (Config × (ℤ → Vertex)) := {p | ∃ h : p.2 ∈ Qbi p.1 0
    (J.openBin μ α β) Pstar, detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
      Set.Ioo (((M - δ₀ / 4 : ℝ)) : EReal) (((M + δ₀ / 4 : ℝ)) : EReal)}
  let E₂ : Set (Config × (ℤ → Vertex)) := {p | ∃ h : p.2 ∈ Qbi p.1 0
    (J.openBin μ α β) Pstar, detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈
      Set.Ioo (((M + δ₀ / 4 : ℝ)) : EReal) ⊤}
  obtain ⟨Ωm, A, B₂, qs, qo, hΩm, hΩm1, hA, hB₂, hqs, hqo, hAdef,
    hB₂def, hqsE, hqoE⟩ := hF412 P hP hμ hQ hJ hI Pstar hPstar hc M hM E₁ E₂ rfl rfl
  obtain ⟨L, C, hL, hC, hCtend, hCgood⟩ := hF413 P hP hc
  have hnull := hF421 P hP hμ hQ hJ hI Pstar hPstar hc M hM E₁ E₂ rfl rfl
    L hL C hC hCtend (fun n ω hω => (hCgood n ω hω).1)
    (fun n ω hω => (hCgood n ω hω).2) Ωm A B₂ qs qo hΩm hΩm1 hA hB₂ hqs hqo
    hAdef hB₂def hqsE hqoE
  have hcomp : P Ωmᶜ = 0 := by
    rw [measure_compl hΩm (measure_ne_top P Ωm), hΩm1, measure_univ, tsub_self]
  apply measure_mono_null (t := A ∪ Ωmᶜ) _ (measure_union_null hnull hcomp)
  intro ω hω
  by_cases hm : ω ∈ Ωm
  · exact Or.inl (hAdef ▸ ⟨hm, hω⟩)
  · exact Or.inr hm

end AhlbergHoffman.A2.PartF
