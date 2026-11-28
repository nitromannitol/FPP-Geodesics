/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Detour

/-!
# Borel modification of detour window data

Choose measurable versions of the two events and
selectors and restrict to a Borel full event where all versions agree.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Borel window data with pointwise witness assertions on one full event. -/
theorem Route.F412 (hF410 : Stmt.F410) (hF411 : Stmt.F411) : Stmt.F412 := by
  intro P _ hP μ hμ Q hQ J hJ α β hI Pstar hPstar t₀ δ₀ γ hc M hM E₁ E₂ hE₁ hE₂
  classical
  obtain ⟨-, -, hproj, hraw, hinc⟩ :=
    hF410 P hP hμ hQ hJ hI Pstar hPstar hc M hM E₁ E₂ hE₁ hE₂
  obtain ⟨qs, qo, hqs, hqo, hsel⟩ :=
    hF411 P hP hμ hQ hJ hI Pstar hPstar hc M hM E₁ E₂ hE₁ hE₂
  obtain ⟨B₁, -, hB₁, hB₁eq⟩ := hraw.exists_measurable_superset_ae_eq
  obtain ⟨B₂, -, hB₂, hB₂eq⟩ := hproj.exists_measurable_superset_ae_eq
  let good : Config → Prop := fun ω =>
    (ω ∈ B₁ ↔ detourMax ω 0 (J.openBin μ α β) Pstar ∈
      Ico (M : EReal) ((M + δ₀ / 4 : ℝ) : EReal)) ∧
    (ω ∈ B₂ ↔ ω ∈ Prod.fst '' E₂) ∧
    qs ω = hqs.mk qs ω ∧ qo ω = hqo.mk qo ω ∧
    (ω ∈ Prod.fst '' E₁ → (ω, qs ω) ∈ E₁) ∧
    (ω ∈ Prod.fst '' E₂ → (ω, qo ω) ∈ E₂)
  have hgood : ∀ᵐ ω ∂P, good ω := by
    filter_upwards [hB₁eq, hB₂eq, hqs.ae_eq_mk, hqo.ae_eq_mk, hsel]
      with ω h1 h2 hs ho hselω
    exact ⟨h1.to_iff, h2.to_iff, hs, ho, hselω⟩
  let Ω := (toMeasurable P {ω | ¬ good ω})ᶜ
  have hΩ : MeasurableSet Ω := (measurableSet_toMeasurable P _).compl
  have hΩnull : P Ωᶜ = 0 := by
    dsimp [Ω]
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 hgood
  have hΩ1 : P Ω = 1 := by
    have := (prob_compl_eq_one_iff hΩ.compl).2 hΩnull
    simpa only [compl_compl] using this
  have hpoint : ∀ ω ∈ Ω, good ω := by
    intro ω hω
    by_contra hn
    exact hω (subset_toMeasurable P _ hn)
  refine ⟨Ω, Ω ∩ B₁, B₂, hqs.mk qs, hqo.mk qo, hΩ, hΩ1,
    hΩ.inter hB₁, hB₂, hqs.measurable_mk, hqo.measurable_mk, ?_, ?_, ?_, ?_⟩
  · ext ω
    exact and_congr_right fun hω => (hpoint ω hω).1
  · intro ω hω
    exact (hpoint ω hω).2.1
  · intro ω hω
    have hg := hpoint ω hω.1
    rw [← hg.2.2.1]
    exact hg.2.2.2.2.1 (hinc (hg.1.mp hω.2))
  · intro ω hω
    have hg := hpoint ω hω.1
    rw [← hg.2.2.2.1]
    exact hg.2.2.2.2.2 (hg.2.1.mp hω.2)

end AhlbergHoffman.A2.PartF
