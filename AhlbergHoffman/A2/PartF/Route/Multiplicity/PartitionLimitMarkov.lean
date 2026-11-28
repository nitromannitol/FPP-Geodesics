/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Multiplicity
public import AhlbergHoffman.A2.PartF.Stmt.Telescoping
public import AhlbergHoffman.A2.PartF.Route.Multiplicity.CouplingCone
public import AhlbergHoffman.A2.PartF.Route.Telescoping.Basic

/-!
# The Markov bound for the edge-bin event

* Integrate the pathwise bound of the crossing excess over the coupling by conditional redraw. On the Borel full event `Ω₁`,
  `δ₀ P(A) = δ₀ P(Ω₁ ∩ A) ≤ ν{ω' ∈ Ω₁ ∩ A, ω_{e₀} < t₀ - δ₀}`, and `ν`-almost surely such a pair has
  `ω ∈ B_I(0)` and `X₀(ω) > δ₀`, so the measure is at most `ν{ω ∈ B_I(0), X₀ > δ₀} = P(B_I(0) ∩ {X₀ > δ₀})`.
* Markov's inequality for the nonnegative `X₀` with `E[X₀] ≤ ℓ(H₀ + 2)(r(β) - r(α))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace MultiplicityAux

/-- Measure inequality for the first-marginal side of a coupling: if `ν`-a.s. a pair in `S₁ × S₂` satisfies
`p.2 ∈ T`, then `ν{p.1 ∈ S₁, p.2 ∈ S₂} ≤ P T` when the second marginal is `P`. -/
theorem measure_le_of_ae_snd_mem {P : Measure Config} {ν : Measure (Config × Config)}
    (hν₂ : ν.map Prod.snd = P) {S : Set (Config × Config)} {T : Set Config}
    (h : ∀ᵐ p ∂ν, p ∈ S → p.2 ∈ T) : ν S ≤ P T := by
  calc ν S ≤ ν (Prod.snd ⁻¹' T) := measure_mono_ae (by filter_upwards [h] with p hp hpS using hp hpS)
    _ ≤ ν.map Prod.snd T := Measure.le_map_apply measurable_snd.aemeasurable T
    _ = P T := by rw [hν₂]

end MultiplicityAux

open MultiplicityAux

/-- **Markov bound**: `δ₀ P(A^I_{e₀}(H₀)) ≤ P(B_I(0), X₀ > δ₀)`. -/
theorem Route.F336 (hF330 : Stmt.F330) (hF331 : Stmt.F331) (hF335 : Stmt.F335) : Stmt.F336 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc α β hαβ H₀ hH₀ e₀ h0 B hB hB0 X₀ hX₀m hX₀
  obtain ⟨Ω₁, hΩ₁m, hΩ₁, hbin⟩ := hF330 P hP hμ hQ hC hJ hc
  obtain ⟨ν, hν, hν₁, hν₂, hag, -, hlow⟩ := hF331 P hP hc e₀
  have hmeasA := hbin H₀ hH₀ e₀ h0 α β hαβ
  have hPA : P (edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β)) =
      P (Ω₁ ∩ edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β)) :=
    by rw [inter_comm, measure_inter_conull (ae_iff.1 hΩ₁)]
  have h335 := hF335 P hP hμ hQ hC hJ hc hαβ hH₀ h0 hB hB0 hν₁ hν₂ hag
  have hX₀ν : ∀ᵐ p ∂ν, IsCrossingExcess (H₀ + 2) C α β B 0 p.2 (X₀ p.2) :=
    ae_snd_of_map_eq hν₂ hX₀
  have hfin : ν {p | p.1 ∈ Ω₁ ∩ edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β) ∧
      (p.2 e₀ : ℝ) < t₀ - δ₀} ≤ P (B 0 ∩ {ω | δ₀ < X₀ ω}) := by
    refine measure_le_of_ae_snd_mem hν₂ ?_
    filter_upwards [h335, hX₀ν] with p hp hXp hS
    obtain ⟨hpA, hplow⟩ := hS
    obtain ⟨hpB, -, hgt⟩ := hp hpA.2 hplow
    exact ⟨hpB, hgt _ hXp⟩
  rw [hPA]
  exact (hlow _ hmeasA).trans hfin

/-- **The bin estimate**: `P(A^I_{e₀}(H₀)) ≤ ℓ(H₀ + 2)(r(β) - r(α))/δ₀²`. -/
theorem Route.F337 (hF314 : Stmt.F314) (hF315 : Stmt.F315) (hF320 : Stmt.F320) (hF333 : Stmt.F333)
    (hF336 : Stmt.F336) : Stmt.F337 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc α β hαβ H₀ hH₀ e₀ h0
  have hδ : 0 < δ₀ := hc.2.1
  have hH₂ : (1 : ℝ) ≤ H₀ + 2 := by linarith
  obtain ⟨B, hB, hB0⟩ := hF333 P hP hμ hQ hC hJ hαβ hH₂
  obtain ⟨X₀, hX₀m, hX₀⟩ := hF315 P hP hμ hQ hC hJ hαβ hH₂ hB
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ X₀ ω := by
    filter_upwards [hF314 P hP hμ hQ hC hJ hαβ hH₂ hB, hX₀] with ω h1 h2
    exact (h1 0 (TelescopingAux.zero_mem_horizLattice _) _ h2).1
  obtain ⟨hint, hbound⟩ := hF320 P hP hμ hQ hC hJ hαβ hH₂ hB hX₀m hX₀
  have h336 := hF336 P hP hμ hQ hC hJ hc hαβ hH₀ h0 hB hB0 hX₀m hX₀
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg hint δ₀
  set A := edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ α β) with hA
  set L : ℝ := (ell (H₀ + 2) : ℝ) * (Chart.r β - Chart.r α) with hL
  have h1 : P A ≤ ENNReal.ofReal (L / δ₀ ^ 2) := by
    have hsub : P (B 0 ∩ {ω | δ₀ < X₀ ω}) ≤ P {ω | δ₀ ≤ X₀ ω} :=
      measure_mono fun ω hω => by
        rw [mem_ofPred_eq]
        exact le_of_lt hω.2
    have h2 : ENNReal.ofReal δ₀ * P A ≤ P {ω | δ₀ ≤ X₀ ω} := h336.trans hsub
    have h3 : δ₀ * P.real A ≤ P.real {ω | δ₀ ≤ X₀ ω} := by
      have := ENNReal.toReal_mono (measure_ne_top P _) h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at this
    have h4 : δ₀ ^ 2 * P.real A ≤ L := by
      have := mul_le_mul_of_nonneg_left h3 hδ.le
      nlinarith [hmarkov, hbound]
    have h5 : P.real A ≤ L / δ₀ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc P A = ENNReal.ofReal (P.real A) := (ENNReal.ofReal_toReal (measure_ne_top P A)).symm
      _ ≤ ENNReal.ofReal (L / δ₀ ^ 2) := ENNReal.ofReal_le_ofReal h5
  exact h1

end AhlbergHoffman.A2.PartF
