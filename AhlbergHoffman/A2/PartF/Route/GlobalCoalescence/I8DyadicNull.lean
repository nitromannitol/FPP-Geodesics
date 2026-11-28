/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence

public import AhlbergHoffman.Infra.Analytic.NullMeasurable

/-!
# Null Palm sets have null environment projections on the Palm support

Use the Palm counting identity and universal measurability of a Borel
projection. The support restriction retains the heavy-event indicator.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace GlobalCoalescenceAux

/-- A Borel null Palm set cannot contain any interior Palm slope in a typical environment. -/
theorem ae_avoid_palm_null {P : Measure Config} [IsProbabilityMeasure P]
    {μ : PlaneNorm} {C : Canon} {J : Chart} {O : OneSided} {t H : ℝ}
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t H Q₀)
    {E : Set Config} (hE : ∀ᵐ ω ∂P, ω ∈ E)
    (hEP : MeasurableSet {z : Config × Slope | z.1 ∈ E ∧ z ∈ palmIntPlus μ C J t H O})
    {N : Set (Config × Slope)} (hN : MeasurableSet N) (hQN : Q₀ N = 0) :
    ∀ᵐ ω ∂P, ∀ ρ, (ω, ρ) ∈ palmIntPlus μ C J t H O → (ω, ρ) ∉ N := by
  classical
  let B : Set (Config × Slope) := {z | z.1 ∈ E ∧ z ∈ palmIntPlus μ C J t H O} ∩ N
  have hB : MeasurableSet B := hEP.inter hN
  let S : Set Config := Prod.fst '' B
  have hS : NullMeasurableSet S P := AhlbergHoffman.nullMeasurableSet_image_fst hB P
  have hPS : P S = 0 := by
    apply le_antisymm _ zero_le
    rw [← lintegral_indicator_one₀ hS, ← hQN, hQ₀ N hN]
    apply lintegral_mono
    intro ω
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]
      obtain ⟨⟨ω', ρ⟩, ⟨⟨he, hp⟩, hn⟩, heq⟩ := hω
      change ω' = ω at heq
      subst ω'
      have hspace := palmIntPlus_subset hp
      have hterm : N.indicator (fun _ => (1 : ℝ≥0∞)) (ω, ρ) *
          (heavyEventA μ C J t H 0).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := by
        simp only [indicator_of_mem hn, indicator_of_mem hspace.2.1, mul_one]
      exact hterm.symm.le.trans (ENNReal.le_tsum
        (f := fun r : ↥(heavyBigeoSlopes μ J t ω 0) =>
          N.indicator (fun _ => (1 : ℝ≥0∞)) (ω, (r : Slope)) *
            (heavyEventA μ C J t H 0).indicator (fun _ => (1 : ℝ≥0∞)) ω)
        ⟨ρ, hspace.2.2⟩)
    · rw [indicator_of_notMem hω]
      exact zero_le
  have ha : ∀ᵐ ω ∂P, ω ∉ S := ae_iff.2 (by simpa only [not_not, Set.ofPred_mem_eq] using hPS)
  filter_upwards [hE, ha] with ω he hn ρ hp hNρ
  exact hn ⟨(ω, ρ), ⟨⟨he, hp⟩, hNρ⟩, rfl⟩

end GlobalCoalescenceAux
end AhlbergHoffman.A2.PartF
