/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Extension
public import AhlbergHoffman.Infra.Ergodic.Invariant

/-!
# The invariant σ-algebra of a stationary extension

For a stationary extension `(Ω, Q, τ, π)`, `invariantSigma τ` is the σ-algebra of measurable sets
invariant under every translation `τ z`. Functions measurable for it are invariant
(`comp_eq_of_measurable_invariantSigma`); an almost surely invariant measurable function agrees
almost surely with one (`exists_invariant_modification`); and conditional expectations on it are
unchanged by composing with a translation (`condExp_comp_act`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Config} {Q : Measure Ω}
  {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}

/-- The σ-algebra of events invariant under every translation. -/
abbrev invariantSigma (τ : ℤ × ℤ → Ω → Ω) : MeasurableSpace Ω :=
  ⨅ z, MeasurableSpace.invariants (τ z)

theorem invariantSigma_le_invariants (z : ℤ × ℤ) :
    invariantSigma τ ≤ MeasurableSpace.invariants (τ z) :=
  iInf_le _ z

theorem invariantSigma_le : invariantSigma τ ≤ mΩ :=
  (invariantSigma_le_invariants 0).trans (MeasurableSpace.invariants_le _)

theorem comp_eq_of_measurable_invariantSigma {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] {g : Ω → β} (hg : Measurable[invariantSigma τ] g) (z : ℤ × ℤ) :
    g ∘ τ z = g :=
  MeasurableSpace.comp_eq_of_measurable_invariants (hg.mono (invariantSigma_le_invariants z) le_rfl)

namespace IsStationaryExtension

/-- An almost surely invariant measurable function agrees almost surely with an
`invariantSigma`-measurable function. -/
theorem exists_invariant_modification (hE : IsStationaryExtension P Q τ π) {f : Ω → ℝ}
    (hf : Measurable f) (h : ∀ z, ∀ᵐ ω ∂Q, f (τ z ω) = f ω) :
    ∃ g : Ω → ℝ, StronglyMeasurable[invariantSigma τ] g ∧ f =ᵐ[Q] g := by
  classical
  set G : Set Ω := {ω | ∀ z, f (τ z ω) = f ω} with hGdef
  have hGm : MeasurableSet G := by
    simp only [hGdef, ofPred_forall]
    exact MeasurableSet.iInter fun z => measurableSet_eq_fun (hf.comp (hE.measurable_act z)) hf
  have hGae : ∀ᵐ ω ∂Q, ω ∈ G := ae_all_iff.2 h
  have hGfwd : ∀ w ω, ω ∈ G → τ w ω ∈ G ∧ f (τ w ω) = f ω := by
    intro w ω hω
    refine ⟨fun z => ?_, hω w⟩
    rw [← hE.act_add, hω (z + w), hω w]
  have hGinv : ∀ w ω, τ w ω ∈ G ↔ ω ∈ G := fun w ω =>
    ⟨fun hh => by simpa only [hE.act_neg_act] using (hGfwd (-w) _ hh).1, fun hh => (hGfwd w ω hh).1⟩
  set g : Ω → ℝ := G.indicator f with hg
  have hgm : Measurable g := hf.indicator hGm
  have hgc : ∀ z, g ∘ τ z = g := by
    intro z
    funext ω
    simp only [Function.comp_apply, hg, Set.indicator_apply, hGinv]
    split_ifs with hω
    · exact (hGfwd z ω hω).2
    · rfl
  have hgI : Measurable[invariantSigma τ] g := by
    intro s hs
    rw [invariantSigma, MeasurableSpace.measurableSet_iInf]
    intro z
    refine ⟨hgm hs, ?_⟩
    rw [← Set.preimage_comp, hgc z]
  refine ⟨g, hgI.stronglyMeasurable, ?_⟩
  filter_upwards [hGae] with ω hω
  simp [hg, Set.indicator_of_mem hω]

/-- Conditional expectations on the invariant σ-algebra are unchanged by a translation. -/
theorem condExp_comp_act [IsFiniteMeasure Q] (hE : IsStationaryExtension P Q τ π) {f : Ω → ℝ}
    (hf : Integrable f Q) (z : ℤ × ℤ) :
    Q[f ∘ τ z | invariantSigma τ] =ᵐ[Q] Q[f | invariantSigma τ] := by
  have hfz : Integrable (f ∘ τ z) Q := (hE.measurePreserving_act z).integrable_comp_of_integrable hf
  refine (ae_eq_condExp_of_forall_setIntegral_eq invariantSigma_le hfz
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp invariantSigma_le hf hs]
  have hsz : τ z ⁻¹' s = s := ((invariantSigma_le_invariants z) s hs).2
  have hsm : MeasurableSet s := invariantSigma_le s hs
  rw [← integral_indicator hsm, ← integral_indicator hsm]
  have : s.indicator (f ∘ τ z) = (s.indicator f) ∘ τ z := by
    funext ω
    have hiff : τ z ω ∈ s ↔ ω ∈ s := by rw [← Set.mem_preimage, hsz]
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω, Function.comp_apply, Function.comp_apply,
        Set.indicator_of_mem (hiff.2 hω)]
    · rw [Set.indicator_of_notMem hω, Function.comp_apply,
        Set.indicator_of_notMem (fun h => hω (hiff.1 h))]
  rw [this]
  exact (integral_comp_eq (hE.measurePreserving_act z)
    (hf.aestronglyMeasurable.indicator hsm)).symm

end IsStationaryExtension

end AhlbergHoffman.R418
