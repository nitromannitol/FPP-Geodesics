/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.LocalFields
public import AhlbergHoffman.Strict.R415.Integrator.HLocal
import Mathlib.Tactic

/-! # Transfer of the replacement estimates between records that differ only in the link family

On the tracking event every link reads only edges of its box, so the localized links are the
phased ones at every slot almost surely (`ae_localX_eq`). Two field records that differ only in
`X` then have almost surely equal slot minima `Z`, and every clause of the primary estimates, the
primary bounds and the replacement estimates is an integral, a probability or an integrability
statement of `Z`, `W`, the charges or the transitions; so the replacement estimates transfer.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-! ### Almost-sure equality of the link families -/

/-- **The localized links are the phased ones at every slot, almost surely.** -/
theorem ae_localX_eq (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ) (I : Run P p S)
    (hI : Side I) :
    ∀ᵐ ω ∂I.Q F, ∀ (a : Fin (I.plan.links : ℕ)) (i : ℤ),
      localX hPF hp hMoment hμ I a i ω = phasedX hPF hp hMoment hμ I a i ω := by
  have htr : ∀ᵐ ω ∂I.Q F, Closure.allRoadsTrack I ω :=
    ae_all_iff.mpr fun w => ae_all_iff.mpr fun c => Recipes.Integrator.ae_road_tracking hPF I w c
  filter_upwards [htr] with ω hω
  intro a i
  exact localX_eq hPF hp hMoment hμ I a i ω
    (costPieceEdges_subset hPF hp hMoment hμ I hI ω hω
      (.link (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) i
        (((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ))))

/-! ### Transfer of the estimates -/

theorem primaryBounds_congr {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Z Z' W W' : ℤ → Ω → ℝ} {C₀ C₁ s η M : ℝ} (hZ : ∀ i, Z' i =ᵐ[Q] Z i)
    (hW : ∀ i, W' i =ᵐ[Q] W i) (h : P8.PrimaryBounds Q Z W C₀ C₁ s η M) :
    P8.PrimaryBounds Q Z' W' C₀ C₁ s η M := by
  obtain ⟨hint, h1, h2, h3, h4⟩ := h
  have e1 : (∫ ω, max (Z' 0 ω) 0 ∂Q) = ∫ ω, max (Z 0 ω) 0 ∂Q :=
    integral_congr_ae ((hZ 0).mono fun ω hω => by simp only [hω])
  have e2 : (∫ ω, |Z' 0 ω| ∂Q) = ∫ ω, |Z 0 ω| ∂Q :=
    integral_congr_ae ((hZ 0).mono fun ω hω => by simp only [hω])
  have e3 : (∫ ω, W' 0 ω ∂Q) = ∫ ω, W 0 ω ∂Q := integral_congr_ae (hW 0)
  have e4 : Q {ω | M < max (Z' 0 ω) 0} = Q {ω | M < max (Z 0 ω) 0} :=
    measure_congr ((hZ 0).mono fun ω hω => by
      change (M < max (Z' 0 ω) 0) = (M < max (Z 0 ω) 0)
      rw [hω])
  refine ⟨fun i => ⟨(hint i).1.congr (hZ i).symm, (hint i).2.congr (hW i).symm⟩, ?_, ?_, ?_, ?_⟩
  · rwa [e1]
  · rwa [e2]
  · rwa [e3]
  · rwa [e4]

omit [IsProbabilityMeasure F] in
theorem primaryEstimates_congr {I : Run P p S} {v v' : Fields I}
    (hb : v'.baseline = v.baseline) (he : v'.error = v.error) (ht : v'.transition = v.transition)
    (hZ : ∀ o i, v'.Z o i =ᵐ[I.Q F] v.Z o i) (h : PrimaryEstimates (F := F) v) :
    PrimaryEstimates (F := F) v' where
  measurable_baseline o := by rw [hb]; exact h.measurable_baseline o
  integrable_error o := by rw [he]; exact h.integrable_error o
  error_mean o := by rw [he]; exact h.error_mean o
  integrable_Z o i := (h.integrable_Z o i).congr (hZ o i).symm
  positive_mean o := by
    have e : (∫ ω, v'.positivePrimary o ω ∂I.Q F) = ∫ ω, v.positivePrimary o ω ∂I.Q F :=
      integral_congr_ae ((hZ o 0).mono fun ω hω => by simp only [Fields.positivePrimary, hω])
    rw [e]
    exact h.positive_mean o
  absolute_mean o := by
    have e : (∫ ω, |v'.Z o 0 ω| ∂I.Q F) = ∫ ω, |v.Z o 0 ω| ∂I.Q F :=
      integral_congr_ae ((hZ o 0).mono fun ω hω => by simp only [hω])
    rw [e]
    exact h.absolute_mean o
  failed_tests o side i := by
    have e : v'.test o side i = v.test o side i := by
      simp only [Fields.test, ht]
    rw [e]
    exact h.failed_tests o side i

omit [IsProbabilityMeasure F] in
theorem replacementEstimates_congr {I : Run P p S} {v v' : Fields I} {M : ℝ}
    (hc : v'.charge = v.charge) (hZ : ∀ o i, v'.Z o i =ᵐ[I.Q F] v.Z o i)
    (h : ReplacementEstimates (F := F) v' M) : ReplacementEstimates (F := F) v M where
  integrable_charge o i := by rw [← hc]; exact h.integrable_charge o i
  stationary_mean o i := by rw [← hc]; exact h.stationary_mean o i
  replacement o := by
    have eW : (∫ ω, v'.W M o 0 ω ∂I.Q F) = ∫ ω, v.W M o 0 ω ∂I.Q F :=
      integral_congr_ae ((hZ o 0).mono fun ω hω => by simp only [Fields.W, hω])
    have hs : {ω | M < v'.positivePrimary o ω} =ᵐ[I.Q F] {ω | M < v.positivePrimary o ω} :=
      (hZ o 0).mono fun ω hω => by
        change (M < v'.positivePrimary o ω) = (M < v.positivePrimary o ω)
        simp only [Fields.positivePrimary, hω]
    have eF : v'.flagProbability F M o = v.flagProbability F M o := by
      unfold Fields.flagProbability
      rw [measure_congr hs]
    have := h.replacement o
    rw [eW, eF, hc] at this
    exact this

omit [IsProbabilityMeasure F] in
/-- **H6 for a record transfers to every record that differs from it only in an almost surely
equal link family.** -/
theorem h6_body_of_X_ae {I : Run P p S} (v : Fields I)
    (X' : Fin (I.plan.links : ℕ) → ℤ → I.Ω → ℝ)
    (hX : ∀ᵐ ω ∂I.Q F, ∀ a i, X' a i ω = v.X a i ω)
    (hloc : PrimaryEstimates (F := F) ({ v with X := X' } : Fields I) →
      ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J,
        (∀ o, P8.PrimaryBounds (I.Q F) (({ v with X := X' } : Fields I).Z o)
          (({ v with X := X' } : Fields I).W M o) I.constants.C₀ I.constants.C₁ I.request.s
          I.plan.ζ M) →
        ReplacementEstimates (F := F) ({ v with X := X' } : Fields I) M) :
    PrimaryEstimates (F := F) v → ∀ M ∈ P7.dyadicMenu I.plan.M₀ I.plan.J,
      (∀ o, P8.PrimaryBounds (I.Q F) (v.Z o) (v.W M o) I.constants.C₀ I.constants.C₁
        I.request.s I.plan.ζ M) →
      ReplacementEstimates (F := F) v M := by
  intro hPE M hM hPB
  have hZ : ∀ o i, ({ v with X := X' } : Fields I).Z o i =ᵐ[I.Q F] v.Z o i := fun o i =>
    hX.mono fun ω hω => by simp only [Fields.Z, hω]
  have hW : ∀ o i, ({ v with X := X' } : Fields I).W M o i =ᵐ[I.Q F] v.W M o i := fun o i =>
    (hZ o i).mono fun ω hω => by simp only [Fields.W, hω]
  exact replacementEstimates_congr (v := v) (v' := ({ v with X := X' } : Fields I)) rfl hZ
    (hloc (primaryEstimates_congr (v := v) (v' := ({ v with X := X' } : Fields I)) rfl rfl rfl hZ
      hPE) M hM fun o => primaryBounds_congr (hZ o) (hW o) (hPB o))

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry
