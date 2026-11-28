/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Clipping.EdgeUse

/-! # The one-edge excess estimate, with atoms allowed -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.MI

/-- The event that the selected finite walk traverses a specified edge. -/
def pathUses {u v : ℤ × ℤ} (γ : Config → grid.Walk u v) (e : Edge) : Set Config :=
  {ω | e ∈ walkEdges (γ ω)}

theorem measurableSet_path_property {u v : ℤ × ℤ} {γ : Config → grid.Walk u v}
    (hγ : ∀ path, MeasurableSet {ω | γ ω = path}) (Q : grid.Walk u v → Prop) :
    MeasurableSet {ω | Q (γ ω)} := by
  let : MeasurableSpace (grid.Walk u v) := ⊤
  have hm : Measurable γ := measurable_to_countable' hγ
  exact hm (MeasurableSpace.measurableSet_top : MeasurableSet {path | Q path})

theorem measurableSet_pathUses {u v : ℤ × ℤ} {γ : Config → grid.Walk u v}
    (hγ : ∀ path, MeasurableSet {ω | γ ω = path}) (e : Edge) :
    MeasurableSet (pathUses γ e) := measurableSet_path_property hγ (fun path => e ∈ walkEdges path)

/-- For a universal first-minimizer version, the forced-edge event is measurable on all
the other coordinates and hence is independent of the excess on that edge. -/
theorem lintegral_excess_mul_pathUses_le {P : Measure Config} {F : Measure ℝ≥0}
    (hPF : IsIIDWeights P F) {M : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hcoerc : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ cheapPathEvent M ε n)
    {z : ℤ × ℤ} {γ : Config → grid.Walk 0 z}
    (hγm : ∀ path, MeasurableSet {ω | γ ω = path})
    (hγ : ∀ ω, (∃ path : grid.Walk 0 z, IsSelectedGeodesic ω M path) →
      IsSelectedGeodesic ω M (γ ω)) (e : Edge) :
    ∫⁻ ω, ((ω e - M : ℝ≥0) : ℝ≥0∞) * (pathUses γ e).indicator 1 ω ∂P ≤
      (∫⁻ t : ℝ≥0, ((t - M : ℝ≥0) : ℝ≥0∞) ∂F) * P (pathUses γ e) := by
  classical
  let U : Config → Config := fun ω => Function.update ω e M
  let A := pathUses γ e
  let B := U ⁻¹' A
  have hAm : MeasurableSet A := measurableSet_pathUses hγm e
  have hBm : MeasurableSet B := hAm.preimage measurable_update_left
  have hsel : ∀ᵐ ω ∂P, IsSelectedGeodesic ω M (γ ω) ∧
      IsSelectedGeodesic (U ω) M (γ (U ω)) := by
    filter_upwards [hcoerc] with ω hω
    exact ⟨hγ ω (exists_selected_of_clip_mono hε hω (fun _ => le_rfl) z),
      hγ (U ω) (exists_selected_of_clip_mono hε hω (clipConfig_update_max_mono M ω e) z)⟩
  have hBA : P B ≤ P A := by
    apply measure_mono_ae
    filter_upwards [hsel] with ω hω hB
    exact selected_update_max_edge_subset M ω e hω.1 hω.2 hB
  have heq : ∀ᵐ ω ∂P,
      ((ω e - M : ℝ≥0) : ℝ≥0∞) * A.indicator 1 ω =
        ((ω e - M : ℝ≥0) : ℝ≥0∞) * B.indicator 1 ω := by
    filter_upwards [hsel] with ω hω
    by_cases he : ω e ≤ M
    · simp only [tsub_eq_zero_of_le he, ENNReal.coe_zero, zero_mul]
    · have hcfg := clipConfig_update_max_eq M ω e (not_le.mp he).le
      have hsame : γ ω = γ (U ω) := isSelectedGeodesic_unique hω.1
        (isSelectedGeodesic_of_clipConfig_eq hcfg hω.2)
      have hmem : ω ∈ A ↔ ω ∈ B := by
        change e ∈ walkEdges (γ ω) ↔ e ∈ walkEdges (γ (U ω))
        rw [hsame]
      by_cases hA : ω ∈ A
      · simp only [Set.indicator_of_mem hA, Set.indicator_of_mem (hmem.mp hA)]
      · simp only [Set.indicator_of_notMem hA,
          Set.indicator_of_notMem (fun hb => hA (hmem.mpr hb))]
  have hBc : MeasurableSet[cylinderEvents ({e}ᶜ : Set Edge)] B := by
    apply AhlbergHoffman.Shape.measurableSet_cylinderEvents_of_dependsOn hBm
    intro ω η h
    have hU : U ω = U η := by
      funext f
      by_cases hf : f = e
      · subst f
        simp only [U, Function.update_self]
      · simp only [U, Function.update_of_ne hf]
        exact h f (by simpa only [mem_compl_iff, mem_singleton_iff] using hf)
    change (U ω ∈ A) = (U η ∈ A)
    rw [hU]
  have hf : Measurable[cylinderEvents ({e} : Set Edge)]
      (fun ω : Config => ((ω e - M : ℝ≥0) : ℝ≥0∞)) :=
    ((measurable_cylinderEvent_apply (mem_singleton e)).sub measurable_const).coe_nnreal_ennreal
  calc
    _ = ∫⁻ ω, ((ω e - M : ℝ≥0) : ℝ≥0∞) * B.indicator 1 ω ∂P := lintegral_congr_ae heq
    _ = (∫⁻ ω, ((ω e - M : ℝ≥0) : ℝ≥0∞) ∂P) * P B :=
      AhlbergHoffman.Shape.lintegral_mul_indicator_eq hPF disjoint_compl_right hf hBc
    _ = (∫⁻ t : ℝ≥0, ((t - M : ℝ≥0) : ℝ≥0∞) ∂F) * P B := by
      rw [(hPF.2 e).lintegral_comp (f := fun t : ℝ≥0 => ((t - M : ℝ≥0) : ℝ≥0∞))
        (by fun_prop)]
    _ ≤ _ := mul_le_mul' le_rfl hBA

end AhlbergHoffman.Strict.MI
