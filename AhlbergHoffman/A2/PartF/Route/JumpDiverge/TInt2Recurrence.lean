/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Recurrence for the Palm interior event

Poincaré recurrence is transferred from measurable
representatives to the original maps, simultaneously for all iterates.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

/-- Iterates of an a.e. measure preserving map agree with its measurable version. -/
theorem ae_iterate_eq_mk {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → α} (hf : AEMeasurable f ν) (hmap : Measure.map f ν = ν) :
    ∀ᵐ x ∂ν, ∀ n : ℕ, f^[n] x = (hf.mk f)^[n] x := by
  have hmk : MeasurePreserving (hf.mk f) ν ν :=
    ⟨hf.measurable_mk, (Measure.map_congr hf.ae_eq_mk).symm.trans hmap⟩
  apply ae_all_iff.2
  intro n
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [ih, (hmk.iterate n).quasiMeasurePreserving.ae hf.ae_eq_mk] with x hx hx'
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx]
    exact hx'

/-- Poincaré recurrence also holds for the original a.e. measurable map. -/
theorem ae_returns_of_map_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → α} (hf : AEMeasurable f ν)
    (hmap : Measure.map f ν = ν) {U : Set α} (hU : NullMeasurableSet U ν) :
    ∀ᵐ x ∂ν, x ∈ U → ∃ᶠ n in atTop, f^[n] x ∈ U := by
  have hmk : MeasurePreserving (hf.mk f) ν ν :=
    ⟨hf.measurable_mk, (Measure.map_congr hf.ae_eq_mk).symm.trans hmap⟩
  filter_upwards [hmk.conservative.ae_mem_imp_frequently_image_mem hU,
    ae_iterate_eq_mk hf hmap] with x hx he hxU
  exact (hx hxU).mono fun n hn => (he n) ▸ hn

/-- The recurrent part of a null measurable set differs from it by a null set. -/
theorem nullMeasurable_recurrentPart {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f g : α → α} (hf : AEMeasurable f ν)
    (hg : AEMeasurable g ν) (hfm : Measure.map f ν = ν) (hgm : Measure.map g ν = ν)
    {U : Set α} (hU : NullMeasurableSet U ν) :
    NullMeasurableSet (PartE.recurrentPart f g U) ν ∧
      ν (U \ PartE.recurrentPart f g U) = 0 := by
  have he : U =ᵐ[ν] PartE.recurrentPart f g U := by
    filter_upwards [ae_returns_of_map_eq hf hfm hU, ae_returns_of_map_eq hg hgm hU]
      with x hx hy
    exact propext ⟨fun h => ⟨h, hx h, hy h⟩, fun h => h.1⟩
  refine ⟨hU.congr he, measure_eq_zero_iff_ae_notMem.2 ?_⟩
  filter_upwards [he] with x hx hdiff
  exact hdiff.2 (hx ▸ hdiff.1)

end JumpDivergeAux

theorem Route.F544 (hF512 : Stmt.F512) (hF513 : Stmt.F513)
    (hF515 : Stmt.F515) (hF506 : Stmt.F506) : Stmt.F544 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀
  obtain ⟨hfin, _, _, _, _, _, hac⟩ := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  let := hfin
  obtain ⟨Ω, _, hΩae, hΩplus, _⟩ := hF515 P hP hμ hQ hC hJ hO hc H₀ hH₀
  have hΩ : ∀ᵐ z ∂Q₀, z.1 ∈ Ω :=
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le hΩae)
  have hplus : NullMeasurableSet (palmIntPlus μ C J t₀ (H₀ : ℝ) O) Q₀ := by
    apply hΩplus.nullMeasurableSet.congr
    filter_upwards [hΩ] with z hz
    exact propext ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  obtain ⟨hT, hRmeas⟩ := hF512 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  obtain ⟨hTm, hRm⟩ := hF513 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  exact ⟨hplus, JumpDivergeAux.nullMeasurable_recurrentPart hT hRmeas hTm hRm hplus⟩

end AhlbergHoffman.A2.PartF
