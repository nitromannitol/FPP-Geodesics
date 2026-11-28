/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneCornerCrossing
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Busemann
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Almost sure facts on the crossing measure

Measurable coordinates and transfer of environment and crossing facts for the
crossing system. These helpers handle exceptional environments.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

theorem aemeasurable_canon_coordinate {P : Measure Config} {C : Canon}
    (hC : IsCanon P C) {r : Slope} (hr : r ∈ slopeSet P) (x y : Vertex) :
    AEMeasurable (fun ω => C.B r ω x y) P := by
  have hG := (hC r hr).1
  have hT : ∀ v n, Measurable (fun ω => (passageTime ω v (C.G r ω 0 n) : ℝ)) := by
    intro v n
    have hm : Measurable (fun p : Config × Vertex => (passageTime p.1 v p.2 : ℝ)) :=
      measurable_from_prod_countable_left fun z => Shape.measurable_passageTime_real v z
    exact hm.comp (measurable_id.prodMk ((measurable_pi_apply n).comp
      ((measurable_pi_apply 0).comp hG.1.1)))
  refine aemeasurable_of_tendsto_metrizable_ae'
    (fun n => ((hT x n).sub (hT y n)).aemeasurable) ?_
  filter_upwards [(hC r hr).2] with ω hω using hω 0 x y

theorem aemeasurable_level_coordinate {P : Measure Config} {C : Canon}
    (hC : IsCanon P C) {r₁ r₂ : Slope} (hr₁ : r₁ ∈ slopeSet P) (hr₂ : r₂ ∈ slopeSet P)
    (x : Vertex) : AEMeasurable (fun ω => level C r₁ r₂ ω x) P :=
  (aemeasurable_canon_coordinate hC hr₂ 0 x).sub
    (aemeasurable_canon_coordinate hC hr₁ 0 x)

def referenceState (i : Fin 4) (p : Config × ℝ) : State := ⟨p.1, p.2, 0, i⟩

theorem measurable_referenceState (i : Fin 4) : Measurable (referenceState i) := by
  apply measurable_comap_iff.mpr
  exact measurable_fst.prodMk (measurable_snd.prodMk
    (measurable_const.prodMk measurable_const))

theorem measurableEmbedding_referenceState (i : Fin 4) :
    MeasurableEmbedding (referenceState i) := by
  have hr : range (referenceState i) = {ξ : State | ξ.q = 0 ∧ ξ.i = i} := by
    ext ξ
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨hq, hi⟩
      refine ⟨(ξ.ω, ξ.s), ?_⟩
      cases ξ
      simp_all [referenceState]
  refine MeasurableEmbedding.of_measurable_inverse (measurable_referenceState i) ?_
    (State.coord_measurable.fst.prodMk State.coord_measurable.snd.fst) (fun _ => rfl)
  rw [hr]
  exact (measurableSet_singleton (0 : Vertex) |>.preimage
    State.coord_measurable.snd.snd.fst).inter
    (measurableSet_singleton i |>.preimage State.coord_measurable.snd.snd.snd)

theorem nullMeasurableSet_reference_crossing {P : Measure Config}
    {A : Config → Vertex → ℝ} (hA : ∀ x, AEMeasurable (fun ω => A ω x) P) (i : Fin 4) :
    NullMeasurableSet {p : Config × ℝ | IsCrossing A (referenceState i p)} (P.prod volume) := by
  have hm (x : Vertex) : AEMeasurable (fun p : Config × ℝ => A p.1 x) (P.prod volume) :=
    (hA x).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hreg : NullMeasurableSet {p : Config × ℝ | p.2 ∉ range (A p.1)} (P.prod volume) := by
    have heq : {p : Config × ℝ | p.2 ∉ range (A p.1)} =
        ⋂ x : Vertex, {p | A p.1 x ≠ p.2} := by ext p; simp
    rw [heq]
    exact NullMeasurableSet.iInter fun x =>
      (nullMeasurableSet_eq_fun (hm x) measurable_snd.aemeasurable).compl
  exact hreg.inter ((nullMeasurableSet_lt measurable_snd.aemeasurable (hm (corner 0 i))).inter
    (nullMeasurableSet_lt (hm (corner 0 (i + 1))) measurable_snd.aemeasurable))

theorem ae_crossMeasure_of_ae_reference {P : Measure Config} {A : Config → Vertex → ℝ}
    {Q : State → Prop}
    (h : ∀ i : Fin 4, ∀ᵐ p ∂((P.prod volume).restrict
      {p : Config × ℝ | IsCrossing A (referenceState i p)}), Q (referenceState i p)) :
    ∀ᵐ ξ ∂crossMeasure A P, Q ξ := by
  unfold crossMeasure
  rw [← Measure.sum_fintype]
  exact Measure.ae_sum_iff.mpr fun i => (measurableEmbedding_referenceState i).ae_map_iff.mpr (h i)

theorem ae_crossMeasure_environment {P : Measure Config} {A : Config → Vertex → ℝ}
    {Q : Config → Prop} (h : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ ξ ∂crossMeasure A P, Q ξ.ω := by
  apply ae_crossMeasure_of_ae_reference
  intro i
  exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)

theorem ae_mem_crossSet {P : Measure Config} {A : Config → Vertex → ℝ}
    (hA : ∀ x, AEMeasurable (fun ω => A ω x) P) :
    ∀ᵐ ξ ∂crossMeasure A P, ξ ∈ crossSet A := by
  apply ae_crossMeasure_of_ae_reference
  intro i
  filter_upwards [ae_restrict_mem₀ (nullMeasurableSet_reference_crossing hA i)] with p hp
  exact ⟨rfl, hp⟩

end OneCornerCrossingAux
end AhlbergHoffman.A2.PartF
