/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.Shift
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Measurable crossing shifts and skew translations

Helpers for the preservation of the crossing measure. A measurable vertex function gives
measurable contour steps; the environment shift combined with a vertical
translation preserves the product of the environment law and Lebesgue measure.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

variable {A : Config → Vertex → ℝ}

theorem measurable_crossing_data (hA : ∀ x, Measurable (fun ω => A ω x)) :
    Measurable (fun p : (Config × ℝ) × (Vertex × Fin 4) => succData (A p.1.1) p.1.2 p.2) ∧
    Measurable (fun p : (Config × ℝ) × (Vertex × Fin 4) => predData (A p.1.1) p.1.2 p.2) := by
  have hb (q : Vertex) : Measurable (fun p : Config × ℝ => bits (A p.1) p.2 q) := by
    apply Measurable.of_eval
    intro k
    apply measurable_to_bool
    convert measurableSet_lt measurable_snd ((hA (corner q k)).comp measurable_fst) using 1
    ext p
    simp [bits]
  constructor
  · apply measurable_from_prod_countable_left
    rintro ⟨q, i⟩
    change Measurable (fun p : Config × ℝ => (q + step i, partner (bits (A p.1) p.2 (q + step i)) (i + 2)))
    exact measurable_const.prodMk
      ((measurable_of_countable (fun b : Fin 4 → Bool => partner b (i + 2))).comp (hb (q + step i)))
  · apply measurable_from_prod_countable_left
    rintro ⟨q, i⟩
    have hm := (measurable_of_countable (fun b : Fin 4 → Bool => partner b i)).comp (hb q)
    exact ((measurable_of_countable (fun k : Fin 4 => q + step k)).comp hm).prodMk
      ((measurable_of_countable (fun k : Fin 4 => k + 2)).comp hm)

theorem measurable_crossing_shifts (hA : ∀ x, Measurable (fun ω => A ω x)) :
    Measurable (crossStep A) ∧ Measurable (crossBack A) := by
  have he : Measurable (fun p : Config × Vertex => A p.1 p.2) :=
    measurable_from_prod_countable_left hA
  have hl : Measurable (fun p : Config × Vertex => latticeShift p.2 p.1) :=
    measurable_from_prod_countable_left measurable_latticeShift
  have hm : Measurable (moveBack A) := by
    apply measurable_comap_iff.mpr
    have hp := State.coord_measurable.fst.prodMk State.coord_measurable.snd.snd.fst
    exact (hl.comp hp).prodMk ((State.coord_measurable.snd.fst.sub (he.comp hp)).prodMk
      (measurable_const.prodMk State.coord_measurable.snd.snd.snd))
  have hp : Measurable (fun ξ : State => ((ξ.ω, ξ.s), (ξ.q, ξ.i))) :=
    (State.coord_measurable.fst.prodMk State.coord_measurable.snd.fst).prodMk
      (State.coord_measurable.snd.snd.fst.prodMk State.coord_measurable.snd.snd.snd)
  have hn : Measurable (crossNext A) := by
    apply measurable_comap_iff.mpr
    have hd := (measurable_crossing_data hA).2.comp hp
    exact State.coord_measurable.fst.prodMk (State.coord_measurable.snd.fst.prodMk
      (hd.fst.prodMk hd.snd))
  have hb : Measurable (crossPrev A) := by
    apply measurable_comap_iff.mpr
    have hd := (measurable_crossing_data hA).1.comp hp
    exact State.coord_measurable.fst.prodMk (State.coord_measurable.snd.fst.prodMk
      (hd.fst.prodMk hd.snd))
  exact ⟨hm.comp hn, hm.comp hb⟩

noncomputable def levelShift (A : Config → Vertex → ℝ) (z : Vertex) (p : Config × ℝ) : Config × ℝ :=
  (latticeShift z p.1, p.2 - A p.1 z)

theorem measurable_levelShift (hA : ∀ x, Measurable (fun ω => A ω x)) (z : Vertex) :
    Measurable (levelShift A z) :=
  ((measurable_latticeShift z).comp measurable_fst).prodMk
    (measurable_snd.sub ((hA z).comp measurable_fst))

theorem measurePreserving_levelShift {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hA : ∀ x, Measurable (fun ω => A ω x)) (z : Vertex) :
    MeasurePreserving (levelShift A z) (P.prod volume) (P.prod volume) := by
  have hθ : MeasurePreserving (latticeShift z) P P := by
    rw [latticeShift_eq_shift]
    exact hP.ergodic.1.measurePreserving_shift z
  have hm := measurable_levelShift hA z
  refine ⟨hm, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply hm hE, Measure.prod_apply (hm hE), Measure.prod_apply hE]
  have he (ω : Config) : volume (Prod.mk ω ⁻¹' (levelShift A z ⁻¹' E)) =
      volume (Prod.mk (latticeShift z ω) ⁻¹' E) := by
    exact (measurePreserving_sub_right (volume : Measure ℝ) (A ω z)).measure_preimage
      (measurable_prodMk_left (x := latticeShift z ω) hE).nullMeasurableSet
  simp_rw [he]
  have hg := measurable_measure_prodMk_left hE (ν := (volume : Measure ℝ))
  have ht := lintegral_map hg hθ.measurable (μ := P)
  rw [hθ.map_eq] at ht
  exact ht.symm

end OneCornerCrossingAux
end AhlbergHoffman.A2.PartF
