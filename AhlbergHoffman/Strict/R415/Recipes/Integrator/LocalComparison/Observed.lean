/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.WindowSupports
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Locally observed weights and extensions through local observations

Restrictions to tracked subsets
carry no measure. Scalar costs are extended before integrating on I.Ω.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

def localEdge (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ))
    (H : ℕ) (e : Edge) : Prop :=
  Gauges.cell I (labelWorld l) a (.inl (none,e)) ∈ Fields.square H (Gauges.registration I a l)

def observedEnvironment (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ))
    (H : ℕ) (ω : I.Ω) : Config :=
  fun e => if localEdge I l a H e then Gauges.environment I (labelWorld l) ω e else 0

theorem measurable_observedEnvironment (I : Run P p S) (l : I.Λ)
    (a : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) :
    Measurable[World.observation (localSpatial I (labelWorld l) a H (Gauges.registration I a l))]
      (observedEnvironment I l a H) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (observedEnvironment I l a H)
    (⨆ e : Edge, MeasurableSpace.comap (fun ω : Config => ω e) inferInstance) ≤ _
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup_le_iff,
    ← measurable_iff_comap_le, Function.comp_def]
  intro e
  by_cases he : localEdge I l a H e
  · have hmem : World.environmentCoordinate (Gauges.retained I (labelWorld l)) (labelWorld l) e ∈
        localSpatial I (labelWorld l) a H (Gauges.registration I a l) := by
      change True ∧ Gauges.cell I (labelWorld l) a
        (.inl (if e ∈ Gauges.retained I (labelWorld l) then none else some (labelWorld l),e)) ∈
          Fields.square H (Gauges.registration I a l)
      exact ⟨trivial, he⟩
    have hm : Measurable[World.observation (localSpatial I (labelWorld l) a H (Gauges.registration I a l))]
        (fun ω : I.Ω => edgeValue I ω
          (if e ∈ Gauges.retained I (labelWorld l) then none else some (labelWorld l)) e) :=
      World.measurable_coordinate hmem
    have heq : (fun ω : I.Ω => observedEnvironment I l a H ω e) =
        (fun ω : I.Ω => edgeValue I ω
          (if e ∈ Gauges.retained I (labelWorld l) then none else some (labelWorld l)) e) := by
      funext ω
      simp only [observedEnvironment, he, ite_true, Gauges.environment, environment_edgeValue]
    rw [heq]
    exact hm
  · simp only [observedEnvironment, he, ite_false]
    exact measurable_const

theorem record_localEdge (I : Run P p S) (l : I.Λ)
    (a : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    (R : ParametrizedWalk) (o : Fin 2) (k : ℤ)
    (hR : TracksAt I (Gauges.nominalPoint I l) o k R 4)
    {b c : ℝ} (hbc : b < c) (hb : (k : ℝ)-9 ≤ b) (hc : c ≤ (k : ℝ)+9)
    (e : P1.RoadEntry) (he : e ∈ (roadRecord R b c hbc.le).2) :
    ∃ hxy : grid.Adj e.1.1 e.1.2, localEdge I l a H ⟨s(e.1.1,e.1.2),hxy⟩ := by
  obtain ⟨hxy,u,hu,hv,θ,hθ⟩ := P1.roadRecord_entry_geometry R hbc e he
  have ht : |R.1.2 u-(k : ℝ)| ≤ 9 := abs_le.mpr
    ⟨by linarith only [hb,hu], by linarith only [hc,hv]⟩
  have hnorm : ‖(R.1.2 u-k) • (Pi.single o (1 : ℝ) : Fin 2 → ℝ)‖ ≤ 9 := by
    simpa only [norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one] using ht
  have hp : ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) •
      (walkPoint R u-Gauges.nominalPoint I l))‖ ≤ 39 := by
    have heq : networkFrame I.plan.g ((1 / (I.n : ℝ)) •
        (walkPoint R u-Gauges.nominalPoint I l)) =
        (networkFrame I.plan.g ((1 / (I.n : ℝ)) •
          (walkPoint R u-Gauges.nominalPoint I l)) - (R.1.2 u-k) • Pi.single o (1 : ℝ)) +
        (R.1.2 u-k) • Pi.single o (1 : ℝ) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans ((add_le_add (hR u) hnorm).trans (by norm_num))
  rw [hθ] at hp
  refine ⟨hxy, cell_mem_square_of_bound I l a H hH (.inl (none, ⟨s(e.1.1,e.1.2),hxy⟩)) ?_⟩
  exact midpoint_chart_bound I hscale hxy θ _ hp

theorem record_observed_weights (I : Run P p S) (l : I.Λ)
    (a : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    (R : ParametrizedWalk) (o : Fin 2) (k : ℤ)
    (hR : TracksAt I (Gauges.nominalPoint I l) o k R 4)
    {b c : ℝ} (hbc : b < c) (hb : (k : ℝ)-9 ≤ b) (hc : c ≤ (k : ℝ)+9)
    (ω : I.Ω) (e : P1.RoadEntry) (he : e ∈ (roadRecord R b c hbc.le).2) :
    P1.labelWeight (Gauges.environment I (labelWorld l) ω) e.1 =
      P1.labelWeight (observedEnvironment I l a H ω) e.1 := by
  obtain ⟨hxy,hedge⟩ := record_localEdge I l a H hH hscale R o k hR hbc hb hc e he
  simp only [P1.labelWeight, hxy, dite_true, observedEnvironment, hedge, ite_true]

def localObservation (I : Run P p S) (J : Set I.Coord) (ω : I.Ω) :
    ∀ i : J, Sample I.U i.1 := fun i => ω i.1

theorem observation_mono (I : Run P p S) {J K : Set I.Coord} (hJK : J ⊆ K) :
    World.observation J ≤ World.observation K :=
  iSup₂_le (fun i hi => le_iSup₂_of_le i (hJK hi) le_rfl)

theorem comap_localObservation (I : Run P p S) (J : Set I.Coord) :
    MeasurableSpace.comap (localObservation I J) inferInstance = World.observation J := by
  simp only [World.observation, localObservation, MeasurableSpace.pi,
    MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def, iSup_subtype]

/-- A pure measurable extension, with no probability measure on the subtype. -/
theorem exists_local_extension (I : Run P p S) (J : Set I.Coord) (s : Set I.Ω)
    (f : s → ℝ) (hf : Measurable[MeasurableSpace.comap
      (fun q : s => localObservation I J q.1) inferInstance] f) :
    ∃ g : I.Ω → ℝ, Measurable[World.observation J] g ∧ ∀ q : s, g q.1 = f q := by
  obtain ⟨g,hg,heq⟩ := hf.exists_eq_measurable_comp
  refine ⟨g ∘ localObservation I J, ?_, ?_⟩
  · rw [← comap_localObservation I J]
    exact hg.comp (comap_measurable (localObservation I J))
  · intro q
    exact (congrFun heq q).symm

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
