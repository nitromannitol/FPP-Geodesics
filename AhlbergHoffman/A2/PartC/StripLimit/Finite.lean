/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripLimit.State
public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.Selection

/-! # Measurable finite strip records and their stationary laws -/

@[expose] public noncomputable section

open Set SimpleGraph MeasureTheory Filter Classical
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.StripLimit

/-- A finite walk with a distinguished occurrence of the origin. -/
abbrev PointedWalk (u v : Vertex) :=
  {d : Σ p : grid.Walk u v, Fin (p.length + 1) // d.1.getVert d.2 = 0}

instance (u v : Vertex) : Countable (PointedWalk u v) := inferInstance

instance (u v : Vertex) : MeasurableSpace (Option (PointedWalk u v)) := ⊤

instance (u v : Vertex) : MeasurableSingletonClass (Option (PointedWalk u v)) :=
  ⟨fun _ => trivial⟩

def Good (ξ u v : Vertex) (ω : Config) (d : PointedWalk u v) : Prop :=
  d.1.1.IsPath ∧ IsGeodesic ω d.1.1 ∧ ∀ z ∈ d.1.1.support, z ∈ strip ξ u v

theorem measurableSet_good (ξ u v : Vertex) (d : PointedWalk u v) :
    MeasurableSet {ω | Good ξ u v ω d} :=
  (MeasurableSet.const _).inter
    ((Packing.isClosed_geodesic d.1.1).measurableSet.inter (MeasurableSet.const _))

def Selects (ξ u v : Vertex) (ω : Config) : Option (PointedWalk u v) → Prop
  | none => ¬ ∃ d, Good ξ u v ω d
  | some d => Good ξ u v ω d

theorem exists_selected (ξ u v : Vertex) :
    ∃ f : Config → Option (PointedWalk u v), Measurable f ∧
      ∀ ω, Selects ξ u v ω (f ω) := by
  apply Packing.exists_measurable_choice (Selects ξ u v)
  · intro d
    cases d with
    | none =>
      change MeasurableSet {ω | ¬ ∃ d, Good ξ u v ω d}
      simpa only [← compl_ofPred, Set.ofPred_exists] using
        (MeasurableSet.iUnion (measurableSet_good ξ u v)).compl
    | some d => exact measurableSet_good ξ u v d
  · intro ω
    by_cases h : ∃ d, Good ξ u v ω d
    · exact ⟨some h.choose, h.choose_spec⟩
    · exact ⟨none, h⟩

def selected (ξ u v : Vertex) : Config → Option (PointedWalk u v) :=
  (exists_selected ξ u v).choose

theorem measurable_selected (ξ u v : Vertex) : Measurable (selected ξ u v) :=
  (exists_selected ξ u v).choose_spec.1

theorem selected_spec (ξ u v : Vertex) (ω : Config) :
    Selects ξ u v ω (selected ξ u v ω) := (exists_selected ξ u v).choose_spec.2 ω

def emptyPath : PathRecord := ⟨fun _ => 0, by
  intro k _
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
  exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩⟩

def encode {u v : Vertex} : Option (PointedWalk u v) → Record
  | none => (false, emptyPath)
  | some d => (true, ⟨centeredFiniteWalk d.1.1 d.1.2,
      centeredFiniteWalk_mem_biPathBox d.1.1 (by omega) d.2⟩)

def baseRecord (ξ u v : Vertex) (ω : Config) : Record := encode (selected ξ u v ω)

theorem measurable_baseRecord (ξ u v : Vertex) : Measurable (baseRecord ξ u v) :=
  (measurable_of_countable encode).comp (measurable_selected ξ u v)

theorem baseRecord_active (ξ u v : Vertex) (ω : Config) :
    (baseRecord ξ u v ω).1 = true ↔ ∃ d, Good ξ u v ω d := by
  have hs := selected_spec ξ u v ω
  cases he : selected ξ u v ω with
  | none =>
    simp only [he, Selects] at hs
    simp only [baseRecord, he, encode, Bool.false_eq_true, false_iff]
    exact hs
  | some d =>
    simp only [he, Selects] at hs
    simp only [baseRecord, he, encode, true_iff]
    exact ⟨d, hs⟩

theorem good_exists_iff {ξ u v : Vertex} {ω : Config} (hω : IsMetricConfig ω) :
    (∃ d, Good ξ u v ω d) ↔ 0 ∈ geoSet ω u v ∧ geoSet ω u v ⊆ strip ξ u v := by
  obtain ⟨p, hpath, hp, huniq, hset⟩ := geoSet_eq_support hω u v
  rw [hset]
  constructor
  · rintro ⟨d, hd⟩
    have he := huniq d.1.1 hd.2.1
    refine ⟨?_, ?_⟩
    · have hz := d.1.1.getVert_mem_support d.1.2
      rw [d.2, he] at hz
      exact hz
    · intro z hz
      apply hd.2.2 z
      change z ∈ p.support at hz
      simpa only [he] using hz
  · rintro ⟨hz, hstrip⟩
    obtain ⟨j, hj0, hj⟩ := p.mem_support_iff_exists_getVert.1 hz
    exact ⟨⟨⟨p, ⟨j, by omega⟩⟩, hj0⟩, hpath, hp, hstrip⟩

def lift (ξ u v : Vertex) (ω : Config) : State :=
  (ω, fun i => baseRecord ξ u v (latticeShift (i • rotZ ξ) ω))

theorem measurable_lift (ξ u v : Vertex) : Measurable (lift ξ u v) :=
  measurable_id.prodMk (measurable_pi_iff.2 fun i =>
    (measurable_baseRecord ξ u v).comp (measurable_latticeShift (i • rotZ ξ)))

theorem shift_lift (ξ u v : Vertex) (ω : Config) :
    shift (rotZ ξ) (lift ξ u v ω) = lift ξ u v (latticeShift (rotZ ξ) ω) := by
  apply Prod.ext
  · rfl
  funext i
  simp only [shift, lift, latticeShift_latticeShift, add_smul, one_smul]
  rw [add_comm (rotZ ξ) (i • rotZ ξ)]

def law (P : Measure Config) [IsProbabilityMeasure P] (ξ u v : Vertex) :
    ProbabilityMeasure State :=
  ⟨P.map (lift ξ u v),
    (Measure.isProbabilityMeasure_map_iff (measurable_lift ξ u v).aemeasurable).2 inferInstance⟩

theorem law_fst (P : Measure Config) [IsProbabilityMeasure P] (ξ u v : Vertex) :
    (law P ξ u v : Measure State).map Prod.fst = P := by
  change (P.map (lift ξ u v)).map Prod.fst = P
  rw [Measure.map_map measurable_fst (measurable_lift ξ u v)]
  exact Measure.map_id

theorem law_shift (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationInvariant P) (ξ u v : Vertex) :
    MeasurePreserving (shift (rotZ ξ)) (law P ξ u v : Measure State)
      (law P ξ u v : Measure State) := by
  refine ⟨(continuous_shift _).measurable, ?_⟩
  change (P.map (lift ξ u v)).map (shift (rotZ ξ)) = P.map (lift ξ u v)
  rw [Measure.map_map (continuous_shift _).measurable (measurable_lift ξ u v)]
  have he : shift (rotZ ξ) ∘ lift ξ u v = lift ξ u v ∘ latticeShift (rotZ ξ) :=
    funext (shift_lift ξ u v)
  rw [he, ← Measure.map_map (measurable_lift ξ u v) (measurable_latticeShift _),
    (hP _).map_eq]

theorem law_active_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (ξ u v : Vertex) :
    (law P ξ u v : Measure State) {w | 0 ∈ active w} =
      P {ω | 0 ∈ geoSet ω u v ∧ geoSet ω u v ⊆ strip ξ u v} := by
  change P.map (lift ξ u v) {w | 0 ∈ active w} = _
  rw [Measure.map_apply (measurable_lift ξ u v) (isClopen_active 0).isClosed.measurableSet]
  apply measure_congr
  filter_upwards [ae_isMetricConfig P hP] with ω hω
  apply propext
  change ((baseRecord ξ u v (latticeShift (0 • rotZ ξ) ω)).1 = true) ↔ _
  rw [zero_smul, latticeShift_zero, baseRecord_active, good_exists_iff hω]

end AhlbergHoffman.A2.PartC.StripLimit
