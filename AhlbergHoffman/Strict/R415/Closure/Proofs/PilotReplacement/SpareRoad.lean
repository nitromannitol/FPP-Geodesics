/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.SpareGeometry
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P2_Gauge_RecordEndpoints
import Mathlib.Tactic

/-! # The spare road's period cost is local

The raw cost of a road between two marked cuts is a function of three window records and of the
environment on their edges (`rawOccurrenceCost_cuts_eq_records`). The spare road's window records
are functions of the spare-role inputs of their radius-10 tubes (`AdmissibleRoad.locality`,
through `MomentEstimates.measurable_world_record_of_support`), so the raw cost of a spare period in a
FIXED environment agrees on worlds agreeing on the slot support (`spareRoad_rawCost_eq`). The masked
spare-box environment agrees there too (`maskedEnvironment_spareBox_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Raw costs between marked cuts from records -/

/-- The raw cost between the marked cuts `j` and `j + 1`, from the records of the windows
`[j − 1, j + 2]`, `[j, j + 2]`, `[j + 1, j + 2]`. -/
def cutCostOfRecords (h : Plane →L[ℝ] ℝ) (env : Config) (x y₀ y₁ : LocalRecord) : ℝ :=
  (P2.recordCutPrimitive env x.2 y₁.2 - h y₁.1.1) - (P2.recordCutPrimitive env x.2 y₀.2 - h y₀.1.1)

theorem rawOccurrenceCost_cuts_eq_records (h : Plane →L[ℝ] ℝ) (env : Config) (R : ParametrizedWalk)
    (j : ℤ) :
    P2.rawOccurrenceCost h env R (cutParameter R j) (cutParameter R ((j : ℝ) + 1)) =
      cutCostOfRecords h env (roadRecord R ((j : ℝ) - 1) ((j : ℝ) + 2) (by linarith))
        (roadRecord R (j : ℝ) ((j : ℝ) + 2) (by linarith))
        (roadRecord R ((j : ℝ) + 1) ((j : ℝ) + 2) (by linarith)) := by
  have hab : (j : ℝ) - 1 < (j : ℝ) + 2 := by linarith
  have h0 : (j : ℝ) < (j : ℝ) + 2 := by linarith
  have h1 : (j : ℝ) + 1 < (j : ℝ) + 2 := by linarith
  have e0 := P2.recordCutPrimitive_eq env R hab h0
  have e1 := P2.recordCutPrimitive_eq env R hab h1
  simp only [cutCostOfRecords, e0, e1, P2.rawOccurrenceCost, P2.signedOccurrencePrimitive]
  simp only [roadRecord]
  ring

theorem measurable_cutCostOfRecords {Ω : Type*} [MeasurableSpace Ω] (h : Plane →L[ℝ] ℝ)
    (env : Config) {x y₀ y₁ : Ω → LocalRecord} (hx : Measurable x) (hy₀ : Measurable y₀)
    (hy₁ : Measurable y₁) :
    Measurable (fun ω => cutCostOfRecords h env (x ω) (y₀ ω) (y₁ ω)) := by
  have hh : Measurable (fun v : Plane => h v) := h.continuous.measurable
  have hc₁ := P2.measurable_recordCutPrimitive (fun _ : Ω => env) measurable_const
    (fun ω => (x ω).2) (fun ω => (y₁ ω).2) (measurable_snd.comp hx) (measurable_snd.comp hy₁)
  have hc₀ := P2.measurable_recordCutPrimitive (fun _ : Ω => env) measurable_const
    (fun ω => (x ω).2) (fun ω => (y₀ ω).2) (measurable_snd.comp hx) (measurable_snd.comp hy₀)
  exact (hc₁.sub (hh.comp (measurable_fst.comp (measurable_fst.comp hy₁)))).sub
    (hc₀.sub (hh.comp (measurable_fst.comp (measurable_fst.comp hy₀))))

/-! ### The spare road as a world road -/

theorem phase_spareCopy (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    Gauges.phase I (spareCopy I o) ω = ⟨0, I.plan.phaseSize.pos⟩ := by
  have hne : (spareCopy I o).1.2.2 ≠ RoadKind.wall := by
    simp only [spareCopy, RoadKind.spare, RoadKind.wall]
    decide
  simp only [Gauges.phase, hne, ite_false]

theorem inputWorld_spareCopy (I : Run P p S) (o : Fin 2) :
    Gauges.inputWorld I (spareKey o) (spareCopy I o) = spareKey o := by
  unfold Gauges.inputWorld
  split_ifs <;> rfl

theorem offsetVector_zero (I : Run P p S) (d : ℤ × ℤ) :
    Gauges.offsetVector I d ⟨0, I.plan.phaseSize.pos⟩ = 0 := by
  simp only [Gauges.offsetVector, Nat.cast_zero, zero_mul, Int.zero_ediv]
  rfl

/-- The translation of the spare road: its copy's normalized origin. -/
def spareShift (I : Run P p S) (o : Fin 2) : ℤ × ℤ :=
  Gauges.nominalOrigin I (spareCopy I o) +
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I (spareCopy I o)))
      ⟨0, I.plan.phaseSize.pos⟩

theorem spareShift_eq (I : Run P p S) (o : Fin 2) :
    spareShift I o = Gauges.copyOrigin I (spareCopy I o) := by
  simp only [spareShift, Gauges.nominalOrigin, offsetVector_zero, add_zero]
  have h : (spareCopy I o).1.2.1 = ⟨0, I.plan.phaseSize.pos⟩ := rfl
  rw [h, offsetVector_zero, add_zero]

theorem slabCoord_spareShift (I : Run P p S) (o : Fin 2) :
    slabCoord I o (toPlane (spareShift I o)) ∈ Ico 0 1 := by
  rw [spareShift_eq]
  exact slabCoord_spareOrigin I o

theorem spareRoad_eq_zero (I : Run P p S) (ω : I.Ω) :
    spareRoad I 0 ω = World.road I.roads.2.1 (Gauges.retained I (spareKey 0)) (spareKey 0)
      (Gauges.seedCopy I (spareCopy I 0) (spareShift I 0)) (spareShift I 0) ω := by
  simp only [spareRoad, Gauges.road, phase_spareCopy, Gauges.roadAtPhase, inputWorld_spareCopy]
  rfl

theorem spareRoad_eq_one (I : Run P p S) (ω : I.Ω) :
    spareRoad I 1 ω = World.road I.roads.2.2 (Gauges.retained I (spareKey 1)) (spareKey 1)
      (Gauges.seedCopy I (spareCopy I 1) (spareShift I 1)) (spareShift I 1) ω := by
  simp only [spareRoad, Gauges.road, phase_spareCopy, Gauges.roadAtPhase, inputWorld_spareCopy]
  rfl

theorem seedCopy_spare_key (I : Run P p S) (o : Fin 2) (z : ℤ × ℤ) :
    (Gauges.seedCopy I (spareCopy I o) z).1.1 = spareKey o := rfl

/-! ### Window records of the spare road and the raw period cost -/

/-- The tube inputs of a spare window inside `[j − 1, j + 2]` lie in the slot support. -/
theorem spare_tube_mem (I : Run P p S) (hI : Side I) (o : Fin 2) (j : ℤ) {ρ : ℝ} (hρ : 24 ≤ ρ)
    {a b : ℝ} (ha : (j : ℝ) - 1 ≤ a) (hb : b ≤ (j : ℝ) + 2) :
    (∀ e ∈ localityEdges I (direction I o) a b,
      World.environmentCoordinate (Gauges.retained I (spareKey o)) (spareKey o)
        (Bridge.edgeShift (spareShift I o) e) ∈ slotSupport I o ρ Role.spare j) ∧
    (∀ i ∈ localityPrivate I (direction I o) a b,
      (.inr (.inl (Gauges.seedCopy I (spareCopy I o) (spareShift I o),
        I.U.shift (spareShift I o) i)) : I.Coord) ∈ slotSupport I o ρ Role.spare j) := by
  have hz := slabCoord_spareShift I o
  constructor
  · intro e he
    obtain ⟨t, ht, hbd⟩ := slabCoord_edge_of_tube I hI o he (spareShift I o)
    refine envCoord_mem_slotSupport I o j ?_
    have := abs_le.mp hbd
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hz.1, hz.2]
  · intro i hi
    obtain ⟨t, ht, hbd⟩ := slabCoord_private_of_tube I o hi (spareShift I o)
    refine seed_mem_slotSupport I o j _ (seedCopy_spare_key I o _) _ ?_
    have := abs_le.mp hbd
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hz.1, hz.2]

/-- **The raw spare period cost in a fixed environment is local.** -/
theorem spareRoad_rawCost_eq (I : Run P p S) (hI : Side I) (o : Fin 2) (j : ℤ) {ρ : ℝ}
    (hρ : 24 ≤ ρ) (env : Config) (ω ω' : I.Ω)
    (h : ∀ q ∈ slotSupport I o ρ Role.spare j, ω q = ω' q) :
    P2.rawOccurrenceCost I.f.h env (spareRoad I o ω) (cutParameter (spareRoad I o ω) j)
        (cutParameter (spareRoad I o ω) ((j : ℝ) + 1)) =
      P2.rawOccurrenceCost I.f.h env (spareRoad I o ω') (cutParameter (spareRoad I o ω') j)
        (cutParameter (spareRoad I o ω') ((j : ℝ) + 1)) := by
  rw [rawOccurrenceCost_cuts_eq_records, rawOccurrenceCost_cuts_eq_records]
  have hw1 : (j : ℝ) + 1 ≤ (j : ℝ) + 2 := by linarith
  have hw1' : (j : ℝ) - 1 ≤ (j : ℝ) + 1 := by linarith
  let J := slotSupport I o ρ Role.spare j
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · have hrec (a b : ℝ) (hab : a ≤ b) (ha : (j : ℝ) - 1 ≤ a) (hb : b ≤ (j : ℝ) + 2) :
        Measurable[World.observation J] (World.record I.roads.2.1 (Gauges.retained I (spareKey 0))
          (spareKey 0) (Gauges.seedCopy I (spareCopy I 0) (spareShift I 0)) (spareShift I 0) a b
          hab) :=
      measurable_world_record_of_support I I.roads.2.1 (Gauges.retained I (spareKey 0)) (spareKey 0)
        (Gauges.seedCopy I (spareCopy I 0) (spareShift I 0)) (spareShift I 0) a b hab J
        (spare_tube_mem I hI 0 j hρ ha hb).1 (spare_tube_mem I hI 0 j hρ ha hb).2
    have hm := @measurable_cutCostOfRecords I.Ω (World.observation J) I.f.h env _ _ _
      (hrec _ _ (by linarith) le_rfl le_rfl) (hrec _ _ (by linarith) (by linarith) le_rfl)
      (hrec _ _ hw1 hw1' le_rfl)
    have he := Access.eq_of_measurable_iSup_comap hm h
    simp only [World.record] at he
    simp only [spareRoad_eq_zero]
    exact he
  · have hrec (a b : ℝ) (hab : a ≤ b) (ha : (j : ℝ) - 1 ≤ a) (hb : b ≤ (j : ℝ) + 2) :
        Measurable[World.observation J] (World.record I.roads.2.2 (Gauges.retained I (spareKey 1))
          (spareKey 1) (Gauges.seedCopy I (spareCopy I 1) (spareShift I 1)) (spareShift I 1) a b
          hab) :=
      measurable_world_record_of_support I I.roads.2.2 (Gauges.retained I (spareKey 1)) (spareKey 1)
        (Gauges.seedCopy I (spareCopy I 1) (spareShift I 1)) (spareShift I 1) a b hab J
        (spare_tube_mem I hI 1 j hρ ha hb).1 (spare_tube_mem I hI 1 j hρ ha hb).2
    have hm := @measurable_cutCostOfRecords I.Ω (World.observation J) I.f.h env _ _ _
      (hrec _ _ (by linarith) le_rfl le_rfl) (hrec _ _ (by linarith) (by linarith) le_rfl)
      (hrec _ _ hw1 hw1' le_rfl)
    have he := Access.eq_of_measurable_iSup_comap hm h
    simp only [World.record] at he
    simp only [spareRoad_eq_one]
    exact he

/-! ### The masked spare-box environment -/

theorem maskedEnvironment_spareBox_eq (I : Run P p S) (o : Fin 2) (j : ℤ) {ρ : ℝ} (hρ : 4 ≤ ρ)
    (ω ω' : I.Ω) (h : ∀ q ∈ slotSupport I o ρ Role.spare j, ω q = ω' q) :
    maskedEnvironment I (spareKey o) (spareBox I o j) ω =
      maskedEnvironment I (spareKey o) (spareBox I o j) ω' := by
  funext e
  unfold maskedEnvironment
  split_ifs with he
  · exact h _ (envCoord_mem_slotSupport I o j ((slabCoord_of_spareBox I o j he).trans hρ))
  · rfl

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
