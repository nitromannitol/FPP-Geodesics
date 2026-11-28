/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4.Slope
public import AhlbergHoffman.Strict.R415.Closure.Proofs.Design2.ExteriorFactor
import Mathlib.Tactic

/-! # The access constants of the witness

The witness's access constants are `uniformAccessConstants f s m phaseSize`, built from one slab
variant `slabDesign` of the source design. A slab variant differs from `sourceDesign` only in the
slab bounds of its test types, which `testRadius`, `CutKeyIndex`, `cutColorCount`, the corridor
spacing and the corridor budget never read (`testRadius_slab`), provided the exterior geometry
factor of `g` is `1`: the source design's envelope window is `cutWindow H · exteriorGeometryFactor g o`,
the slab variant's is `cutWindow H`. The factor is `1` at the chosen frame
(`source_frame_exists`, `Design2.exteriorGeometryFactor_source`), so the witness-level lemmas below
take the frame existence statement for `(f, r)` as a hypothesis. The thin shape is
`⟨E, κ.H, κ.c, κ.thinWidth e, κ.m₀⟩` and `T = max 0 (κ.threshold e)`.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4
open Integrator Recipes Recipes.Access Extraction NumericClauses3

theorem testRadius_slab {μ : PlaneNorm} {f : FlatFace μ} (p : ℝ) (g : RoadGeometry f) (o : Fin 2)
    (m B : ℕ) (z : SlabTable (10000*(candidateRadius 66 m+1)) B)
    (hG : exteriorGeometryFactor g o = 1) :
    RealizedAccess.testRadius (slabDesign p 66 m B z) 66 =
      RealizedAccess.testRadius (sourceDesign p g o 66 m) 66 := by
  simp only [RealizedAccess.testRadius, RealizedAccess.envelopeRadius, slabDesign, sourceDesign,
    slabType, sourceType, hG, mul_one]
  rfl

theorem corridorSpacing_slab {μ : PlaneNorm} {f : FlatFace μ} (p : ℝ) (g : RoadGeometry f)
    (o : Fin 2) (m B : ℕ) (z : SlabTable (10000*(candidateRadius 66 m+1)) B)
    (hG : exteriorGeometryFactor g o = 1) :
    corridorSpacing (slabDesign p 66 m B z) 66 = corridorSpacing (sourceDesign p g o 66 m) 66 := by
  simp only [corridorSpacing, testRadius_slab p g o m B z hG]
  rfl

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
  (o : Fin 2)

local notation "SOD" => sourceOrderedData hPF hp hMoment hμ

/-- The access constants of the witness. -/
abbrev accessU : AccessConstants :=
  uniformAccessConstants hPF hp hMoment hμ f r.s (sourceCandidates p)
    ((SOD).schedule.plan f r).phaseSize

theorem access_eq : (SOD).access f r o = some (accessU hPF hp hMoment hμ f r) := rfl

theorem access_inv {κ : AccessConstants} (hκ : (SOD).access f r o = some κ) :
    κ = accessU hPF hp hMoment hμ f r :=
  (Option.some_injective _ ((access_eq hPF hp hMoment hμ f r o).symm.trans hκ)).symm

theorem plan_H : ((SOD).schedule.plan f r).H = 66 := rfl

theorem plan_Cnet : ((SOD).schedule.plan f r).Cnet = 100 := rfl

theorem candidates_eq : (SOD).candidates f r = sourceCandidates p := rfl

/-- At the chosen frame (`source_frame_exists` for `(f, r)`) the exterior geometry factor is `1`. -/
theorem accessU_factor
    (hex : ∃ g : RoadGeometry f,
      sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r) g) :
    exteriorGeometryFactor ((SOD).schedule.plan f r).g o = 1 :=
  Design2.exteriorGeometryFactor_source hPF hp hMoment hμ f r hex o

/-- The selected thin-shape matrix lies on the compact arc. -/
theorem shape_E_mem :
    ((SOD).shape f r o).E ∈ (accessU hPF hp hMoment hμ f r).g.matrices := by
  have hδ := shape_δ_pos hPF hp hMoment hμ f r o
  have hfb := sourceFrameBudget_pos f
  rw [shape_E]
  refine ⟨min (1/100) (((SOD).shape f r o).δ/(1000*(sourceFrameBudget f+1))), ⟨?_, ?_⟩, rfl⟩
  · exact (lt_min (by norm_num) (by positivity)).le
  · exact (min_le_left _ _).trans (by norm_num)

/-- The slab variant used by the witness. -/
abbrev slabU : AccessDesign :=
  slabDesign p 66 (sourceCandidates p)
    (faceSlabBound f (10000*(candidateRadius 66 (sourceCandidates p)+1)))
    (fun _ => (⟨0, by omega⟩, ⟨0, by omega⟩))

theorem accessU_S : (accessU hPF hp hMoment hμ f r).S = corridorSpacing (slabU (p := p) f) 66 := rfl

theorem accessU_q : (accessU hPF hp hMoment hμ f r).q =
    cutColorCount (slabU (p := p) f)
      (RealizedAccess.envelopeRadius (slabU (p := p) f) 66 + (slabU (p := p) f).supportRadius + 2) :=
  rfl

theorem accessU_C₀ : (accessU hPF hp hMoment hμ f r).C₀ =
    10*uniformCorridorBudget hPF hp hMoment hμ f (sourceCandidates p) := rfl

theorem accessU_C₁ : (accessU hPF hp hMoment hμ f r).C₁ =
    20*uniformCorridorBudget hPF hp hMoment hμ f (sourceCandidates p) +
      uniformEndpointBudget hPF hp hMoment hμ f := rfl

/-- The parameter `τ` of the access constants is that of the source design. -/
theorem accessU_τ_eq : (accessU hPF hp hMoment hμ f r).τ =
    (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p)).τ := by
  simp only [accessU, uniformAccessConstants, slabDesign, sourceDesign]

/-- At the chosen frame (`source_frame_exists` for `(f, r)`) the constant `r` of the access
constants is the number of test keys: the cardinality of the space of phase assignments on the
test window. -/
theorem accessU_r_eq
    (hex : ∃ g : RoadGeometry f,
      sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r) g) :
    (accessU hPF hp hMoment hμ f r).r =
    Fintype.card (Fin (2*RealizedAccess.testRadius
      (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p)) 66+1) →
        Fin (((SOD).schedule.plan f r).phaseSize : ℕ)) := by
  simp only [accessU, uniformAccessConstants]
  rw [testRadius_slab p _ o _ _ _ (accessU_factor hPF hp hMoment hμ f r o hex)]

/-- At the chosen frame (`source_frame_exists` for `(f, r)`) the constant `r'` of the access
constants is the number of cut keys of the source design. -/
theorem accessU_r'_eq
    (hex : ∃ g : RoadGeometry f,
      sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r) g) :
    (accessU hPF hp hMoment hμ f r).r' =
    Fintype.card (CutKeyIndex (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p))
      (Fin (2*(RealizedAccess.envelopeRadius
          (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p)) 66 +
        (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p)).supportRadius +
          2)+1)) → Fin (((SOD).schedule.plan f r).phaseSize : ℕ)) := by
  have hG := accessU_factor hPF hp hMoment hμ f r o hex
  simp only [accessU, uniformAccessConstants, CutKeyIndex, RealizedAccess.envelopeRadius,
    slabDesign, sourceDesign, hG, mul_one]
  exact Fintype.card_congr' rfl

/-- At the chosen frame (`source_frame_exists` for `(f, r)`) the constant `q` of the access
constants is the cut color count of the source design. -/
theorem accessU_q_eq
    (hex : ∃ g : RoadGeometry f,
      sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r) g) :
    (accessU hPF hp hMoment hμ f r).q =
    cutColorCount (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p))
      (RealizedAccess.envelopeRadius
          (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p)) 66 +
        (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p)).supportRadius + 2) := by
  have hG := accessU_factor hPF hp hMoment hμ f r o hex
  rw [accessU_q]
  simp only [cutColorCount, cutRadius, RealizedAccess.envelopeRadius, slabDesign, sourceDesign, hG,
    mul_one]
  rfl

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4
