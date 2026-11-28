/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses4.Access
import Mathlib.Tactic

/-! # The source design is one of the finitely many slab designs

The slabs of `sourceType g o Q` are `⌊c₁ h(A) + c₂ h(B)⌋ − 10` and `⌈d₁ h(A) + d₂ h(B)⌉ + 10` with
`|cᵢ|, |dᵢ| ≤ Q`. For the chosen frame `|h(A)| + |h(B)| ≤ 3`, so every slab lies in
`[−(3Q+11), 3Q+11] ⊆ [−B, B]`, `B = faceSlabBound f Q ≥ 40 Q + 60`. The chosen frame also has
exterior geometry factor `1` (the source design's envelope window is
`cutWindow H · exteriorGeometryFactor g o`, `NumericClauses4.accessU_factor`). Hence the source design
is the slab design of an explicit table (`sourceDesign_eq_slab`), and its cut-tail constant is one
term of the finite maximum `uniformObjectiveBudget` defining `κ.A`.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses5
open Integrator Recipes Recipes.Access Extraction NumericClauses3 NumericClauses4

section Table

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem abs_testInt_le (Q : ℕ) (j : Fin (2*Q+1)) : |(testInt Q j : ℝ)| ≤ Q := by
  unfold testInt
  have h := j.isLt
  rw [abs_le]
  constructor
  · push_cast
    have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    linarith
  · push_cast
    have : ((j : ℕ) : ℝ) ≤ 2*Q := by exact_mod_cast (by omega : (j : ℕ) ≤ 2*Q)
    linarith

/-- The integral lower slab of a source test. -/
def slabLowInt (g : RoadGeometry f) (o : Fin 2) (Q : ℕ) (i : TestIndex Q) : ℤ :=
  ⌊(testInt Q (i.1 0) : ℝ) * f.h (Output.outputDirection g o) +
    (testInt Q (i.1 1) : ℝ) * f.h (Output.outputDirection g (Gauges.transverse o))⌋ - 10

/-- The integral upper slab of a source test. -/
def slabHighInt (g : RoadGeometry f) (o : Fin 2) (Q : ℕ) (i : TestIndex Q) : ℤ :=
  ⌈(testInt Q (i.1 2) : ℝ) * f.h (Output.outputDirection g o) +
    (testInt Q (i.1 3) : ℝ) * f.h (Output.outputDirection g (Gauges.transverse o))⌉ + 10

theorem lin_le (Q : ℕ) (j k : Fin (2*Q+1)) {a b : ℝ} (hab : |a| + |b| ≤ 3) :
    |(testInt Q j : ℝ) * a + (testInt Q k : ℝ) * b| ≤ 3 * Q := by
  have hj := abs_testInt_le Q j
  have hk := abs_testInt_le Q k
  have h1 : |(testInt Q j : ℝ) * a| ≤ Q * |a| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)
  have h2 : |(testInt Q k : ℝ) * b| ≤ Q * |b| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  calc |(testInt Q j : ℝ) * a + (testInt Q k : ℝ) * b|
      ≤ |(testInt Q j : ℝ) * a| + |(testInt Q k : ℝ) * b| := abs_add_le _ _
    _ ≤ Q * |a| + Q * |b| := add_le_add h1 h2
    _ = Q * (|a| + |b|) := by ring
    _ ≤ Q * 3 := mul_le_mul_of_nonneg_left hab hQ
    _ = 3 * Q := by ring

theorem slab_bounds (g : RoadGeometry f) (o : Fin 2) (Q : ℕ)
    (hab : |f.h (Output.outputDirection g o)| +
      |f.h (Output.outputDirection g (Gauges.transverse o))| ≤ 3) (i : TestIndex Q) :
    -(3*(Q:ℤ)+11) ≤ slabLowInt g o Q i ∧ slabLowInt g o Q i ≤ 3*(Q:ℤ)+11 ∧
      -(3*(Q:ℤ)+11) ≤ slabHighInt g o Q i ∧ slabHighInt g o Q i ≤ 3*(Q:ℤ)+11 := by
  have hl := abs_le.1 (lin_le Q (i.1 0) (i.1 1) hab)
  have hh := abs_le.1 (lin_le Q (i.1 2) (i.1 3) hab)
  unfold slabLowInt slabHighInt
  set x := (testInt Q (i.1 0) : ℝ) * f.h (Output.outputDirection g o) +
    (testInt Q (i.1 1) : ℝ) * f.h (Output.outputDirection g (Gauges.transverse o))
  set y := (testInt Q (i.1 2) : ℝ) * f.h (Output.outputDirection g o) +
    (testInt Q (i.1 3) : ℝ) * f.h (Output.outputDirection g (Gauges.transverse o))
  have f1 := Int.floor_le x
  have f2 := Int.lt_floor_add_one x
  have c1 := Int.le_ceil y
  have c2 := Int.ceil_lt_add_one y
  have e1 : ((⌊x⌋ : ℤ) : ℝ) ≤ 3 * Q := f1.trans hl.2
  have e2 : -(3 * (Q : ℝ)) - 1 < ((⌊x⌋ : ℤ) : ℝ) := by linarith [hl.1]
  have e3 : ((⌈y⌉ : ℤ) : ℝ) < 3 * Q + 1 := by linarith [hh.2]
  have e4 : -(3 * (Q : ℝ)) ≤ ((⌈y⌉ : ℤ) : ℝ) := hh.1.trans c1
  have e1' : ⌊x⌋ ≤ 3 * (Q : ℤ) := by exact_mod_cast e1
  have e2' : -(3 * (Q : ℤ)) - 1 < ⌊x⌋ := by exact_mod_cast e2
  have e3' : ⌈y⌉ < 3 * (Q : ℤ) + 1 := by exact_mod_cast e3
  have e4' : -(3 * (Q : ℤ)) ≤ ⌈y⌉ := by exact_mod_cast e4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem faceSlabBound_ge (f : FlatFace μ) (Q : ℕ) : 3 * Q + 11 ≤ faceSlabBound f Q := by
  unfold faceSlabBound
  have h1 : (0 : ℝ) ≤ ‖f.h‖ := norm_nonneg _
  have h2 : (0 : ℝ) ≤ ‖f.a‖ + ‖f.b‖ := by positivity
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h3 : (3 * Q + 11 : ℕ) ≤ (10 * ((Q : ℝ) + 1) * (‖f.h‖ + 1) * (‖f.a‖ + ‖f.b‖ + 4) + 20) := by
    push_cast
    have h4 : 4 ≤ (‖f.h‖ + 1) * (‖f.a‖ + ‖f.b‖ + 4) := by nlinarith
    nlinarith
  exact Nat.cast_le.1 (h3.trans (Nat.le_ceil _))

/-- The slab table of the source design, for a frame with bounded slopes. -/
def sourceSlabTable (g : RoadGeometry f) (o : Fin 2) (Q : ℕ)
    (hab : |f.h (Output.outputDirection g o)| +
      |f.h (Output.outputDirection g (Gauges.transverse o))| ≤ 3) :
    SlabTable Q (faceSlabBound f Q) := fun i =>
  (⟨(slabLowInt g o Q i + faceSlabBound f Q).toNat, by
      have h := slab_bounds g o Q hab i
      have hB := faceSlabBound_ge f Q
      omega⟩,
    ⟨(slabHighInt g o Q i + faceSlabBound f Q).toNat, by
      have h := slab_bounds g o Q hab i
      have hB := faceSlabBound_ge f Q
      omega⟩)

theorem sourceType_eq_slab (g : RoadGeometry f) (o : Fin 2) (Q : ℕ)
    (hab : |f.h (Output.outputDirection g o)| +
      |f.h (Output.outputDirection g (Gauges.transverse o))| ≤ 3) (i : TestIndex Q) :
    sourceType g o Q i = slabType Q (faceSlabBound f Q) (sourceSlabTable g o Q hab) i := by
  have h := slab_bounds g o Q hab i
  have hB := faceSlabBound_ge f Q
  have hl : 0 ≤ slabLowInt g o Q i + faceSlabBound f Q := by omega
  have hh : 0 ≤ slabHighInt g o Q i + faceSlabBound f Q := by omega
  dsimp only [sourceType, slabType]
  congr 1
  · show ((⌊(testInt Q (i.1 0) : ℝ) * f.h (Output.outputDirection g o) +
        (testInt Q (i.1 1) : ℝ) * f.h (Output.outputDirection g (Gauges.transverse o))⌋ : ℤ) : ℚ) - 10 =
      (((slabLowInt g o Q i + faceSlabBound f Q).toNat : ℕ) : ℚ) - ((faceSlabBound f Q : ℤ) : ℚ)
    have e : (((slabLowInt g o Q i + faceSlabBound f Q).toNat : ℕ) : ℤ) =
        slabLowInt g o Q i + faceSlabBound f Q := Int.toNat_of_nonneg hl
    have e' : (((slabLowInt g o Q i + faceSlabBound f Q).toNat : ℕ) : ℚ) =
        ((slabLowInt g o Q i + faceSlabBound f Q : ℤ) : ℚ) := by exact_mod_cast e
    rw [e']
    unfold slabLowInt
    push_cast
    ring
  · show ((⌈(testInt Q (i.1 2) : ℝ) * f.h (Output.outputDirection g o) +
        (testInt Q (i.1 3) : ℝ) * f.h (Output.outputDirection g (Gauges.transverse o))⌉ : ℤ) : ℚ) + 10 =
      (((slabHighInt g o Q i + faceSlabBound f Q).toNat : ℕ) : ℚ) - ((faceSlabBound f Q : ℤ) : ℚ)
    have e : (((slabHighInt g o Q i + faceSlabBound f Q).toNat : ℕ) : ℤ) =
        slabHighInt g o Q i + faceSlabBound f Q := Int.toNat_of_nonneg hh
    have e' : (((slabHighInt g o Q i + faceSlabBound f Q).toNat : ℕ) : ℚ) =
        ((slabHighInt g o Q i + faceSlabBound f Q : ℤ) : ℚ) := by exact_mod_cast e
    rw [e']
    unfold slabHighInt
    push_cast
    ring

theorem sourceDesign_eq_slab (p : ℝ) (g : RoadGeometry f) (o : Fin 2) (m : ℕ)
    (hab : |f.h (Output.outputDirection g o)| +
      |f.h (Output.outputDirection g (Gauges.transverse o))| ≤ 3)
    (hG : exteriorGeometryFactor g o = 1) :
    sourceDesign p g o 66 m = slabDesign p 66 m (faceSlabBound f (10000*(candidateRadius 66 m+1)))
      (sourceSlabTable g o (10000*(candidateRadius 66 m+1)) hab) := by
  dsimp only [sourceDesign, slabDesign]
  congr 1
  · funext j
    exact sourceType_eq_slab g o _ hab _
  · rw [hG, mul_one]

end Table

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request ((sourceOrderedData hPF hp hMoment hμ).schedule.constants f))
  (o : Fin 2)
  (hex : ∃ g : RoadGeometry f,
    sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r) g)

local notation "SOD" => sourceOrderedData hPF hp hMoment hμ

include hex in
/-- The source design's cut-tail constant is one term of the finite maximum `κ.A`. -/
theorem cutTail_le_A (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) :
    cutTailConstant (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p))
        (objectiveBudget hPF hp hMoment hμ hAtom
          (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p))) ≤
      (accessU hPF hp hMoment hμ f r).A := by
  have hab := abs_h_directions hPF hp hMoment hμ f r o hex
  rw [sourceDesign_eq_slab p _ o _ hab (accessU_factor hPF hp hMoment hμ f r o hex)]
  show _ ≤ uniformObjectiveBudget hPF hp hMoment hμ f (sourceCandidates p)
  unfold uniformObjectiveBudget
  dsimp only
  rw [dite_eq_left hAtom]
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans (le_max_right 0 _) ?_
  exact Finset.le_sup' (fun t => max 0 (cutTailConstant
    (slabDesign p 66 (sourceCandidates p) (faceSlabBound f (10000*(candidateRadius 66 (sourceCandidates p)+1))) t)
    (objectiveBudget hPF hp hMoment hμ hAtom
      (slabDesign p 66 (sourceCandidates p)
        (faceSlabBound f (10000*(candidateRadius 66 (sourceCandidates p)+1))) t))))
    (Finset.mem_univ _)

include hex in
/-- The source design's corridor budget is one term of the slab maximum (design pass 2). -/
theorem corridor_le_uniform :
    corridorMeanBudget hPF hp hMoment hμ 66 100 (sourceCandidates p) f
        (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p)) ≤
      uniformCorridorBudget hPF hp hMoment hμ f (sourceCandidates p) := by
  have hab := abs_h_directions hPF hp hMoment hμ f r o hex
  rw [sourceDesign_eq_slab p _ o _ hab (accessU_factor hPF hp hMoment hμ f r o hex)]
  unfold uniformCorridorBudget
  dsimp only
  refine le_trans ?_ (le_max_right _ _)
  exact Finset.le_sup' (fun t => corridorMeanBudget hPF hp hMoment hμ 66 100 (sourceCandidates p) f
    (slabDesign p 66 (sourceCandidates p)
      (faceSlabBound f (10000*(candidateRadius 66 (sourceCandidates p)+1))) t))
    (Finset.mem_univ _)

include hex in
/-- Ten times the corridor mean budget of the source design is at most `C₀` of `accessU`. -/
theorem corridor_le_C₀ :
    10 * corridorMeanBudget hPF hp hMoment hμ 66 100 (sourceCandidates p) f
        (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p)) ≤
      (accessU hPF hp hMoment hμ f r).C₀ := by
  rw [accessU_C₀]
  exact mul_le_mul_of_nonneg_left (corridor_le_uniform hPF hp hMoment hμ f r o hex) (by norm_num)

include hex in
/-- Twenty times the corridor mean budget of the source design, plus the endpoint mean budget, is at
most `C₁` of `accessU`. -/
theorem corridor_endpoint_le_C₁ :
    20 * corridorMeanBudget hPF hp hMoment hμ 66 100 (sourceCandidates p) f
        (sourceDesign p ((SOD).schedule.plan f r).g o 66 (sourceCandidates p)) +
      endpointMeanBudget hPF hp hMoment hμ 66 100 f ≤ (accessU hPF hp hMoment hμ f r).C₁ := by
  rw [accessU_C₁]
  refine add_le_add
    (mul_le_mul_of_nonneg_left (corridor_le_uniform hPF hp hMoment hμ f r o hex) (by norm_num)) ?_
  exact le_max_right _ _

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses5
