/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.ExposureAuxFirstSet

/-!
# Exposure of the lowest decisive level

Source: Part I, Section 5 and (5.1) (the first level admitting a witness decides using only bonds at or below that level).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Exposure of the lowest decisive level** (Part I, Section 5 and (5.1)). For i.i.d. weights, a level function `Φ` on sites,
a finite set `V` of sites and events `W v` depending only on the bonds with both ends at level at most `Φ v` and `G v`
depending only on the bonds with an end strictly above `Φ v`, if `P(G v) ≥ p` for all `v ∈ V`, then
`p P(⋃ W v) ≤ P(⋃ (W v ∩ G v))`. -/
theorem mul_measure_iUnion_le_measure_iUnion_inter (P : Measure Config) [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (Φ : ℤ × ℤ → ℝ) (V : Finset (ℤ × ℤ))
    (W G : ℤ × ℤ → Set Config) (p : ℝ≥0∞)
    (hW : ∀ v ∈ V, MeasurableSet[cylinderEvents {e : Edge | ∀ y ∈ (e : Sym2 (ℤ × ℤ)), Φ y ≤ Φ v}] (W v))
    (hG : ∀ v ∈ V, MeasurableSet[cylinderEvents {e : Edge | ∃ y ∈ (e : Sym2 (ℤ × ℤ)), Φ v < Φ y}] (G v))
    (hp : ∀ v ∈ V, p ≤ P (G v)) :
    p * P (⋃ v ∈ V, W v) ≤ P (⋃ v ∈ V, (W v ∩ G v)) := by
  classical
  obtain ⟨key, hkey, hkey_le⟩ := ExposureAux.exists_levelKey Φ
  let S : ℤ × ℤ → Set Edge := fun v ↦ {e : Edge | ∀ y ∈ (e : Sym2 (ℤ × ℤ)), Φ y ≤ Φ v}
  let T : ℤ × ℤ → Set Edge := fun v ↦ {e : Edge | ∃ y ∈ (e : Sym2 (ℤ × ℤ)), Φ v < Φ y}
  have hST : ∀ v, Disjoint (S v) (T v) := by
    intro v
    rw [Set.disjoint_left]
    rintro e he ⟨y, hy, hlt⟩
    exact absurd (he y hy) (not_le.2 hlt)
  have hE : ∀ v ∈ V, MeasurableSet[cylinderEvents (S v)] (ExposureAux.firstSet key V W v) := by
    intro v hv
    refine ExposureAux.measurableSet_firstSet (m := fun u ↦ cylinderEvents (S u)) hv hW ?_
    intro u _ hlt
    refine cylinderEvents_mono (fun e he y hy ↦ (he y hy).trans (hkey_le u v hlt))
  have hEG : ∀ v ∈ V, p * P (ExposureAux.firstSet key V W v) ≤
      P (ExposureAux.firstSet key V W v ∩ G v) := fun v hv ↦
    ExposureAux.mul_measure_le_measure_inter hP (hST v) (hE v hv) (hG v hv) (hp v hv)
  have hdisj := ExposureAux.pairwiseDisjoint_firstSet (key := key) (V := V) (W := W)
    (hkey.injOn)
  calc p * P (⋃ v ∈ V, W v) = p * P (⋃ v ∈ V, ExposureAux.firstSet key V W v) := by
        rw [ExposureAux.iUnion_firstSet]
    _ = p * ∑ v ∈ V, P (ExposureAux.firstSet key V W v) := by
        rw [measure_biUnion_finset hdisj fun v hv ↦ cylinderEvents_le_pi _ (hE v hv)]
    _ = ∑ v ∈ V, p * P (ExposureAux.firstSet key V W v) := Finset.mul_sum _ _ _
    _ ≤ ∑ v ∈ V, P (ExposureAux.firstSet key V W v ∩ G v) := Finset.sum_le_sum hEG
    _ = P (⋃ v ∈ V, (ExposureAux.firstSet key V W v ∩ G v)) := by
        rw [measure_biUnion_finset
          (fun u hu v hv huv ↦ (hdisj hu hv huv).mono Set.inter_subset_left Set.inter_subset_left)
          fun v hv ↦ (cylinderEvents_le_pi _ (hE v hv)).inter (cylinderEvents_le_pi _ (hG v hv))]
    _ ≤ P (⋃ v ∈ V, (W v ∩ G v)) :=
        measure_mono (Set.iUnion₂_mono fun v _ ↦
          Set.inter_subset_inter_left _ (ExposureAux.firstSet_subset v))

end AhlbergHoffman.Ordinary
