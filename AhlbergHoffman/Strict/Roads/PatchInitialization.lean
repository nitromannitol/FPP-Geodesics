/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.PatchScale

/-! # Confined patches for both road directions on a common progression

The subdivision and progression
are fixed before the scale. The radius is one quarter of the road's tracking
radius in microscopic units.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Roads

theorem exists_initial_patches {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {f : FlatFace μ} (g : RoadGeometry f) :
    ∃ m q N : ℕ+, ∃ C : ℝ, 0 < C ∧ 1 / (m : ℝ) ≤ (g.s : ℝ) / 4000 ∧
      ∀ n : ℕ+, q ∣ n → N ≤ n →
      ∀ d ∈ ({directionA g, directionB g} : Set Plane),
        ∃ z : ℤ × ℤ, toPlane z = ((n : ℝ) / m) • d ∧ z ≠ 0 ∧
          ∃ hV : Nonempty (RestrictedPath (obliqueBall g.frame 0 ((g.s : ℝ) / 4000 * n)) 0 z),
            letI := hV
            Integrable (fun ω => (restrictedCost
              (obliqueBall g.frame 0 ((g.s : ℝ) / 4000 * n)) 0 z ω : ℝ)) P ∧
            (∫ ω, (restrictedCost (obliqueBall g.frame 0 ((g.s : ℝ) / 4000 * n)) 0 z ω : ℝ) ∂P) -
                f.h (toPlane z) ≤ C * (n : ℝ) ^ max (chi p) ((3 - p) / 2) := by
  have hs : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  let L := planeL1 (directionA g) + planeL1 (directionB g)
  obtain ⟨m, hm, C, hC, hbound⟩ := exists_patch_subdivision_bound hPF hp hp₂ hMoment hAtom hμ
    g.frame (L := L) (show 0 < (g.s : ℝ) / 4000 by positivity) ⌈4000 / (g.s : ℝ)⌉₊
  have hmesh : 1 / (m : ℝ) ≤ (g.s : ℝ) / 4000 := by
    have hh : 4000 / (g.s : ℝ) ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    have hh' := (div_le_iff₀ hs).1 hh
    apply (div_le_iff₀ (show 0 < (m : ℝ) by positivity)).2
    nlinarith only [hh']
  obtain ⟨q, hq⟩ := exists_patch_progression g m
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
  let N' : ℕ+ := ⟨max 1 N, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
  refine ⟨m, q, N', C, hC, hmesh, fun n hn hnN d hd => ?_⟩
  have hnN' : N ≤ (n : ℕ) := (le_max_right 1 N).trans hnN
  have hd0 : d ≠ 0 := by
    rcases hd with (rfl | rfl)
    · exact directionA_ne_zero g
    · exact directionB_ne_zero g
  have hLd : planeL1 d ≤ L := by
    rcases hd with (rfl | rfl)
    · exact le_add_of_nonneg_right (by unfold planeL1; positivity)
    · exact le_add_of_nonneg_left (by unfold planeL1; positivity)
  obtain ⟨z, hz⟩ : ∃ z : ℤ × ℤ, toPlane z = ((n : ℝ) / m) • d := by
    rcases hd with (rfl | rfl)
    · exact (hq n hn).1
    · exact (hq n hn).2
  have hz0 : z ≠ 0 := by
    intro he
    have hh : ((n : ℝ) / (m : ℝ)) • d = 0 := hz.symm.trans (he ▸ Shape.toPlane_zero)
    exact hd0 ((smul_eq_zero.mp hh).resolve_left (by positivity))
  obtain ⟨hV, hi, hmean⟩ := hN (n : ℕ) hnN' d z hd0 hLd hz
  refine ⟨z, hz, hz0, hV, hi, ?_⟩
  have hnorm : μ.1 d = f.h d := by
    rcases hd with (rfl | rfl)
    · exact norm_directionA g
    · exact norm_directionB g
  have he : μ.1 (toPlane z) = f.h (toPlane z) := by
    rw [hz, map_smul_eq_mul, Real.norm_of_nonneg (by positivity), map_smul, hnorm]
    rfl
  rwa [he] at hmean

end AhlbergHoffman.Strict.Roads
