/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.AdmissibleRestrictedRoad
public import AhlbergHoffman.Strict.Roads.EmptyPrivateField
public import AhlbergHoffman.Strict.Roads.PatchInitialization
public import AhlbergHoffman.Strict.Roads.Nonnegative

/-! # The initialization upper bound for the road infimum

Both roads use one fixed empty
private field. The finite-patch mean and the admissible construction
are assembled before taking the extended-real infimum.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

theorem roadInfimum_upper_on_progression {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {f : FlatFace μ} (g : RoadGeometry f) :
    ∃ C : ℝ, 0 < C ∧ ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
      0 ≤ roadInfimum P f g n ∧ roadInfimum P f g n ≤
        ((C * (n : ℝ) ^ max (8 / (7 + p)) ((3 - p) / 2) : ℝ) : EReal) := by
  obtain ⟨m, q, N, C, hC, hmesh, hpatch⟩ := exists_initial_patches hPF hp hp₂ hMoment hAtom hμ g
  refine ⟨(m : ℝ) * C, by positivity, q, N, fun n hn hnN => ?_⟩
  refine ⟨roadInfimum_nonneg hPF p hp hMoment hμ f g n, ?_⟩
  obtain ⟨za, hza, hza0, hVA, hiA, hmeanA⟩ := hpatch n (PNat.dvd_iff.2 hn) hnN
    (directionA g) (by simp)
  obtain ⟨zb, hzb, hzb0, hVB, hiB, hmeanB⟩ := hpatch n (PNat.dvd_iff.2 hn) hnN
    (directionB g) (by simp)
  have := hVA
  have := hVB
  let ρ : ℝ := (g.s : ℝ) / 4000
  let r : ℝ := (g.s : ℝ) / 1000
  let V := obliqueBall g.frame 0 (ρ * n)
  have hs : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hs1 : (g.s : ℝ) < 1 := by exact_mod_cast (g.s_lt.trans (by norm_num : (1 / 4 : ℚ) < 1))
  have htrackA : ρ + ‖g.frame (directionA g)‖ / m ≤ r := by
    have hh := (div_le_div_iff_of_pos_right (show (0 : ℝ) < m by positivity)).2
      (norm_frame_directionA_le_one g)
    dsimp only [ρ, r]
    linarith only [hh, hmesh, hs]
  have htrackB : ρ + ‖g.frame (directionB g)‖ / m ≤ r := by
    have hh := (div_le_div_iff_of_pos_right (show (0 : ℝ) < m by positivity)).2
      (norm_frame_directionB_le_one g)
    dsimp only [ρ, r]
    linarith only [hh, hmesh, hs]
  have hr10 : r ≤ 10 := by dsimp only [r]; linarith only [hs1]
  let U := emptyPrivateField
  let RA := restrictedAdmissibleRoad hPF n m g.frame (directionA g) ρ r hza0 hza hiA htrackA hr10 U
  let RB := restrictedAdmissibleRoad hPF n m g.frame (directionB g) ρ r hzb0 hzb hiB htrackB hr10 U
  let := U.sampleMeasurable
  let mean (R : Config × (U.Index → U.Sample) → ParametrizedWalk) : ℝ :=
    ∫ q, roadPeriodCost q.1 (R q) 0 - f.h (walkPoint (R q) (cutParameter (R q) 1) -
      walkPoint (R q) (cutParameter (R q) 0)) ∂(P.prod (Measure.infinitePi U.law))
  have hA : mean RA.rule ≤ (m : ℝ) * C * (n : ℝ) ^ max (chi p) ((3 - p) / 2) := by
    change (∫ q : Config × (U.Index → U.Sample),
      roadPeriodCost q.1 (restrictedPatchWalk V za hza0 m q.1) 0 -
        f.h (walkPoint (restrictedPatchWalk V za hza0 m q.1)
            (cutParameter (restrictedPatchWalk V za hza0 m q.1) 1) -
          walkPoint (restrictedPatchWalk V za hza0 m q.1)
            (cutParameter (restrictedPatchWalk V za hza0 m q.1) 0))
      ∂(P.prod (Measure.infinitePi U.law))) ≤ _
    rw [integral_restrictedPatch_signed_period V za hPF hiA hza0 m f.h U]
    calc
      _ ≤ (m : ℝ) * (C * (n : ℝ) ^ max (chi p) ((3 - p) / 2)) :=
        mul_le_mul_of_nonneg_left hmeanA (by positivity)
      _ = _ := by ring
  have hB : mean RB.rule ≤ (m : ℝ) * C * (n : ℝ) ^ max (chi p) ((3 - p) / 2) := by
    change (∫ q : Config × (U.Index → U.Sample),
      roadPeriodCost q.1 (restrictedPatchWalk V zb hzb0 m q.1) 0 -
        f.h (walkPoint (restrictedPatchWalk V zb hzb0 m q.1)
            (cutParameter (restrictedPatchWalk V zb hzb0 m q.1) 1) -
          walkPoint (restrictedPatchWalk V zb hzb0 m q.1)
            (cutParameter (restrictedPatchWalk V zb hzb0 m q.1) 0))
      ∂(P.prod (Measure.infinitePi U.law))) ≤ _
    rw [integral_restrictedPatch_signed_period V zb hPF hiB hzb0 m f.h U]
    calc
      _ ≤ (m : ℝ) * (C * (n : ℝ) ^ max (chi p) ((3 - p) / 2)) :=
        mul_le_mul_of_nonneg_left hmeanB (by positivity)
      _ = _ := by ring
  have hinf : roadInfimum P f g n ≤ (max (mean RA.rule) (mean RB.rule) : ℝ) := by
    exact sInf_le ⟨U, RA, RB, rfl⟩
  exact hinf.trans (EReal.coe_le_coe_iff.2 (by simpa only [chi] using max_le hA hB))

end AhlbergHoffman.Strict.Roads
