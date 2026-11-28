/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeIndependentOfLengthAuxBasic
public import AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeMeanAuxBasic
public import AhlbergHoffman.Strict.Improvement.Obligations.CenteredCondCongrAux
public import AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking

/-! # Removing an exterior excess from the centered product integral -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.MarkedGaugeIndependentOfLengthAux

/-- An integrable summand localized away from the conditioning region contributes zero to the centered integral. -/
theorem centeredCond_add_exterior
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (U : PrivateField) {Λ : Type} (I T : Set Plane) (G H R : World U Λ → ℝ)
    (hdis : Disjoint I T) (hsum : ∀ x, G x = H x + R x)
    (hH : letI := worldMeasurableSpace U Λ; Integrable H (worldLaw P U Λ))
    (hR : letI := worldMeasurableSpace U Λ; Integrable R (worldLaw P U Λ))
    (hloc : letI := worldMeasurableSpace U Λ
      ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), R (mergeWorld T x y) = R x) :
    letI := worldMeasurableSpace U Λ
    ∀ᵐ x ∂(worldLaw P U Λ), centeredCond P I G x = centeredCond P I H x := by
  let := worldMeasurableSpace U Λ
  have := isProbabilityMeasure_worldLaw P U Λ
  have he : I ∩ T = (∅ : Set Plane) ∩ T := by
    rw [Set.disjoint_iff_inter_eq_empty.mp hdis, Set.empty_inter]
  have hp := ae_merge_eq_of_trace P F hPF U I ∅ T R he hloc
  have hempty (x y : World U Λ) : mergeWorld ∅ x y = y := by
    classical
    unfold mergeWorld
    simp only [Set.mem_empty_iff_false, ↓reduceIte]
  simp only [hempty] at hp
  have hsec := Measure.ae_ae_of_ae_prod hp
  have hm := mergeWorld_measurePreserving P F hPF U (Λ := Λ) I
  have hHint := hm.integrable_comp_of_integrable hH
  have hHa := hHint.prod_right_ae
  have hmean : ∫ x, G x ∂(worldLaw P U Λ) =
      (∫ x, H x ∂(worldLaw P U Λ)) + ∫ x, R x ∂(worldLaw P U Λ) := by
    simp only [hsum]
    exact integral_add hH hR
  filter_upwards [hsec, hHa] with x hx hHx
  have hcond : condMean P I G x = condMean P I H x + ∫ y, R y ∂(worldLaw P U Λ) := by
    unfold condMean
    calc
      _ = ∫ y, H (mergeWorld I x y) + R y ∂(worldLaw P U Λ) :=
        integral_congr_ae (hx.mono fun y hy => by rw [hsum, hy])
      _ = _ := integral_add hHx hR
  unfold centeredCond
  rw [hcond, hmean]
  ring

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- For scales exceeding the lattice constant the excess after the hundredth cut is exterior to the gauge window. -/
theorem independent_of_length
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (hn : latticeConstant g ≤ n)
    (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (j : ℕ) (hj : 100 ≤ j) :
    letI := worldMeasurableSpace π.U Λ
    ∀ᵐ x ∂(worldLaw P π.U Λ),
      centeredCond P (gaugeWindow g n c i) (fun y => copyForward π c y i j) x =
        centeredCond P (gaugeWindow g n c i) (fun y => copyForward π c y i 100) x := by
  let := worldMeasurableSpace π.U Λ
  apply centeredCond_add_exterior P F hPF π.U (gaugeWindow g n c i)
    (CopyWindowLocal.copyTube g n c ((i : ℝ) + 100 - 1) ((i : ℝ) + j + 1))
    _ _ (fun x => copyForward π c x (i + 100) (j - 100))
    (tailTube_disjoint g n c i j) (fun x => copyForward_split π c x i j hj)
    (MarkedGaugeMeanAux.integrable_copyForward F hPF p hp hMoment hAtom hμ π c i 100)
    (MarkedGaugeMeanAux.integrable_copyForward F hPF p hp hMoment hAtom hμ π c (i + 100) (j - 100))
  filter_upwards [copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c] with x hx
  exact Filter.Eventually.of_forall fun y =>
    (CopyWindowLocal.copyWindow_local_of_tracking hn π c ((i : ℝ) + 100) ((i : ℝ) + j) x y hx).1
      (i + 100) (j - 100) (by push_cast; linarith) (by
        rw [Int.cast_add, Int.cast_ofNat, Nat.cast_sub hj]
        norm_num)

end AhlbergHoffman.Strict.Improvement.MarkedGaugeIndependentOfLengthAux
