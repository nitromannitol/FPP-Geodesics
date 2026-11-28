/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocalAux
public import AhlbergHoffman.Strict.Improvement.Obligations.WindowInBoxAux
public import AhlbergHoffman.Strict.Improvement.Obligations.GaugeInterpolationAux

/-! # Geometry and additivity for the independence of the marked gauge -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Improvement.MarkedGaugeIndependentOfLengthAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The tube needed for the excess after the hundredth cut misses the gauge window. -/
theorem tailTube_disjoint (g : RoadGeometry f) (n : ℕ+) (c : RoadCopy Λ) (i : ℤ) (j : ℕ) :
    Disjoint (gaugeWindow g n c i)
      (CopyWindowLocal.copyTube g n c ((i : ℝ) + 100 - 1) ((i : ℝ) + j + 1)) := by
  rw [Set.disjoint_left]
  intro y hy ht
  have hw := frame_norm_le_of_abCoord g _ hy
  change ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n c i)‖ ≤ 2 * 40 at hw
  obtain ⟨t, ht, hnorm⟩ := ht
  let k : Fin 2 := if c.isB then 1 else 0
  have hd : g.frame (copyDirection g c) k = 1 := by
    dsimp [k, copyDirection]
    cases c.isB <;>
      simp [directionA, directionB, frameV, frameW, map_add, map_smul]
  have hdiff : g.frame ((1 / (n : ℝ)) • y - copyNominal g n c i) k =
      g.frame ((1 / (n : ℝ)) • y - copyNominal g n c t) k + (t - i) := by
    simp only [copyNominal, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hd]
    ring
  have h₁ := (norm_le_pi_norm (g.frame ((1 / (n : ℝ)) • y - copyNominal g n c i)) k).trans hw
  have h₂ := (norm_le_pi_norm (g.frame ((1 / (n : ℝ)) • y - copyNominal g n c t)) k).trans hnorm
  rw [Real.norm_eq_abs, abs_le] at h₁ h₂
  linarith [ht.1]

/-- Splitting a forward trip at its hundredth cut. -/
theorem copyForward_split (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ)
    (i : ℤ) (j : ℕ) (hj : 100 ≤ j) :
    copyForward π c x i j = copyForward π c x i 100 +
      copyForward π c x (i + 100) (j - 100) := by
  have he : ((i + 100 : ℤ) : ℝ) + (j - 100 : ℕ) = (i : ℝ) + j := by
    have hcast : ((j - 100 : ℕ) : ℝ) = (j : ℝ) - 100 := by
      rw [Nat.cast_sub hj]; norm_num
    push_cast
    rw [hcast]
    ring
  unfold copyForward copyCut
  rw [he]
  norm_num only [Nat.cast_ofNat, Int.cast_add, Int.cast_ofNat]
  symm
  apply GaugeInterpolationAux.forwardExcess_add
  · exact Roads.monotone_cutParameter _ (by linarith)
  · exact Roads.monotone_cutParameter _ (by
      have : (100 : ℝ) ≤ j := by exact_mod_cast hj
      linarith)

end AhlbergHoffman.Strict.Improvement.MarkedGaugeIndependentOfLengthAux
