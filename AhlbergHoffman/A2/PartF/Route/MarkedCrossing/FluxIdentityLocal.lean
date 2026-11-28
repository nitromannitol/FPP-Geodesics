/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentitySlice
public import AhlbergHoffman.A2.PartB.CornerFlux.Current
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Signed local vertical flux

Helpers for the marked flux identity. Pair outgoing and incoming crossings and
integrate over the level. The result is the sum of the two horizontal profile increments.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCrossingAux

/-- Difference of the outgoing vertical step and the paired incoming vertical step. -/
noncomputable def localVerticalDifference (f : Vertex → ℝ) (i : Fin 4) (s : ℝ) : ℝ := by
  classical
  exact if IsOutgoing f s 0 i then (verticalStep i : ℝ) - (verticalStep (partner (bits f s 0) i) : ℝ) else 0

/-- The signed sum reduces to the horizontal boundary crossings. -/
theorem sum_localVerticalDifference (f : Vertex → ℝ) (s : ℝ) (hreg : ∀ x, f x ≠ s) :
    (∑ i : Fin 4, localVerticalDifference f i s) =
      -(Ioo (f (corner 0 1)) (f (corner 0 0))).indicator (fun _ => (1 : ℝ)) s +
      (Ioo (f (corner 0 0)) (f (corner 0 1))).indicator (fun _ => (1 : ℝ)) s +
      (Ioo (f (corner 0 3)) (f (corner 0 2))).indicator (fun _ => (1 : ℝ)) s -
      (Ioo (f (corner 0 2)) (f (corner 0 3))).indicator (fun _ => (1 : ℝ)) s := by
  classical
  have h := congrArg (fun z : ℤ => (z : ℝ)) (sum_vertical_pairing (bits f s 0))
  simp only [Int.cast_sum, Int.cast_sub, apply_ite, Int.cast_zero] at h
  simp_rw [← outgoing_iff_bits hreg, ← incoming_iff_bits hreg] at h
  change (∑ i, localVerticalDifference f i s) = _ at h
  rw [h, Fin.sum_univ_four]
  simp [verticalStep, step, IsOutgoing, IsIncoming, indicator, and_comm]

  split_ifs <;> ring

/-- Integrating the signed local flux gives the two horizontal profile increments. -/
theorem integral_sum_localVerticalDifference (f : Vertex → ℝ) :
    Integrable (fun s => ∑ i : Fin 4, localVerticalDifference f i s) volume ∧
      (∫ s, ∑ i : Fin 4, localVerticalDifference f i s) =
        f (corner 0 1) - f (corner 0 0) + f (corner 0 2) - f (corner 0 3) := by
  classical
  have hI (a b : ℝ) : Integrable ((Ioo a b).indicator (fun _ => (1 : ℝ))) volume := by
    exact (integrable_indicator_iff measurableSet_Ioo).mpr (integrable_const _)
  have hi := (((hI (f (corner 0 1)) (f (corner 0 0))).neg.add
    (hI (f (corner 0 0)) (f (corner 0 1)))).add
    (hI (f (corner 0 3)) (f (corner 0 2)))).sub
    (hI (f (corner 0 2)) (f (corner 0 3)))
  have hreg : ∀ᵐ s : ℝ, ∀ x, f x ≠ s := by
    have hh : ∀ᵐ s : ℝ, s ∉ range f := by
      apply ae_iff.mpr
      simpa only [not_not, ofPred_mem_eq] using (Set.countable_range f).measure_zero volume
    filter_upwards [hh] with s hs x hx
    exact hs ⟨x, hx⟩
  have he := hreg.mono (fun s hs => sum_localVerticalDifference f s hs)
  refine ⟨hi.congr (he.mono fun s hs => hs.symm), ?_⟩
  rw [integral_congr_ae he]
  rw [integral_sub (f := fun s =>
      -(Ioo (f (corner 0 1)) (f (corner 0 0))).indicator (fun _ => (1 : ℝ)) s +
      (Ioo (f (corner 0 0)) (f (corner 0 1))).indicator (fun _ => (1 : ℝ)) s +
      (Ioo (f (corner 0 3)) (f (corner 0 2))).indicator (fun _ => (1 : ℝ)) s)
      (((hI _ _).neg.add (hI _ _)).add (hI _ _)) (hI _ _),
    integral_add (f := fun s =>
      -(Ioo (f (corner 0 1)) (f (corner 0 0))).indicator (fun _ => (1 : ℝ)) s +
      (Ioo (f (corner 0 0)) (f (corner 0 1))).indicator (fun _ => (1 : ℝ)) s)
      ((hI _ _).neg.add (hI _ _)) (hI _ _),
    integral_add (f := fun s =>
      -(Ioo (f (corner 0 1)) (f (corner 0 0))).indicator (fun _ => (1 : ℝ)) s)
      (hI _ _).neg (hI _ _), integral_neg]
  simp only [integral_indicator_const _ measurableSet_Ioo, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal', smul_eq_mul, mul_one]
  simp only [max_def]
  split_ifs <;> linarith

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
