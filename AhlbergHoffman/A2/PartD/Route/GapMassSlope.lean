/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import AhlbergHoffman.A2.PartB.GapSetAux.SlopeSector
public import AhlbergHoffman.A2.PartC.MidpointAux.AngleOrder

/-!
# The slopes `-a, a, b` of a gap are in counterclockwise order

For a component `J = (a, b)` of `𝒮 \ D` the quarter turn of `a` lies in `D`, so `b` is at most a
quarter turn after `a`; hence `SlopeCCW (-a) a b`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartD

private theorem gapMassSlope_argCCW_rot (z : ℂ) (hz : z ≠ 0) : ArgCCW z (Complex.I * z) (-z) := by
  have h1 : ArgCCW (1 : ℂ) Complex.I (-1) := by
    refine ⟨one_ne_zero, Complex.I_ne_zero, neg_ne_zero.2 one_ne_zero, Or.inl ⟨?_, ?_⟩⟩
    · rw [Complex.arg_one, Complex.arg_I]; positivity
    · rw [Complex.arg_I, Complex.arg_neg_one]
      linarith [Real.pi_pos]
  have := (PartC.argCCW_mul_left (k := z) hz one_ne_zero Complex.I_ne_zero
    (neg_ne_zero.2 one_ne_zero)).2 h1
  simpa [mul_comm] using this

private theorem gapMassSlope_rot3 {a r1 r2 r3 : Plane →L[ℝ] ℝ} (h1 : ∀ x, r1 x = a (planeRot x))
    (h2 : ∀ x, r2 x = r1 (planeRot x)) (h3 : ∀ x, r3 x = r2 (planeRot x)) :
    PartA.slopeNormal r3 = Complex.I * PartA.slopeNormal a := by
  have e1 : planeRot (planeRot (planeRot (toPlane (1, 0)))) = -toPlane (0, 1) := by
    ext i; fin_cases i <;> simp [planeRot, toPlane]
  have e2 : planeRot (planeRot (planeRot (toPlane (0, 1)))) = toPlane (1, 0) := by
    ext i; fin_cases i <;> simp [planeRot, toPlane]
  apply Complex.ext
  · simp [PartA.slopeNormal, h3, h2, h1, e1]
  · simp [PartA.slopeNormal, h3, h2, h1, e2]

/-- For a component `J = (a, b)` of `𝒮 \ D`, the slopes `-a, a, b` are in counterclockwise order. -/
theorem slopeCCW_neg_of_isGap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) : SlopeCCW (-a) a b := by
  obtain ⟨μ, hμ, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hsupp : ∀ r ∈ slopeSet P, IsSupporting μ r := fun r hr => by
    obtain ⟨G, hG⟩ := hr
    exact PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have ha := hab.1
  have hb := hab.2.1
  obtain ⟨r1, hr1, h1⟩ := PartA.exists_mem_slopeSet_planeRot P hP ha
  obtain ⟨r2, hr2, h2⟩ := PartA.exists_mem_slopeSet_planeRot P hP hr1
  obtain ⟨r3, hr3, h3⟩ := PartA.exists_mem_slopeSet_planeRot P hP hr2
  have hn := gapMassSlope_rot3 h1 h2 h3
  have hz : PartA.slopeNormal a ≠ 0 := PartA.slopeNormal_ne_zero_of_supporting (hsupp a ha)
  have har3 : a ≠ r3 := by
    intro he
    rw [← he] at hn
    have : (1 - Complex.I) * PartA.slopeNormal a = 0 := by linear_combination hn
    rcases mul_eq_zero.1 this with h | h
    · exact (sub_ne_zero.2 (fun h' : (1 : ℂ) = Complex.I => by
        have := congrArg Complex.re h'; simp at this)) h
    · exact hz h
  have hu : SlopeCCW a r3 (-a) := by
    have := gapMassSlope_argCCW_rot _ hz
    unfold SlopeCCW
    have e : (⟨a (toPlane (1, 0)), a (toPlane (0, 1))⟩ : ℂ) = PartA.slopeNormal a := rfl
    have e' : (⟨r3 (toPlane (1, 0)), r3 (toPlane (0, 1))⟩ : ℂ) = PartA.slopeNormal r3 := rfl
    have e'' : (⟨(-a) (toPlane (1, 0)), (-a) (toPlane (0, 1))⟩ : ℂ) = -PartA.slopeNormal a := by
      apply Complex.ext <;> simp [PartA.slopeNormal]
    rw [e, e', e'', hn]
    exact this
  rcases PartB.gap_endpoint_before_reference hab hr3 (hsupp a ha) (hsupp b hb) (hsupp r3 hr3)
      har3 with rfl | h
  · exact (hu.rotate.rotate : _)
  · exact (PartA.argCCW_trans h hu).rotate.rotate

end AhlbergHoffman.A2.PartD
