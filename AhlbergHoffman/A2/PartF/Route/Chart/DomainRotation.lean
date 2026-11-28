/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux
public import AhlbergHoffman.A2.PartA.CyclicOrderAuxAngles
public import AhlbergHoffman.A2.PartA.GapCountAux
public import AhlbergHoffman.A2.PartA.LabelAuxOrder

/-!
# Quarter turns of slopes and chart arcs

Deterministic transport of the supporting circle, its circular order and
contact directions, for the choice of the quarter turn.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF.ChartAux

noncomputable def rotateSlope (ρ : Slope) : Slope := ρ.comp rotCLM

noncomputable def rotateChart (J : Chart) : Chart := ⟨rotateSlope J.ρl, rotateSlope J.ρr⟩

theorem rotateSlope_apply (ρ : Slope) (x : Plane) : rotateSlope ρ x = ρ (planeRot x) := rfl

theorem rotateSlope_injective : Function.Injective rotateSlope := by
  intro ρ σ he
  ext x
  have h := congrArg (fun r : Slope => r (rotInvL x)) he
  simpa only [rotateSlope_apply, planeRot_rotInvL] using h

theorem supporting_rotateSlope_iff {μ : PlaneNorm}
    (hrot : ∀ x, μ.1 (planeRot x) = μ.1 x) (ρ : Slope) :
    IsSupporting μ (rotateSlope ρ) ↔ IsSupporting μ ρ := by
  have hinv (x : Plane) : μ.1 (rotInvL x) = μ.1 x := by
    rw [← hrot (rotInvL x), planeRot_rotInvL]
  constructor
  · rintro ⟨p, hp, hrp, hle⟩
    refine ⟨planeRot p, (hrot p).trans hp, hrp, fun q hq => ?_⟩
    have h := hle (rotInvL q) (by rw [hinv]; exact hq)
    simpa only [rotateSlope_apply, planeRot_rotInvL] using h
  · rintro ⟨p, hp, hrp, hle⟩
    refine ⟨rotInvL p, (hinv p).trans hp, ?_, fun q hq => ?_⟩
    · simpa only [rotateSlope_apply, planeRot_rotInvL] using hrp
    · exact hle (planeRot q) (by rw [hrot]; exact hq)

theorem slopeNormal_rotateSlope (ρ : Slope) :
    PartA.slopeComplex (rotateSlope ρ) = PartA.slopeComplex ρ * (-Complex.I) := by
  have h0 : planeRot (toPlane (1, 0)) = toPlane (0, 1) := by
    ext i
    fin_cases i <;> norm_num [planeRot, toPlane]
  have h1 : planeRot (toPlane (0, 1)) = -toPlane (1, 0) := by
    ext i
    fin_cases i <;> norm_num [planeRot, toPlane]
  apply Complex.ext <;> simp [PartA.slopeComplex, rotateSlope_apply, h0, h1]

theorem slopeCCW_rotateSlope_iff (a b c : Slope) :
    SlopeCCW (rotateSlope a) (rotateSlope b) (rotateSlope c) ↔ SlopeCCW a b c := by
  change ArgCCW (PartA.slopeComplex (rotateSlope a))
    (PartA.slopeComplex (rotateSlope b)) (PartA.slopeComplex (rotateSlope c)) ↔
      ArgCCW (PartA.slopeComplex a) (PartA.slopeComplex b) (PartA.slopeComplex c)
  rw [slopeNormal_rotateSlope, slopeNormal_rotateSlope, slopeNormal_rotateSlope]
  by_cases ha : PartA.slopeComplex a = 0
  · simp [ha, ArgCCW]
  by_cases hb : PartA.slopeComplex b = 0
  · simp [hb, ArgCCW]
  by_cases hc : PartA.slopeComplex c = 0
  · simp [hc, ArgCCW]
  exact PartA.argCCW_mul_right_iff ha hb hc (neg_ne_zero.mpr Complex.I_ne_zero)

theorem mem_rotateChart_int_iff {μ : PlaneNorm}
    (hrot : ∀ x, μ.1 (planeRot x) = μ.1 x) (J : Chart) (ρ : Slope) :
    rotateSlope ρ ∈ (rotateChart J).int μ ↔ ρ ∈ J.int μ := by
  simp only [Chart.int, mem_ofPred_eq, rotateChart,
    supporting_rotateSlope_iff hrot, slopeCCW_rotateSlope_iff]

theorem mem_rotateChart_arc_iff {μ : PlaneNorm}
    (hrot : ∀ x, μ.1 (planeRot x) = μ.1 x) (J : Chart) (ρ : Slope) :
    rotateSlope ρ ∈ (rotateChart J).arc μ ↔ ρ ∈ J.arc μ := by
  simp only [Chart.arc, mem_ofPred_eq, rotateChart,
    supporting_rotateSlope_iff hrot, rotateSlope_injective.eq_iff,
    slopeCCW_rotateSlope_iff]

theorem contactArc_rotateSlope_iff {μ : PlaneNorm}
    (hrot : ∀ x, μ.1 (planeRot x) = μ.1 x) (ρ : Slope) (d : Plane) :
    d ∈ contactArc μ (rotateSlope ρ) ↔ planeRot d ∈ contactArc μ ρ := by
  simp only [contactArc, mem_ofPred_eq, PartA.norm_planeRot, hrot, rotateSlope_apply]

theorem angle_planeRot (d c : Plane) :
    InnerProductGeometry.angle (planeRot d) (planeRot c) = InnerProductGeometry.angle d c := by
  unfold InnerProductGeometry.angle
  rw [PartA.norm_planeRot, PartA.norm_planeRot]
  congr 2
  rw [Convex.inner_eq, Convex.inner_eq]
  change (-d 1) * (-c 1) + d 0 * c 0 = d 0 * c 0 + d 1 * c 1
  ring

theorem rotateSlope_four (ρ : Slope) : rotateSlope (rotateSlope (rotateSlope (rotateSlope ρ))) = ρ := by
  ext x
  simp only [rotateSlope_apply, PartA.planeRot_planeRot, neg_neg]

theorem rotateSlope_surjective : Function.Surjective rotateSlope := fun ρ =>
  ⟨rotateSlope (rotateSlope (rotateSlope ρ)), rotateSlope_four ρ⟩

theorem narrow_rotateChart {μ : PlaneNorm}
    (hrot : ∀ x, μ.1 (planeRot x) = μ.1 x) {J : Chart} {c : Plane} {w : ℝ}
    (h : ∀ ρ ∈ J.arc μ, ∀ d ∈ contactArc μ ρ, InnerProductGeometry.angle d c < w / 2) :
    ∀ ρ ∈ (rotateChart J).arc μ, ∀ d ∈ contactArc μ ρ,
      InnerProductGeometry.angle d (rotInvL c) < w / 2 := by
  intro σ hσ d hd
  obtain ⟨ρ, rfl⟩ := rotateSlope_surjective σ
  have hdc := h ρ ((mem_rotateChart_arc_iff hrot J ρ).mp hσ) (planeRot d)
    ((contactArc_rotateSlope_iff hrot ρ d).mp hd)
  rw [← planeRot_rotInvL c, angle_planeRot] at hdc
  exact hdc

end AhlbergHoffman.A2.PartF.ChartAux
