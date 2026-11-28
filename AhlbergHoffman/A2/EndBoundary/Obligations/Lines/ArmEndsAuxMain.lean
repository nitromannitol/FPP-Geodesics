/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.R418.Rayb.Cocycle
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.RepresentedArmAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.ArmEndsAux

/-!
# Assembly of the measurable covariant arm ends

Proof of `exists_measurable_armEnds` (Part IV, Section 2.1): the
representative `H o s ω y k` is the eventual value of the selected geodesic vertex from `y` to the
arm `q ω o (s j)` (`armEndsAuxVert`), and the Busemann function `B o s ω x y` is the limit of
`T(x, q_j) - T(y, q_j)` along the arm.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- For a metric configuration and a line with block bounds, the represented end of the arm is the
eventual value of the selected geodesic vertices to the arm. -/
theorem armEndsAux_pointwise (ω : Config) (hω : IsMetricConfig ω) (q : ℤ → ℤ × ℤ)
    (hinj : Function.Injective q) (hbi : IsBigeodesic ω q)
    (hq : ∀ k, grid.Adj (q k) (q (k + 1))) (hbb : HasBlockBounds ω q hq) (s : ℤ)
    (hs : s = 1 ∨ s = -1) :
    ∃ H : ℤ × ℤ → ℕ → ℤ × ℤ, IsRepresentedEnd ω H ∧ H (q 0) = (fun k : ℕ => q (s * k)) ∧
      ∀ y k, Tendsto (fun j : ℕ => armEndsAuxVert ω (q (s * (j : ℤ))) y k) atTop
        (𝓝 (H y k)) := by
  choose m p hp hdata using representedArm_exists_data ω hω q hinj hbi hq hbb s hs
  refine ⟨fun y => representedArmRep q s (p y), ⟨fun y => ?_, fun y y' => ?_⟩, ?_, fun y k => ?_⟩
  · exact representedArmRep_mem_rays q s (p y) (hdata y)
  · exact representedArmRep_coalesce q s (p y) (p y')
  · exact representedArmRep_base hω (representedArm_arm_mem_rays hbi hs) (p (q 0)) (hp (q 0))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (m y + k + 1)] with j hj
    obtain ⟨p₂, hl, hv, hg⟩ := hdata y j (by omega)
    rw [armEndsAux_vert_eq_getVert hω ((p y).append p₂) hg k]
    exact representedArmRep_eq_append q s (p y) p₂ hv (n := j - m y) (by omega)

/-- **Measurable covariant representatives of both ends of every selected line**
(assembled form of `exists_measurable_armEnds`). -/
theorem armEndsAux_exists (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ) (hqm : ∀ o k, Measurable fun ω => q ω o k)
    (hqc : ∀ ω z o k, q (latticeShift z ω) o k = q ω (o + z) k - z)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o) ∧ ∃ hq : ∀ k, grid.Adj (q ω o k) (q ω o (k + 1)),
        HasBlockBounds ω (q ω o) hq) :
    ∃ (H : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
      (B : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ),
      (∀ o s y k, Measurable fun ω => H o s ω y k) ∧ (∀ o s x y, Measurable fun ω => B o s ω x y) ∧
      (∀ᵐ ω ∂P, ∀ (o : ℤ × ℤ) (s : ℤ), IsOccupied ω o → (s = 1 ∨ s = -1) →
        IsRepresentedEnd ω (H o s ω) ∧ IsBusemann ω (H o s ω 0) (B o s ω) ∧
        IsBusemann ω (fun k : ℕ => q ω o (s * k)) (B o s ω) ∧
        Coalesce (H o s ω 0) (fun k : ℕ => q ω o (s * k))) ∧
      ∀ᵐ ω ∂P, ∀ (z o : ℤ × ℤ) (s : ℤ), IsOccupied ω (o + z) → (s = 1 ∨ s = -1) →
        (∀ x k, H o s (latticeShift z ω) x k = H (o + z) s ω (x + z) k - z) ∧
        ∀ x y, B o s (latticeShift z ω) x y = B (o + z) s ω (x + z) (y + z) := by
  refine ⟨fun o s ω y k => limUnder atTop
      (fun j : ℕ => armEndsAuxVert ω (q ω o (s * (j : ℤ))) y k),
    fun o s ω x y => limUnder atTop
      (fun j : ℕ => (passageTime ω x (q ω o (s * (j : ℤ))) : ℝ) -
        (passageTime ω y (q ω o (s * (j : ℤ))) : ℝ)), ?_, ?_, ?_, ?_⟩
  · intro o s y k
    exact (StronglyMeasurable.limUnder (ι := ℕ) (l := atTop) fun j =>
      (armEndsAux_measurable_vert (hqm o (s * (j : ℤ))) y k).stronglyMeasurable).measurable
  · intro o s x y
    exact (StronglyMeasurable.limUnder (ι := ℕ) (l := atTop) fun j =>
      ((armEndsAux_measurable_passageTime (hqm o (s * (j : ℤ))) x).sub
        (armEndsAux_measurable_passageTime (hqm o (s * (j : ℤ))) y)).stronglyMeasurable).measurable
  · filter_upwards [ae_isMetricConfig P hP, hql] with ω hω hl
    intro o s hocc hs
    obtain ⟨-, hinj, hbi, hq, hbb⟩ := hl o hocc
    obtain ⟨H', hrep, hbase, htend⟩ := armEndsAux_pointwise ω hω (q ω o) hinj hbi hq hbb s hs
    have hHeq : (fun y k => limUnder atTop
        (fun j : ℕ => armEndsAuxVert ω (q ω o (s * (j : ℤ))) y k)) = H' :=
      funext fun y => funext fun k => (htend y k).limUnder_eq
    obtain ⟨B0, hB0⟩ := R418.exists_isBusemann ω (representedArm_arm_mem_rays hbi hs).2
    have hBarm : IsBusemann ω (fun k : ℕ => q ω o (s * k))
        (fun x y => limUnder atTop (fun j : ℕ => (passageTime ω x (q ω o (s * (j : ℤ))) : ℝ) -
          (passageTime ω y (q ω o (s * (j : ℤ))) : ℝ))) := by
      intro x y
      have h := hB0 x y
      rw [← (hB0 x y).limUnder_eq] at h
      exact h
    have hc : Coalesce (fun k : ℕ => q ω o (s * k)) (H' 0) := by
      have h := hrep.coalesce (q ω o 0) 0
      rw [hbase] at h
      exact h
    have key : ∀ Hf : ℤ × ℤ → ℕ → ℤ × ℤ, Hf = H' →
        IsRepresentedEnd ω Hf ∧
        IsBusemann ω (Hf 0) (fun x y => limUnder atTop
          (fun j : ℕ => (passageTime ω x (q ω o (s * (j : ℤ))) : ℝ) -
            (passageTime ω y (q ω o (s * (j : ℤ))) : ℝ))) ∧
        IsBusemann ω (fun k : ℕ => q ω o (s * k)) (fun x y => limUnder atTop
          (fun j : ℕ => (passageTime ω x (q ω o (s * (j : ℤ))) : ℝ) -
            (passageTime ω y (q ω o (s * (j : ℤ))) : ℝ))) ∧
        Coalesce (Hf 0) (fun k : ℕ => q ω o (s * k)) := by
      rintro Hf rfl
      refine ⟨hrep, R418.IsBusemann.of_coalesce hBarm hc, hBarm, ?_⟩
      obtain ⟨i, j, h⟩ := hc
      exact ⟨j, i, fun k => (h k).symm⟩
    exact key _ hHeq
  · filter_upwards [ae_isMetricConfig P hP, hql] with ω hω hl
    intro z o s hocc hs
    obtain ⟨-, hinj, hbi, hq, hbb⟩ := hl (o + z) hocc
    obtain ⟨H', hrep, hbase, htend⟩ :=
      armEndsAux_pointwise ω hω (q ω (o + z)) hinj hbi hq hbb s hs
    refine ⟨fun x k => ?_, fun x y => ?_⟩
    · have e : (fun j : ℕ => armEndsAuxVert (latticeShift z ω)
          (q (latticeShift z ω) o (s * (j : ℤ))) x k) =
          fun j : ℕ => armEndsAuxVert ω (q ω (o + z) (s * (j : ℤ))) (x + z) k - z := by
        funext j
        rw [hqc, armEndsAux_vert_latticeShift, sub_add_cancel]
      show limUnder atTop (fun j : ℕ => armEndsAuxVert (latticeShift z ω)
          (q (latticeShift z ω) o (s * (j : ℤ))) x k) =
        limUnder atTop (fun j : ℕ => armEndsAuxVert ω (q ω (o + z) (s * (j : ℤ))) (x + z) k) - z
      rw [e, (htend (x + z) k).limUnder_eq, ((htend (x + z) k).sub_const z).limUnder_eq]
    · have e : (fun j : ℕ => (passageTime (latticeShift z ω) x
            (q (latticeShift z ω) o (s * (j : ℤ))) : ℝ) -
          (passageTime (latticeShift z ω) y (q (latticeShift z ω) o (s * (j : ℤ))) : ℝ)) =
          fun j : ℕ => (passageTime ω (x + z) (q ω (o + z) (s * (j : ℤ))) : ℝ) -
            (passageTime ω (y + z) (q ω (o + z) (s * (j : ℤ))) : ℝ) := by
        funext j
        rw [hqc, passageTime_latticeShift, passageTime_latticeShift, sub_add_cancel]
      show limUnder atTop (fun j : ℕ => (passageTime (latticeShift z ω) x
            (q (latticeShift z ω) o (s * (j : ℤ))) : ℝ) -
          (passageTime (latticeShift z ω) y (q (latticeShift z ω) o (s * (j : ℤ))) : ℝ)) =
        limUnder atTop (fun j : ℕ => (passageTime ω (x + z) (q ω (o + z) (s * (j : ℤ))) : ℝ) -
            (passageTime ω (y + z) (q ω (o + z) (s * (j : ℤ))) : ℝ))
      rw [e]

end AhlbergHoffman.A2.EndBoundary
