/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.TIntTight
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.BasicOrder
public import AhlbergHoffman.A2.PartA.RecoveringSupportAux
public import AhlbergHoffman.A2.PartA.DirAux
public import AhlbergHoffman.A2.Core.Metric

/-!
# Strict inequality for the opposite canonical cocycle

Failure of eventual strictness forces the dominated
canonical cocycle to calibrate the entire ray. Its contact directions would
then lie both above and below the horizontal axis, contradicting (C1).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F552 : Stmt.F552 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  have hneg : -J.ρl ∈ slopeSet P :=
    hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hJ.1)
  filter_upwards [ae_isMetricConfig P hP, hμ, (hC _ hneg).1.2, (hC _ hneg).2]
    with ω hω hshape hlin hbus
  have hB := hbus 0
  have hc := isCocycle_of_isBusemann hB
  have hd := isDominated_of_isBusemann hB
  obtain ⟨B₀, hB₀, hlin₀⟩ := hlin
  have hlinC : Tendsto (fun z => |C.B (-J.ρl) ω 0 z - (-J.ρl) (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0) := by
    have heq := R418.isBusemann_unique hB₀ hB
    rw [← heq]
    exact hlin₀
  intro ρ hρ g hg
  by_contra hno
  push Not at hno
  have hcal0 : ∀ n, C.B (-J.ρl) ω 0 (g n) = (passageTime ω 0 (g n) : ℝ) := by
    intro n
    obtain ⟨k, hnk, hk⟩ := hno n
    exact JumpDivergeAux.tight_of_later_zero_defect hc hd hg.1 hnk (sub_nonpos.mpr hk)
  have hcal : ∀ i j, i ≤ j → C.B (-J.ρl) ω (g i) (g j) =
      (passageTime ω (g i) (g j) : ℝ) := by
    intro i j hij
    have hT := R418.passageTime_ray_add hg.1 (Nat.zero_le i) hij
    rw [hg.1.1] at hT
    have hh := hc 0 (g i) (g j)
    rw [hcal0 i, hcal0 j] at hh
    linarith
  have hgroot : g ∈ rays ω (g 0) := by simpa only [hg.1.1] using hg.1
  have hdirNeg := (PartA.isSupporting_contactArc_of_calibratedCocycleRay μ hω hshape hc hd
    hlinC hgroot hcal).2
  obtain ⟨B, hBg, hlinG⟩ := hg.2
  have hdir := (PartA.isSupporting_contactArc_of_calibratedCocycleRay μ hω hshape
    (isCocycle_of_isBusemann hBg) (isDominated_of_isBusemann hBg) hlinG hgroot
    (fun i j hij => R418.isBusemann_calibration hBg hg.1.2 hij)).2
  obtain ⟨u, hu⟩ := (PartA.dir_nonempty_isCompact_isConnected_aux hω hg.1).1
  have hpos := ConeConfinementAux.contact_vertical_pos hJ.2.2.2.2.2.1
    (Chart.int_subset_arc μ J hρ.2) (hdir hu)
  have hnegu := R418.Allrays.neg_mem_contactArc (hdirNeg hu)
  have hnegpos := ConeConfinementAux.contact_vertical_pos hJ.2.2.2.2.2.1
    (show J.ρl ∈ J.arc μ from ⟨hJ.2.2.2.1, Or.inl rfl⟩) hnegu
  simp only [PiLp.neg_apply] at hnegpos
  linarith

end AhlbergHoffman.A2.PartF
