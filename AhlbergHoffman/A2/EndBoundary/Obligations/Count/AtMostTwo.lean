/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.AtMostTwoAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.SelectedEnds
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OccupiedMeasurable
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.OccupiedZeroOne
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ArmCovariance
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ZeroAreaCorner
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ZeroAreaClasses
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.CornersCountable
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme

/-!
# Each group contains at most two distinct selected ends
Part IV, Sections 3 and 5.2 (sec:brackets groups and cones, sec:area, subsec:perimeter, subsec:class-tests: each group contains at most two distinct selected ends).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **Each group contains at most two distinct selected ends** (Part IV, Sections 3 and 5.2).
Given a selection of lines as in `exists_lineSelection`, almost surely no three pairwise distinct arms of selected
lines through occupied sites lie in one group: neither all three are directed to one corner direction `u` of the shape
(nontrivial support set at `u/μ(u)`), nor all three are Busemann-linear to one form `r` while each has an accumulation
direction that is not a corner (the groups of a nontrivial face and of a smooth singleton contact). -/
theorem ae_not_three_in_group (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ) (hqm : ∀ o k, Measurable fun ω => q ω o k)
    (hqc : ∀ ω z o k, q (latticeShift z ω) o k = q ω (o + z) k - z)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o) ∧ ∃ hq : ∀ k, grid.Adj (q ω o k) (q ω o (k + 1)), HasBlockBounds ω (q ω o) hq) :
    ∀ᵐ ω ∂P, ∀ (o : Fin 3 → ℤ × ℤ) (s : Fin 3 → ℤ), (∀ i, IsOccupied ω (o i)) →
      (∀ i, s i = 1 ∨ s i = -1) →
      (∀ i j, i ≠ j → ¬ Coalesce (fun k : ℕ => q ω (o i) (s i * k)) (fun k : ℕ => q ω (o j) (s j * k))) →
      ¬ ((∃ u : Plane, (supportSet μ ((μ.1 u)⁻¹ • u)).Nontrivial ∧
            ∀ i, dir (fun k : ℕ => q ω (o i) (s i * k)) = {u}) ∨
         ∃ r : Plane →L[ℝ] ℝ, ∀ i, BusemannLinearTo ω (fun k : ℕ => q ω (o i) (s i * k)) r ∧
            ∃ v ∈ dir (fun k : ℕ => q ω (o i) (s i * k)), ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial) := by
  classical
  have hmeasE : MeasurableSet {ω : Config | ∃ o, IsOccupied ω o} := by
    have h : {ω : Config | ∃ o, IsOccupied ω o} = ⋃ o, {ω : Config | IsOccupied ω o} := by
      ext ω
      simp
    rw [h]
    exact MeasurableSet.iUnion fun o => measurableSet_isOccupied o
  rcases measure_occupied_zero_or_one P hP with h0 | h1
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω o s ho
    exact absurd ⟨o 0, ho 0⟩ hω
  · have hE : ∀ᵐ ω ∂P, ω ∈ {ω : Config | ∃ o, IsOccupied ω o} := by
      have h2 : P {ω : Config | ∃ o, IsOccupied ω o}ᶜ = 0 := (prob_compl_eq_zero_iff hmeasE).2 h1
      exact (measure_eq_zero_iff_ae_notMem.1 h2).mono fun ω hω => by simpa using hω
    obtain ⟨H, B, hHB, hmatch⟩ := exists_selectedEndCollection P hP q hqm hqc hql
    rw [Measure.restrict_eq_self_of_ae_mem hE] at hHB
    have hcorner : ∀ᵐ ω ∂P, ∀ u ∈ {u : Plane | IsCornerDirection μ u}, ∀ c : ℤ × ℤ,
        faceSup ω (fun i : {i : ℕ // dir (H i ω 0) = {u}} => H i.1 ω) (fun i => B i.1 ω)
          (unitFace c) = 0 := by
      rw [ae_ball_iff (Prescribed.countable_setOf_isCornerDirection μ)]
      intro u hu
      exact ae_faceSup_cornerGroup_eq_zero P hP μ hμ H B hHB u hu.1
    filter_upwards [hE, hql, hmatch, hcorner, ae_faceSup_slopeClass_eq_zero P hP μ hμ H B hHB,
      hHB.2.2.1, ae_isShapeConfig P hP hμ, Prescribed.ae_rays_busemannLinear_extreme P hP μ hμ]
      with ω hωE hqω hmω hcω hsc hends hshape hlin
    intro o s hocc hs hnc
    obtain ⟨-, hmo⟩ := hmω hωE
    choose j hj using fun i => hmo (o i) (s i) (hocc i) (hs i)
    have hnc' : ∀ a b, a ≠ b → ¬ Coalesce (H (j a) ω 0) (H (j b) ω 0) := fun a b hab =>
      atMostTwoAux_not_coalesce_of_arms (hnc a b hab) (hj a) (hj b)
    have hq0 := hqω (o 0) (hocc 0)
    rintro (⟨u, hnt, hdir⟩ | ⟨r, hr⟩)
    · have hdirj : ∀ i, dir (H (j i) ω 0) = {u} := fun i =>
        ((arm_properties_latticeShift ω 0).2.2.1 _ _ (hj i)).trans (hdir i)
      have hu1 : ‖u‖ = 1 := by
        have hmem : u ∈ dir (fun k : ℕ => q ω (o 0) (s 0 * k)) := by rw [hdir 0]; rfl
        exact hmem.1
      have hu0 : u ≠ 0 := by
        rintro rfl
        simp at hu1
      have hμu : 0 < μ.1 u := AhlbergHoffman.Convex.pos_of_ne_zero μ.2 hu0
      have hcorn : IsCornerDirection μ u := by
        refine ⟨hu1, ?_, hnt⟩
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμu),
          inv_mul_cancel₀ hμu.ne']
      exact atMostTwoAux_false_of_corner μ ω hshape.1 hends hlin u hu1 (hcω u hcorn)
        (j 0) (j 1) (j 2) (hdirj 0) (hdirj 1) (hdirj 2)
        (hnc' 0 1 (by decide)) (hnc' 0 2 (by decide)) (hnc' 1 2 (by decide))
        (q ω (o 0)) hq0.2.1 hq0.2.2.1 (s 0) (hs 0) (hj 0)
    · have hrj : ∀ i, BusemannLinearTo ω (H (j i) ω 0) r := fun i =>
        ((arm_properties_latticeShift ω 0).2.2.2 _ _ r (hj i)).2 (hr i).1
      exact atMostTwoAux_false_of_linear μ ω hshape.1 hends hlin (j 0) (j 1) (j 2) r
        (hrj 0) (hrj 1) (hrj 2) (hsc (j 0))
        (hnc' 0 1 (by decide)) (hnc' 0 2 (by decide)) (hnc' 1 2 (by decide))
        (q ω (o 0)) hq0.2.1 hq0.2.2.1 (s 0) (hs 0) (hj 0)

end AhlbergHoffman.A2.EndBoundary
