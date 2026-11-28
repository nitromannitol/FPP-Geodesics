/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.ContactAuxDefect

/-!
# Zero defect on infinite ancestry

The nonnegative defect is defined by the passage time to the successor; on a geodesic graph this is
the edge weight. Marked mass transport and the finite-measure form of the zero-average criterion
give zero defect at every infinite-ancestry vertex simultaneously.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- The nonnegative part of the passage-time defect at the origin. It equals the edge defect on
the event where the graph is geodesic and the cocycle is dominated. -/
noncomputable def contactDefect {Ω : Type*} (π : Ω → Config)
    (d : Ω → ℤ × ℤ → ℤ × ℤ) (b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ) (w : Ω) : ℝ :=
  max 0 ((passageTime (π w) 0 (d w 0) : ℝ) - b w 0 (d w 0))

theorem measurable_contactDefect {Ω : Type*} [MeasurableSpace Ω] {π : Ω → Config}
    (hπ : Measurable π) {d : Ω → ℤ × ℤ → ℤ × ℤ}
    (hd : Measurable fun w => d w 0) {b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hb : ∀ y, Measurable fun w => b w 0 y) : Measurable (contactDefect π d b) := by
  have hT : Measurable fun p : Config × (ℤ × ℤ) => (passageTime p.1 0 p.2 : ℝ) :=
    measurable_from_prod_countable_left fun y => Shape.measurable_passageTime_real 0 y
  have hB : Measurable fun p : Ω × (ℤ × ℤ) => b p.1 0 p.2 :=
    measurable_from_prod_countable_left hb
  exact measurable_const.max ((hT.comp (hπ.prodMk hd)).sub
    (hB.comp (measurable_id.prodMk hd)))

theorem sum_contactDefect {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π) {d : Ω → ℤ × ℤ → ℤ × ℤ}
    {b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ} (hb : R418.IsDominatedCocycle Q τ π b)
    {w : Ω} (hcov : ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : arrowPath (d w) 0 ∈ rays (π w) 0) (hadd : IsCocycle (b w))
    (hdom : IsDominated (π w) (b w)) (n : ℕ) :
    ∑ j ∈ Finset.range n, contactDefect π d b ((contactSuccessor τ d)^[j] w) =
      (passageTime (π w) 0 (arrowPath (d w) 0 n) : ℝ) - b w 0 (arrowPath (d w) 0 n) := by
  let g := arrowPath (d w) 0
  have hterm (j : ℕ) : contactDefect π d b ((contactSuccessor τ d)^[j] w) =
      (passageTime (π w) (g j) (g (j + 1)) : ℝ) - b w (g j) (g (j + 1)) := by
    rw [iterate_contactSuccessor hE hcov]
    dsimp only [contactDefect]
    rw [hcov, zero_add, hE.passageTime_factor_act, hb.covariant,
      zero_add, add_comm (d w _)]
    simp only [g, arrowPath_succ]
    exact max_eq_right (sub_nonneg.mpr ((le_abs_self _).trans (hdom _ _)))
  have hb0 : b w 0 0 = 0 := by
    have h := hadd 0 0 0
    linarith only [h]
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, arrowPath_zero,
      Shape.passageTime_self, NNReal.coe_zero, hb0, sub_self]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, hterm]
      have hT : (passageTime (π w) 0 (g (n + 1)) : ℝ) =
          passageTime (π w) 0 (g n) + passageTime (π w) (g n) (g (n + 1)) := by
        simpa only [arrowPath_zero] using
          (R418.passageTime_ray_add hgeo (Nat.zero_le n) (Nat.le_succ n))
      change _ = (passageTime (π w) 0 (g (n + 1)) : ℝ) - b w 0 (g (n + 1))
      rw [hT, hadd 0 (g n) (g (n + 1))]
      ring

/-- Under the contact-direction and uniform-asymptote hypotheses, every infinite-ancestry arrow
has zero passage-time defect, simultaneously over all lattice roots. -/
theorem ae_zero_defect_on_infinite_ancestry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π)
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    {s : Plane →L[ℝ] ℝ} (hdir : ∀ᵐ w ∂Q, ∀ x,
      dir (arrowPath (d w) x) ⊆ contactArc μ s)
    {b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ} (hb : R418.IsDominatedCocycle Q τ π b)
    (hlin : ∀ᵐ w ∂Q, R418.AsympLinearTo (b w 0) s) :
    ∀ᵐ w ∂Q, ∀ x, (ancestors (arrowPath (d w)) x).Infinite →
      b w x (x + d w x) = (passageTime (π w) x (x + d w x) : ℝ) := by
  have : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  let A : Set Ω := {w | (ancestors (arrowPath (d w)) 0).Infinite}
  have hA : MeasurableSet A := by
    simpa only [A, ancestors_arrowPath_eq_anc, R418.Back.infAnc,
      Set.mem_ofPred_eq, Pi.add_apply] using
      R418.Back.measurableSet_mem_infAnc (fun x => measurable_const.add (hd x)) 0
  have havg : ∀ᵐ w ∂Q, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ j ∈ Finset.range n, contactDefect π d b ((contactSuccessor τ d)^[j] w))
      atTop (𝓝 0) := by
    filter_upwards [hE.ae_factor (ae_isMetricConfig P hP), hE.ae_factor hμ, hcov,
      hgeo, hdir, hb.ae_additive, hb.ae_abs_le, hlin] with w hw hsh hc hg hdi hadd hdom hli
    simpa only [sum_contactDefect hE hb hc (hg 0) hadd hdom] using
      tendsto_ray_defect_div μ hw hsh hli (hg 0) (hdi 0)
  have hzero : ∀ᵐ w ∂Q.restrict A, contactDefect π d b w = 0 :=
    ae_eq_zero_of_tendsto_average_finite
      (measurePreserving_contactSuccessor hE hd hcov hgeo)
      (measurable_contactDefect hE.measurable_factor (hd 0) (hb.measurable 0))
      (fun _ => le_max_left _ _) (ae_restrict_of_ae havg)
  have hzero0 : ∀ᵐ w ∂Q, (ancestors (arrowPath (d w)) 0).Infinite →
      b w 0 (d w 0) = (passageTime (π w) 0 (d w 0) : ℝ) := by
    filter_upwards [(ae_restrict_iff' hA).mp hzero, hb.ae_abs_le] with w hw hdom hI
    have hn : 0 ≤ (passageTime (π w) 0 (d w 0) : ℝ) - b w 0 (d w 0) :=
      sub_nonneg.mpr ((le_abs_self _).trans (hdom _ _))
    have h := hw hI
    rw [contactDefect, max_eq_right hn] at h
    exact (sub_eq_zero.mp h).symm
  have hzeros : ∀ᵐ w ∂Q, ∀ x, (ancestors (arrowPath (d (τ x w))) 0).Infinite →
      b (τ x w) 0 (d (τ x w) 0) =
        (passageTime (π (τ x w)) 0 (d (τ x w) 0) : ℝ) := hE.ae_forall_act hzero0
  filter_upwards [hzeros, hcov] with w hw hc x hI
  have hsc : ∀ u, u + d (τ x w) u = (u + x + d w (u + x)) - x := by
    intro u
    rw [hc]
    abel
  have hIx : (ancestors (arrowPath (d (τ x w))) 0).Infinite := by
    simp only [ancestors_arrowPath_eq_anc]
    apply (R418.Back.mem_infAnc_shift (f := fun u => u + d w u) (z := x) hsc 0).mpr
    simpa only [zero_add, R418.Back.infAnc, Set.mem_ofPred_eq,
      ancestors_arrowPath_eq_anc] using hI
  have h := hw x hIx
  rw [hc, zero_add, hb.covariant, hE.passageTime_factor_act, zero_add,
    add_comm (d w x) x] at h
  exact h

end AhlbergHoffman.A2.PartA
