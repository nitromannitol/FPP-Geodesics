/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.ContactAuxZero
public import AhlbergHoffman.A2.PartA.ContactAuxTight
public import AhlbergHoffman.A2.PartA.ContactAuxGeometry
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily

/-!
# Finite ancestry for a graph directed in a canonical family's contact arc

This proves the reference-successor, zero-defect and tight-edge-contradiction steps of the contact sector lemma.
The reference family is an actual canonical family. Its existence (every endpoint of `I_p` is the slope
of an environmental coalescing family) is used only in the main proof, after the
supporting functional is selected geometrically.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem isTightSuccessor_of_arrowPath_passageTime_eq {ω : Config}
    {d : ℤ × ℤ → ℤ × ℤ} {x : ℤ × ℤ} (hg : arrowPath d x ∈ rays ω x)
    {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : B x (x + d x) = (passageTime ω x (x + d x) : ℝ)) :
    IsTightSuccessor ω B x (x + d x) := by
  obtain ⟨hadj, hmin⟩ := hg.2
  have he : grid.Adj x (x + d x) := by
    simpa only [arrowPath_succ, arrowPath_zero] using hadj 0
  refine ⟨he, hB.trans ?_⟩
  have h : (walkCost ω (raySegment (arrowPath d x) hadj 0 1) : ℝ) =
      (passageTime ω x (x + d x) : ℝ) := by
    have h' := hmin 0 1
    change walkCost ω (raySegment (arrowPath d x) hadj 0 1) =
      passageTime ω (arrowPath d x 0) (arrowPath d x (0 + 1)) at h'
    simpa only [arrowPath_succ, arrowPath_zero] using congrArg NNReal.toReal h'
  rw [R418.Exist.walkCost_raySegment] at h
  simpa only [Finset.sum_range_one, zero_add, arrowPath_succ, arrowPath_zero] using h.symm

/-- A canonical family on the environment lifts to a covariant coalescing family on any stationary
extension, with the same slope and finite ancestor sets. -/
theorem exists_canonical_family_lift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {s : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G s) :
    ∃ A : Ω → ℤ × ℤ → ℕ → ℤ × ℤ,
      R418.IsCoalescingRayFamily Q τ π A ∧
      (∀ᵐ w ∂Q, BusemannLinearTo (π w) (A w 0) s) ∧
      ∀ᵐ w ∂Q, ∀ y, (ancestors (A w) y).Finite := by
  let H : Ω → ℤ × ℤ → ℕ → ℤ × ℤ := fun w => G (π w)
  have hm : ∀ x k, Measurable fun w => H w x k := fun x k =>
    ((measurable_pi_iff.mp (measurable_pi_iff.mp hG.1.1 x)) k).comp hE.measurable_factor
  have hc : ∀ z, ∀ᵐ w ∂Q, ∀ x k, H (τ z w) x k = H w (x + z) k - z := by
    intro z
    filter_upwards [hE.ae_factor hG.1.2.2.1] with w hw x k
    dsimp only [H]
    rw [hE.factor_act, R418.envAct, ← latticeShift_eq_shift]
    exact congrFun (hw x z) k
  obtain ⟨A, hAm, hAc, hAe⟩ := hE.exists_covariant_family
    (fun x k => (hm x k).aemeasurable) hc
  refine ⟨A, ⟨⟨hAm, hAc, ?_⟩, ?_⟩, ?_, ?_⟩
  · filter_upwards [hAe, hE.ae_factor hG.1.2.1] with w he hw
    rwa [he]
  · filter_upwards [hAe, hE.ae_factor hG.1.2.2.2] with w he hw
    rwa [he]
  · filter_upwards [hAe, hE.ae_factor hG.2] with w he hw
    rwa [he]
  · filter_upwards [hAe, hE.ae_factor (ae_finite_ancestors P hP hG.1)] with w he hw
    rwa [he]

/-- The graph has finite ancestry when its directions lie in a canonical family's contact arc.
No coalescence premise is made about the tested graph. -/
theorem ae_finite_ancestors_of_canonical_contactArc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {Q : Measure Ω}
    {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π)
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    {s : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G s)
    (hdir : ∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ s) :
    ∀ᵐ w ∂Q, ∀ y, (ancestors (arrowPath (d w)) y).Finite := by
  obtain ⟨A, hA, hAs, hAfin⟩ := exists_canonical_family_lift hP hE hG
  obtain ⟨b, hb, hbA⟩ := exists_common_busemann_cocycle hE hA hAs
  have hz := ae_zero_defect_on_infinite_ancestry hP μ hμ hE hd hcov hgeo hdir hb
    (hbA.mono fun _ h => h.2)
  filter_upwards [hE.ae_factor (ae_isMetricConfig P hP), hgeo, hA.ae_mem_rays,
    hA.ae_coalesce, hbA, hAfin, hz] with w hw hg hAr hAc hBA hAf hzw
  apply finite_ancestors_of_tight_on_infinite_ancestry hw hg hAr hAc (hBA.1 0) hAf
  intro x hx
  exact isTightSuccessor_of_arrowPath_passageTime_eq (hg x) (hzw x hx)

end AhlbergHoffman.A2.PartA
