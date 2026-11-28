/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.WeakLimitAux
public import AhlbergHoffman.A2.PartA.Obligations.Cocycle
public import Mathlib.Analysis.Convex.Integral

/-!
# Endpoint slopes, reference construction: identification of an extreme support

The random supporting functional supplied by the stationary cocycle theorem is identified with the
prescribed extreme point by taking its barycenter in the exposed support face.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)
local notation "X" => R418.Exist.Xsp
local notation "πX" => R418.Exist.envOf
local notation "τX" => R418.Exist.shiftX
local notation "dX" => (fun (ξ : X) (x : Z2) => R418.Exist.succX ξ x - x)

private theorem convex_supportSet_at (μ : PlaneNorm) (p : Plane) (hp : μ.1 p = 1) :
    Convex ℝ (supportSet μ p) := by
  intro ρ hρ σ hσ a b ha hb hab
  change IsSupporting μ (a • ρ + b • σ) ∧ (a • ρ + b • σ) p = 1
  have hρle : ∀ q, ρ q ≤ μ.1 q := fun q =>
    AhlbergHoffman.Convex.IsSupporting.le μ.2 hρ.1 q
  have hσle : ∀ q, σ q ≤ μ.1 q := fun q =>
    AhlbergHoffman.Convex.IsSupporting.le μ.2 hσ.1 q
  have hAt : (a • ρ + b • σ) p = 1 := by
    simp only [add_apply, smul_apply, smul_eq_mul,
      hρ.2, hσ.2]
    rw [← add_mul, hab, one_mul]
  refine ⟨⟨p, hp, hAt, ?_⟩, hAt⟩
  intro q hq
  have hle : (a • ρ + b • σ) q ≤ μ.1 q := by
    simp only [add_apply, smul_apply, smul_eq_mul]
    calc
      a * ρ q + b * σ q ≤ a * μ.1 q + b * μ.1 q :=
        add_le_add (mul_le_mul_of_nonneg_left (hρle q) ha)
          (mul_le_mul_of_nonneg_left (hσle q) hb)
      _ = μ.1 q := by rw [← add_mul, hab, one_mul]
  exact hle.trans hq

private theorem isClosed_supportSet_at (μ : PlaneNorm) (p : Plane) :
    IsClosed (supportSet μ p) := by
  change IsClosed ({ρ : Plane →L[ℝ] ℝ | IsSupporting μ ρ} ∩ {ρ | ρ p = 1})
  exact (AhlbergHoffman.Convex.isClosed_setOf_isSupporting μ.2).inter
    (isClosed_eq (ContinuousLinearMap.apply ℝ ℝ p).continuous continuous_const)

/-- The asymptotic slope of a stationary extension is identified at every fixed extreme support. -/
theorem ae_slope_eq_of_extreme_support
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (p : Plane) (hp : μ.1 p = 1) (r : Plane →L[ℝ] ℝ)
    (hr : r ∈ (supportSet μ p).extremePoints ℝ)
    {Q : Measure Ω} {τ : Z2 → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π)
    {b : Ω → Z2 → Z2 → ℝ} (hb : R418.IsDominatedCocycle Q τ π b)
    {d : Ω → Z2 → Z2}
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    (hcal : ∀ᵐ w ∂Q, ∀ x i j, i ≤ j →
      b w (arrowPath (d w) x i) (arrowPath (d w) x j) =
        (passageTime (π w) (arrowPath (d w) x i) (arrowPath (d w) x j) : ℝ))
    (hmean : ∀ z : Z2, ∫ w, b w 0 z ∂Q = r (toPlane z)) :
    (∀ᵐ w ∂Q, R418.AsympLinearTo (b w 0) r) ∧
      (∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r) := by
  have : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  have hcoc : ∀ᵐ w ∂Q, IsCocycle (b w) := hb.ae_additive
  have hcov : ∀ᵐ w ∂Q, ∀ z x y, b (τ z w) x y = b w (x + z) (y + z) :=
    Filter.Eventually.of_forall fun w z x y => hb.covariant w z x y
  obtain ⟨R, hRm, _hRinv, hRasym, hRint⟩ :=
    exists_stationaryCocycle_slope hP hE hb.measurable hcov hcoc hb.ae_abs_le
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) :=
    hE.ae_factor (AhlbergHoffman.A2.ae_isMetricConfig P hP)
  have hshape : ∀ᵐ w ∂Q,
      Tendsto (fun z : Z2 => |(passageTime (π w) 0 z : ℝ) - μ.1 (toPlane z)| /
        ‖toPlane z‖) cofinite (𝓝 0) := hE.ae_factor hμ
  have hRprops : ∀ᵐ w ∂Q,
      IsSupporting μ (R w) ∧
        ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ (R w) := by
    filter_upwards [hmetric, hshape, hcoc, hb.ae_abs_le, hRasym, hgeo, hcal]
      with w hwmetric hwshape hcw hdom hRlim hpaths hcalw
    have hrec : IsRecovering (π w) (b w) := by
      intro x
      constructor
      · intro y hadj
        have hpt : passageTime (π w) x y ≤ (π w ⟨s(x, y), hadj⟩) := by
          simpa [walkCost] using Glue.passageTime_le (π w) hadj.toWalk
        have hpt' : (passageTime (π w) x y : ℝ) ≤ ((π w ⟨s(x, y), hadj⟩) : ℝ) := by
          exact_mod_cast hpt
        exact (abs_le.mp (hdom x y)).2.trans hpt'
      · let g : ℕ → Z2 := arrowPath (d w) x
        have hg : g ∈ rays (π w) x := by simpa [g] using hpaths x
        have hbase : g 0 = x := hg.1
        obtain ⟨hadj, hseg⟩ := (R418.Exist.isRay_iff (π w) g).1 hg.2
        have hpt_edge : (passageTime (π w) (g 0) (g 1) : ℝ) =
            ((π w ⟨s(g 0, g 1), hadj 0⟩) : ℝ) := by
          simpa [R418.Exist.wt, hadj 0] using hseg 0 1
        have hadj' : grid.Adj x (g 1) := by simpa [hbase] using hadj 0
        have hcal01 : b w x (g 1) = (passageTime (π w) x (g 1) : ℝ) := by
          simpa [g, arrowPath_zero, hbase] using hcalw x 0 1 (by omega)
        refine ⟨g 1, hadj', ?_⟩
        calc
          b w x (g 1) = (passageTime (π w) x (g 1) : ℝ) := hcal01
          _ = ((π w ⟨s(x, g 1), hadj'⟩) : ℝ) := by simpa [hbase] using hpt_edge
    have hcocw : IsCocycle (b w) := hcw
    have hdomw : IsDominated (π w) (b w) := hdom
    have hA13 := isSupporting_of_isRecovering μ hwmetric hwshape hcocw hdomw hrec hRlim
    refine ⟨hA13.1, ?_⟩
    intro x
    have hg : arrowPath (d w) x ∈ rays (π w) (arrowPath (d w) x 0) := by
      simpa [arrowPath_zero] using hpaths x
    exact hA13.2 _ hg (fun i j hij => hcalw x i j hij)
  have hRsup : ∀ᵐ w ∂Q, IsSupporting μ (R w) := hRprops.mono fun _ hw => hw.1
  have hRdirs : ∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ (R w) :=
    hRprops.mono fun _ hw => hw.2
  have hRmeas : Measurable R := by
    have hrepr : R = fun w => R418.linearOfPair (R w Convex.e0) (R w Convex.e1) := by
      funext w
      exact R418.eq_linearOfPair (R w)
    rw [hrepr]
    have hcont : Continuous (fun z : ℝ × ℝ => R418.linearOfPair z.1 z.2) := by
      change Continuous (fun z : ℝ × ℝ =>
        z.1 • EuclideanSpace.proj (0 : Fin 2) + z.2 • EuclideanSpace.proj (1 : Fin 2))
      exact (continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const)
    exact hcont.measurable.comp (Measurable.prodMk (hRm Convex.e0) (hRm Convex.e1))
  obtain ⟨C, hC0, hC⟩ := AhlbergHoffman.Convex.exists_le_mul_norm μ.1
  have hRnorm : ∀ᵐ w ∂Q, ‖R w‖ ≤ C := by
    filter_upwards [hRsup] with w hw
    exact AhlbergHoffman.Convex.norm_le_of_le
      (fun q => AhlbergHoffman.Convex.IsSupporting.le μ.2 hw q) hC0 hC
  have hRI : Integrable R Q :=
    ⟨hRmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded hRnorm⟩
  have e0_toPlane : Convex.e0 = toPlane (1, 0) := by
    rw [Convex.eq_iff]
    simp [toPlane]
  have e1_toPlane : Convex.e1 = toPlane (0, 1) := by
    rw [Convex.eq_iff]
    simp [toPlane]
  have hmean0 : (∫ w, R w ∂Q) Convex.e0 = r Convex.e0 := by
    calc
      (∫ w, R w ∂Q) Convex.e0 = ∫ w, R w (toPlane (1, 0)) ∂Q := by
        rw [ContinuousLinearMap.integral_apply hRI, ← e0_toPlane]
      _ = ∫ w, b w 0 (1, 0) ∂Q := hRint (1, 0)
      _ = r (toPlane (1, 0)) := hmean (1, 0)
      _ = r Convex.e0 := by rw [e0_toPlane]
  have hmean1 : (∫ w, R w ∂Q) Convex.e1 = r Convex.e1 := by
    calc
      (∫ w, R w ∂Q) Convex.e1 = ∫ w, R w (toPlane (0, 1)) ∂Q := by
        rw [ContinuousLinearMap.integral_apply hRI, ← e1_toPlane]
      _ = ∫ w, b w 0 (0, 1) ∂Q := hRint (0, 1)
      _ = r (toPlane (0, 1)) := hmean (0, 1)
      _ = r Convex.e1 := by rw [e1_toPlane]
  have hmeanR : (∫ w, R w ∂Q) = r := by
    rw [R418.eq_linearOfPair (∫ w, R w ∂Q), R418.eq_linearOfPair r, hmean0, hmean1]
  have hRpInt : Integrable (fun w => R w p) Q := by
    apply Integrable.of_mem_Icc (-1) 1 (hRm p).aemeasurable
    filter_upwards [hRsup] with w hw
    have hup : R w p ≤ 1 := by
      have := AhlbergHoffman.Convex.IsSupporting.le μ.2 hw p
      rw [hp] at this
      exact this
    have hlow : -1 ≤ R w p := by
      have hneg := AhlbergHoffman.Convex.IsSupporting.le μ.2 hw (-p)
      have hneg' : -(R w p) ≤ 1 := by simpa [hp] using hneg
      linarith
    exact ⟨hlow, hup⟩
  have hRpmean : ∫ w, R w p ∂Q = 1 := by
    rw [← ContinuousLinearMap.integral_apply hRI p, hmeanR]
    exact hr.1.2
  have hRp1 : ∀ᵐ w ∂Q, R w p = 1 := by
    have hnonneg : 0 ≤ᵐ[Q] fun w => 1 - R w p := by
      filter_upwards [hRsup] with w hw
      have := AhlbergHoffman.Convex.IsSupporting.le μ.2 hw p
      rw [hp] at this
      exact sub_nonneg.mpr this
    have hint : Integrable (fun w => 1 - R w p) Q := (integrable_const 1).sub hRpInt
    have hzero : ∫ w, (1 - R w p) ∂Q = 0 := by
      rw [integral_sub (integrable_const 1) hRpInt, hRpmean]
      simp
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 hzero
    filter_upwards [hz] with w hw
    have : 1 - R w p = 0 := by simpa using hw
    linarith
  have hRmem : ∀ᵐ w ∂Q, R w ∈ supportSet μ p := by
    filter_upwards [hRsup, hRp1] with w hws hwp
    exact ⟨hws, hwp⟩
  have hKconv : Convex ℝ (supportSet μ p) := convex_supportSet_at μ p hp
  have hKclosed : IsClosed (supportSet μ p) := isClosed_supportSet_at μ p
  have hR_eq_r : R =ᵐ[Q] fun _ => r := by
    rcases ae_eq_const_or_exists_average_ne_compl hRI with hconst | hsplit
    ·
      have hconst' : R =ᵐ[Q] fun _ => r := by
        filter_upwards [hconst] with w hw
        change R w = (⨍ x, R x ∂Q) at hw
        rw [average_eq_integral, hmeanR] at hw
        exact hw
      exact hconst'
    · obtain ⟨t, ht, ht0, htc0, hneq⟩ := hsplit
      have havg := average_mem_openSegment_compl_self ht.nullMeasurableSet ht0 htc0 hRI
      have havg' : (∫ w, R w ∂Q) ∈ openSegment ℝ
          (⨍ w in t, R w ∂Q) (⨍ w in tᶜ, R w ∂Q) := by
        simpa only [average_eq_integral] using havg
      rw [hmeanR] at havg'
      have hleft := Convex.set_average_mem (μ := Q) (t := t) (f := R) hKconv hKclosed ht0
        (measure_ne_top _ _)
        (ae_restrict_of_ae hRmem) hRI.integrableOn
      have hright := Convex.set_average_mem (μ := Q) (t := tᶜ) (f := R) hKconv hKclosed htc0
        (measure_ne_top _ _)
        (ae_restrict_of_ae hRmem) hRI.integrableOn
      have hext := (mem_extremePoints.mp hr).2
      have hboth := hext _ hleft _ hright havg'
      obtain ⟨hle, hre⟩ := hboth
      exact False.elim (hneq (hle.trans hre.symm))
  constructor
  · filter_upwards [hR_eq_r, hRasym] with w hEq hlim
    rw [← hEq]
    exact hlim
  · filter_upwards [hR_eq_r, hRdirs] with w hEq hdir x
    simpa [hEq] using hdir x

end AhlbergHoffman.A2.PartA
