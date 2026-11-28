/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.MonotoneLimitAuxGraph
public import AhlbergHoffman.A2.PartA.CyclicOrderAuxFamilies
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.Obligations.Cocycle
public import AhlbergHoffman.A2.PartA.GapCountAux
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Environmental limits of canonical Busemann cocycles

Pointwise convergence and domination give the limiting means by dominated
convergence. The environmental cocycle theorem identifies the deterministic
asymptotic slope. The graph and its calibration are retained independently of
the later coalescence argument.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem exists_canonical_busemann_cocycle (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {s : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G s) :
    ∃ b : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ,
      R418.IsDominatedCocycle P R418.envAct id b ∧
      (∀ᵐ ω ∂P, (∀ x, IsBusemann ω (G ω x) (b ω)) ∧ IsRecovering ω (b ω)) ∧
      ∀ z : ℤ × ℤ, ∫ ω, b ω 0 z ∂P = s (toPlane z) := by
  let hE := isStationaryExtension_self_of_translationInvariant hP.ergodic.1
  obtain ⟨A, hA, hAe⟩ := exists_coalescing_family_modification hP.ergodic.1 hG.1
  have hAr : ∀ᵐ ω ∂P, BusemannLinearTo ω (A ω 0) s := by
    filter_upwards [hAe, hG.2] with ω he hω
    simpa only [he] using hω
  obtain ⟨b, hb, hBus⟩ := exists_common_busemann_cocycle hE hA hAr
  have hcov : ∀ᵐ ω ∂P, ∀ z x y,
      b (latticeShift z ω) x y = b ω (x + z) (y + z) := by
    exact Eventually.of_forall fun ω z x y => by
      rw [latticeShift_eq_shift]
      exact hb.covariant ω z x y
  obtain ⟨t, ht, hmean⟩ := exists_slope_of_environmental P hP hb.measurable hcov
    hb.ae_additive hb.ae_abs_le
  have hst : s = t := by
    obtain ⟨ω, hω, htω⟩ := (hBus.and ht).exists
    exact linear_eq_of_asympLinearTo hω.2 htω
  refine ⟨b, hb, ?_, ?_⟩
  · filter_upwards [hBus, hAe, ae_isMetricConfig P hP, hG.1.2.1]
      with ω hBusω he hω hrays
    have hBusG : ∀ x, IsBusemann ω (G ω x) (b ω) := by simpa only [he, id_eq] using hBusω.1
    exact ⟨hBusG, isRecovering_of_isBusemann hω (hrays 0) (hBusG 0)⟩
  · simpa only [hst] using hmean

/-- Pointwise limits of stationary recovering cocycles remain environmental, recovering,
and asymptotically linear with the limit of their mean slopes. -/
theorem exists_environmental_cocycle_limit (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {b : ℕ → Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hb : ∀ n, R418.IsDominatedCocycle P R418.envAct id (b n))
    (hrec : ∀ n, ∀ᵐ ω ∂P, IsRecovering ω (b n ω))
    (hconv : ∀ᵐ ω ∂P, ∀ x y, ∃ c : ℝ, Tendsto (fun n => b n ω x y) atTop (𝓝 c))
    {s : ℕ → Plane →L[ℝ] ℝ} {r : Plane →L[ℝ] ℝ}
    (hmean : ∀ n z, ∫ ω, b n ω 0 z ∂P = s n (toPlane z))
    (hlim : Tendsto s atTop (𝓝 r)) :
    ∃ c : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ,
      R418.IsDominatedCocycle P R418.envAct id c ∧
      (∀ᵐ ω ∂P, IsRecovering ω (c ω)) ∧
      (∀ᵐ ω ∂P, ∀ x y, Tendsto (fun n => b n ω x y) atTop (𝓝 (c ω x y))) ∧
      (∀ᵐ ω ∂P, R418.AsympLinearTo (c ω 0) r) ∧
      ∀ z, ∫ ω, c ω 0 z ∂P = r (toPlane z) := by
  let c : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun ω x y =>
    limUnder atTop (fun n => b n ω x y)
  have hcmeas (x y : ℤ × ℤ) : Measurable fun ω => c ω x y :=
    (StronglyMeasurable.limUnder (fun n => ((hb n).measurable x y).stronglyMeasurable)).measurable
  have hclim : ∀ᵐ ω ∂P, ∀ x y, Tendsto (fun n => b n ω x y) atTop (𝓝 (c ω x y)) := by
    filter_upwards [hconv] with ω hω x y
    obtain ⟨a, ha⟩ := hω x y
    simpa only [c, ha.limUnder_eq] using ha
  have hccov (ω : Config) (z x y : ℤ × ℤ) :
      c (R418.envAct z ω) x y = c ω (x + z) (y + z) := by
    simp only [c, (hb _).covariant]
  have hccoc : ∀ᵐ ω ∂P, IsCocycle (c ω) := by
    filter_upwards [hclim, ae_all_iff.mpr fun n => (hb n).ae_additive] with ω hl ha
    exact isCocycle_of_tendsto ha hl
  have hcdom : ∀ᵐ ω ∂P, IsDominated ω (c ω) := by
    filter_upwards [hclim, ae_all_iff.mpr fun n => (hb n).ae_abs_le] with ω hl hd
    exact isDominated_of_tendsto hd hl
  have hcrec : ∀ᵐ ω ∂P, IsRecovering ω (c ω) := by
    filter_upwards [hclim, ae_all_iff.mpr hrec] with ω hl hr
    exact isRecovering_of_tendsto hr hl
  have hc : R418.IsDominatedCocycle P R418.envAct id c := ⟨hcmeas, hccov, hccoc, hcdom⟩
  have hcmean (z : ℤ × ℤ) : ∫ ω, c ω 0 z ∂P = r (toPlane z) := by
    have hDCT := tendsto_integral_of_dominated_convergence
      (fun ω : Config => (passageTime ω 0 z : ℝ))
      (fun n => ((hb n).measurable 0 z).aestronglyMeasurable)
      (integrable_passageTime_of_moment hP.moment 0 z)
      (fun n => ((hb n).ae_abs_le).mono fun ω hω => by
        simpa only [Real.norm_eq_abs, id_eq] using hω 0 z)
      (hclim.mono fun ω hω => hω 0 z)
    simp only [hmean] at hDCT
    exact tendsto_nhds_unique hDCT
      (((ContinuousLinearMap.apply ℝ ℝ (toPlane z)).continuous.tendsto r).comp hlim)
  have hcov : ∀ᵐ ω ∂P, ∀ z x y,
      c (latticeShift z ω) x y = c ω (x + z) (y + z) := by
    exact Eventually.of_forall fun ω z x y => by
      rw [latticeShift_eq_shift]
      exact hccov ω z x y
  obtain ⟨t, ht, htmean⟩ := exists_slope_of_environmental P hP hcmeas hcov hccoc hcdom
  have htr : t = r := by
    have heq (z : ℤ × ℤ) : t (toPlane z) = r (toPlane z) :=
      (htmean z).symm.trans (hcmean z)
    ext v
    rw [slope_apply_decomp t v, slope_apply_decomp r v, heq (1, 0), heq (0, 1)]
  refine ⟨c, hc, hcrec, hclim, ?_, hcmean⟩
  simpa only [htr, R418.AsympLinearTo] using ht

theorem isBusemann_of_calibrated_coalescing {ω : Config}
    {H : (ℤ × ℤ) → ℕ → (ℤ × ℤ)} (hH : ∀ x, H x ∈ rays ω x)
    (hcoal : ∀ x y, Coalesce (H x) (H y)) {b : (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hcoc : IsCocycle b)
    (hcal : ∀ x i j, i ≤ j → b (H x i) (H x j) = (passageTime ω (H x i) (H x j) : ℝ)) :
    ∀ x, IsBusemann ω (H x) b := by
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω (hH 0).2
  have hBall (x : ℤ × ℤ) : IsBusemann ω (H x) B := R418.IsBusemann.of_coalesce hB (hcoal 0 x)
  have heq : b = B := by
    funext x y
    obtain ⟨i, j, hij⟩ := hcoal x y
    have hmeet : H x i = H y j := by simpa only [add_zero] using hij 0
    have hbx : b x (H x i) = (passageTime ω x (H x i) : ℝ) := by
      simpa only [(hH x).1] using hcal x 0 i (Nat.zero_le i)
    have hby : b y (H x i) = (passageTime ω y (H x i) : ℝ) := by
      simpa only [(hH y).1, hmeet] using hcal y 0 j (Nat.zero_le j)
    have hBx : B x (H x i) = (passageTime ω x (H x i) : ℝ) := by
      simpa only [(hH x).1] using R418.isBusemann_calibration (hBall x) (hH x).2 (Nat.zero_le i)
    have hBy : B y (H x i) = (passageTime ω y (H x i) : ℝ) := by
      simpa only [(hH y).1, hmeet] using
        R418.isBusemann_calibration (hBall y) (hH y).2 (Nat.zero_le j)
    have hbadd := hcoc x y (H x i)
    have hBadd := R418.isBusemann_add hB x y (H x i)
    linarith only [hbadd, hBadd, hbx, hby, hBx, hBy]
  simpa only [heq] using hBall

end AhlbergHoffman.A2.PartA
