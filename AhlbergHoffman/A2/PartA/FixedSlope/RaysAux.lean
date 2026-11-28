/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxConstruction
public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxSelection
public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxCovariance

/-!
# Restricted canonical rays for a fixed half-plane

Good canonical roots on either side of a boundary root give a
finite connection. Planar separation and restricted uniqueness force late target paths through
a fixed merger. Their stabilized vertices give measurable restricted rays. Monotone normalized
potentials give their common restricted cocycle, and translation of passage times gives its
boundary covariance.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem exists_fixed_restricted_canonical_rays
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → Z2 → ℕ → Z2} (hG : IsCoalescingFamily P G)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (hforward : ∀ᵐ ω ∂P, ∀ x : Z2,
      Tendsto (fun k => normalCoord n (G ω x k)) atTop atTop) :
    ∃ (R : Config → ℤ → ℕ → fixedHalfPlane n a)
      (B : Config → fixedHalfPlane n a → fixedHalfPlane n a → ℝ),
      Measurable R ∧ (∀ x y, Measurable (fun ω => B ω x y)) ∧
      (∀ᵐ ω ∂P, ∀ i j : ℤ, B (latticeShift (fixedTau n) ω) (p i) (p j) =
        B ω (p (i + 1)) (p (j + 1))) ∧
      ∀ᵐ ω ∂P, ∀ i : ℤ,
        R ω i 0 = p i ∧ fixedRestrictedRay ω (fixedHalfPlane n a) (R ω i) ∧
        Coalesce (fixedUnderlying (R ω i)) (G ω 0) ∧
        (fixedGood (G ω) p i → fixedUnderlying (R ω i) = G ω (p i : Z2)) ∧
        fixedRestrictedLimits ω (fixedHalfPlane n a) (R ω i) (B ω) ∧
        fixedPrefixConverges ω (fixedHalfPlane n a) (p i) (R ω i) (R ω 0) := by
  classical
  let H := fixedHalfPlane n a
  let : Nonempty H := ⟨p 0⟩
  have hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω := AhlbergHoffman.A2.ae_isMetricConfig P hP
  have hties : ∀ᵐ ω ∂P, fixedNoTies ω := by
    filter_upwards [AhlbergHoffman.A2.ae_walkCost_ne_of_hasNoTies hP.noTies] with ω hω
    intro x y q r hq hr heq
    by_contra hne
    exact hω x y q r hq hr hne heq
  have hgood := ae_fixed_good_indices P hP hG n hn a p hp hforward
  obtain ⟨g, hgm, htarget⟩ := fixed_exists_measurable_boundary_target P hG n a p (by
    filter_upwards [hgood] with ω hω
    obtain ⟨i, _, hi⟩ := (hω 0).1
    exact ⟨i, hi⟩)
  have hT (x y : H) : Measurable (fun ω => fixedRestrictedTime ω H x y) := by
    apply Measurable.iInf
    intro q
    exact (Shape.measurable_walkCost q.1).coe_nnreal_ennreal
  have hg : ∀ᵐ ω ∂P, fixedRestrictedRay ω H (g ω) ∧
      Coalesce (fixedUnderlying (g ω)) (G ω 0) ∧
      Tendsto (fun k => normalCoord n (g ω k : Z2)) atTop atTop := by
    filter_upwards [htarget, hG.2.1, hG.2.2.2, hforward] with ω ht hrays hc hf
    obtain ⟨i, _, hi⟩ := ht
    refine ⟨fixedRestrictedRay_of_isRay ?_, ?_, ?_⟩
    · rw [hi]
      exact (hrays (p i : Z2)).2
    · rw [hi]
      exact hc (p i : Z2) 0
    · change Tendsto (fun k => normalCoord n (fixedUnderlying (g ω) k)) atTop atTop
      rw [hi]
      exact hf (p i : Z2)
  have huniq : ∀ᵐ ω ∂P, ∀ x y : H,
      ∃! q : grid.Walk (x : Z2) (y : Z2), fixedMinimizes ω H q := by
    filter_upwards [hmetric, hties] with ω hω ht
    exact (fixed_restricted_metric hω ht n hn a).2.1
  have hraw : ∀ᵐ ω ∂P, ∀ i : ℤ, ∃ R : ℕ → H,
      R 0 = p i ∧ fixedRestrictedRay ω H R ∧
        Coalesce (fixedUnderlying R) (fixedUnderlying (g ω)) ∧
        fixedPrefixConverges ω H (p i) R (g ω) := by
    filter_upwards [hmetric, hties, hg, hgood, hG.2.1, hG.2.2.2] with ω hω ht hgw hgoodw hrays hc
    intro i
    exact fixed_exists_restricted_ray_from_boundary hω ht n hn a p hp (G ω) hrays hc
      hgoodw (g ω) hgw.1 hgw.2.1 hgw.2.2 i
  obtain ⟨R, hRm, hReq⟩ := fixed_exists_measurable_prefix_limits P p g hgm hT huniq
  have hR : ∀ᵐ ω ∂P, ∀ i : ℤ,
      R ω i 0 = p i ∧ fixedRestrictedRay ω H (R ω i) ∧
        Coalesce (fixedUnderlying (R ω i)) (fixedUnderlying (g ω)) ∧
        fixedPrefixConverges ω H (p i) (R ω i) (g ω) := by
    filter_upwards [hraw, hReq] with ω hω he i
    obtain ⟨S, hS⟩ := hω i
    rw [he i S hS.2.2.2]
    exact hS
  let B : Config → H → H → ℝ := fun ω x y =>
    fixedRayPotential ω (g ω) x - fixedRayPotential ω (g ω) y
  have hBm (x y : H) : Measurable (fun ω => B ω x y) :=
    (measurable_fixedRayPotential hT hgm x).sub (measurable_fixedRayPotential hT hgm y)
  have hB : ∀ᵐ ω ∂P, fixedRestrictedLimits ω H (g ω) (B ω) := by
    filter_upwards [hmetric, hties, hg] with ω hω ht hgw
    exact fixedRestrictedLimits_potential (fixed_restricted_metric hω ht n hn a).1 hgw.1
  have hτH (z : Z2) : z ∈ H ↔ z + fixedTau n ∈ H := by
    have he : normalCoord n (z + fixedTau n) = normalCoord n z := by
      dsimp only [normalCoord, fixedTau, Prod.fst_add, Prod.snd_add]
      ring
    change (normalCoord n a ≤ normalCoord n z) ↔
      normalCoord n a ≤ normalCoord n (z + fixedTau n)
    rw [he]
  let tr : H → H := fun x => ⟨(x : Z2) + fixedTau n, (hτH x).1 x.property⟩
  have htime (ω : Config) (x y : H) :
      fixedRestrictedTime (latticeShift (fixedTau n) ω) H x y =
        fixedRestrictedTime ω H (tr x) (tr y) :=
    fixedRay_restrictedTime_latticeShift (fixedTau n) hτH ω x y
  have htrp (i : ℤ) : tr (p i) = p (i + 1) := by
    apply Subtype.ext
    change (p i : Z2) + fixedTau n = (p (i + 1) : Z2)
    rw [hp i, hp (i + 1)]
    dsimp only [fixedBoundaryPoint]
    rw [add_zsmul, one_zsmul]
    abel
  have hshift : MeasurePreserving (latticeShift (fixedTau n)) P P := by
    rw [AhlbergHoffman.A2.latticeShift_eq_shift]
    exact hP.ergodic.1.measurePreserving_shift (fixedTau n)
  have hcov : ∀ᵐ ω ∂P, ∀ i j : ℤ,
      B (latticeShift (fixedTau n) ω) (p i) (p j) = B ω (p (i + 1)) (p (j + 1)) := by
    filter_upwards [htarget, hshift.quasiMeasurePreserving.ae htarget,
      hB, hshift.quasiMeasurePreserving.ae hB, hG.2.2.1, hG.2.2.2]
      with ω ht hts hBw hBws hGcov hcoal
    obtain ⟨i₀, _, hi₀⟩ := ht
    obtain ⟨j₀, _, hj₀⟩ := hts
    let gs : ℕ → H := fun k => tr (g (latticeShift (fixedTau n) ω) k)
    have hgs : fixedUnderlying gs = G ω ((p j₀ : Z2) + fixedTau n) := by
      funext k
      change fixedUnderlying (g (latticeShift (fixedTau n) ω)) k + fixedTau n = _
      rw [hj₀, hGcov (p j₀ : Z2) (fixedTau n)]
      exact sub_add_cancel _ _
    have hcg : Coalesce (fixedUnderlying (g ω)) (fixedUnderlying gs) := by
      rw [hi₀, hgs]
      exact hcoal _ _
    have hBs := fixedRestrictedLimits_of_coalesce hBw hcg
    intro i j
    have hlim : Tendsto (fun k => (fixedRestrictedTime ω H (p (i + 1)) (gs k)).toReal -
        (fixedRestrictedTime ω H (p (j + 1)) (gs k)).toReal) atTop
        (𝓝 (B (latticeShift (fixedTau n) ω) (p i) (p j))) := by
      simpa only [htime, htrp] using hBws (p i) (p j)
    exact tendsto_nhds_unique hlim (hBs (p (i + 1)) (p (j + 1)))
  refine ⟨R, B, hRm, hBm, hcov, ?_⟩
  filter_upwards [hR, hg, hB, hmetric, hties, hG.2.1, hG.2.2.2]
    with ω hRw hgw hBw hω ht hrays hcoal
  intro i
  obtain ⟨hroot, hray, hc, hprefix⟩ := hRw i
  refine ⟨hroot, hray, coalesce_trans hc hgw.2.1, ?_, ?_, ?_⟩
  · intro hi
    let S : ℕ → H := fun k => ⟨G ω (p i : Z2) k, hi k⟩
    have hS : fixedRestrictedRay ω H S := fixedRestrictedRay_of_isRay (hrays (p i : Z2)).2
    have hRS := fixedRestrictedRay_eq_of_coalesce hω ht n hn a hray hS
      (hroot.trans (Subtype.ext (hrays (p i : Z2)).1).symm)
      (coalesce_trans hc (coalesce_trans hgw.2.1 (hcoal 0 (p i : Z2))))
    exact congrArg fixedUnderlying hRS
  · exact fixedRestrictedLimits_of_coalesce hBw (coalesce_symmetric hc)
  · exact fixedPrefixConverges_of_coalesce hprefix (coalesce_symmetric (hRw 0).2.2.1)

end AhlbergHoffman.A2.PartA
