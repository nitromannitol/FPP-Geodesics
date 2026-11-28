/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.A2.PartA.Obligations.References
public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartA.GapCountAux
public import AhlbergHoffman.A2.PartA.MonotoneLimitAux
public import AhlbergHoffman.A2.PartA.MonotoneConvergenceAux
public import AhlbergHoffman.A2.PartA.SlopeCompactAux
public import AhlbergHoffman.A2.PartA.GapCornerAuxMain

/-!
# The slope set `D`

The slope set theorem and its proof: tangent functionals and gaps, monotone limits,
compactness and symmetry, countably many gaps.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- **Tangent functionals**: under A2 every tangent functional is
in `D` (it is the unique point, hence an endpoint, of its `I_p`). -/
theorem isTangent_mem_slopeSet (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {ρ : Plane →L[ℝ] ℝ} (hρ : IsTangent μ ρ) :
    ρ ∈ slopeSet P := by
  obtain ⟨p, hp1, hρp, hρle, huniq⟩ := hρ
  have hset : supportSet μ p = {ρ} := by
    ext σ
    refine ⟨fun hσ => huniq σ ⟨hσ.2, ?_⟩, fun hσ => ?_⟩
    · obtain ⟨q, -, -, hq⟩ := hσ.1
      exact fun q' hq' => (le_of_eq_of_le rfl (hq q' hq'))
    · rw [Set.mem_singleton_iff.1 hσ]
      exact ⟨⟨p, hp1, hρp, hρle⟩, hρp⟩
  have hext : ρ ∈ (supportSet μ p).extremePoints ℝ := by
    rw [hset, extremePoints_singleton]; rfl
  exact extremePoints_supportSet_subset_slopeSet P hP μ hμ p hp1 hext

/-- **Gaps**: under A2 every component `J = (a, b)` of
`𝒮 \ D` is an open subarc of `int I_{p_J}` for a corner `p_J ∈ ∂B`. -/
theorem exists_corner_of_isGap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) :
    ∃ p : Plane, μ.1 p = 1 ∧ (supportSet μ p).Nontrivial ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r ∈ supportInterior μ p := by
  exact exists_corner_of_isGap_aux μ (slopeSet P)
    (fun r ⟨G, hG⟩ => isSupporting_of_isCanonicalFamily P hP μ hμ hG)
    (fun q hq => extremePoints_supportSet_subset_slopeSet P hP μ hμ q hq) hab

/-- **Limits of monotone sequences**: under A2 the limit of a monotone sequence of
`D` (monotone in a circular chart, possibly with repetitions) lies in `D`. -/
theorem mem_slopeSet_of_monotone (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ) (hs : ∀ n, s n ∈ slopeSet P)
    (_hmono : (∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n))
    (hlim : Tendsto s atTop (𝓝 r)) : r ∈ slopeSet P := by
  classical
  by_cases heq : ∃ n, s n = r
  · obtain ⟨n, rfl⟩ := heq
    exact hs n
  have hne : ∀ n, s n ≠ r := by simpa only [not_exists] using heq
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hsupp (n : ℕ) : IsSupporting μ (s n) := by
    obtain ⟨G, hG⟩ := hs n
    exact isSupporting_of_isCanonicalFamily P hP μ hμ hG
  obtain ⟨p, hp, ho⟩ := exists_strict_arg_subsequence hsupp hne hlim
  obtain ⟨b, d, hb, hd, hcov, hgeo, hcal, hasym, hr, hdir⟩ :=
    exists_calibrated_limit_graph P hP μ hμ (fun n => hs (p n)) ho
      (hlim.comp hp.tendsto_atTop)
  have hE := isStationaryExtension_self_of_translationInvariant hP.ergodic.1
  have hcov' : ∀ᵐ ω ∂P, ∀ z x, d (R418.envAct z ω) x = d ω (x + z) :=
    Filter.Eventually.of_forall hcov
  have hcoal := ae_coalesce_of_dir_subset_contactArc hP μ hμ hE hd hcov' hgeo hr hdir
  exact ⟨fun ω => arrowPath (d ω), isCanonicalFamily_of_calibrated_arrowGraph P hd hcov'
    hgeo hcoal hb.ae_additive hcal hasym⟩

/-- **Convergence along monotone sequences**: under A2, along a monotone sequence of
slopes, the canonical families converge in finite prefixes at every root and the Busemann values
`B_{r_n}(x, y)` are eventually equal to `B_r(x, y)`, almost surely. -/
theorem ae_tendsto_of_monotone (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ) (_hs : ∀ n, s n ∈ slopeSet P)
    (hmono : (∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n))
    (hlim : Tendsto s atTop (𝓝 r)) :
    ∀ (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
      (∀ n, IsCanonicalFamily P (Gs n) (s n)) → IsCanonicalFamily P G r →
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, Tendsto (fun n => Gs n ω x) atTop (𝓝 (G ω x))) ∧
        ∃ (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
          (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) ∧ IsBusemann ω (G ω 0) B ∧
          ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y := by
  intro Gs G hGs hG
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨Bs, b, d, hBs, hb, hd, hcov, hgeo, hcal, hasym, hr, hdir, hconv⟩ :=
    exists_calibrated_monotone_limit_graph P hP μ hμ hGs hG hmono hlim
  have hE := isStationaryExtension_self_of_translationInvariant hP.ergodic.1
  have hcov' : ∀ᵐ ω ∂P, ∀ z x, d (R418.envAct z ω) x = d ω (x + z) :=
    Filter.Eventually.of_forall hcov
  have hcoal := ae_coalesce_of_dir_subset_contactArc hP μ hμ hE hd hcov' hgeo hr hdir
  have hH := isCanonicalFamily_of_calibrated_arrowGraph P hd hcov' hgeo hcoal
    hb.ae_additive hcal hasym
  have heq := ae_eq_of_isCanonicalFamily P hP hH hG
  have hB : ∀ᵐ ω ∂P, IsBusemann ω (G ω 0) (b ω) := by
    filter_upwards [hgeo, hcoal, hb.ae_additive, hcal, heq]
      with ω hg hc ha hca he
    have hBus := isBusemann_of_calibrated_coalescing hg hc ha hca 0
    simpa only [he 0] using hBus
  have hrays : ∀ᵐ ω ∂P, ∀ n x, Gs n ω x ∈ rays ω x :=
    ae_all_iff.mpr fun n => (hGs n).1.2.1
  have hcoals : ∀ᵐ ω ∂P, ∀ n x y, Coalesce (Gs n ω x) (Gs n ω y) :=
    ae_all_iff.mpr fun n => (hGs n).1.2.2.2
  filter_upwards [ae_isMetricConfig P hP, ae_all_iff.mpr hBs, hB, hconv,
    hrays, hcoals, hG.1.2.1, hG.1.2.2.2]
    with ω hω hBsω hBω hconvω hraysω hcoalsω hGω hGcoalω
  have hstab := tendsto_and_eventually_eq_busemann_of_tendsto hω hraysω hGω
    hcoalsω hGcoalω hBsω hBω hconvω
  exact ⟨hstab.1, (fun n => Bs n ω), b ω, hBsω, hBω, hstab.2⟩

/-- **Compactness**: under A2 the slope set `D` is compact (closed by
the limits of monotone sequences, since every convergent sequence of `𝒮` has a constant or
strictly monotone subsequence, and contained in the compact `𝒮`). -/
theorem isCompact_slopeSet (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    IsCompact (slopeSet P) := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hsub : slopeSet P ⊆ {r | IsSupporting μ r} := fun r ⟨G, hG⟩ =>
    isSupporting_of_isCanonicalFamily P hP μ hμ hG
  refine (AhlbergHoffman.Convex.isCompact_setOf_isSupporting μ.2).of_isClosed_subset ?_ hsub
  refine isClosed_of_closure_subset fun r hr => ?_
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 hr
  by_cases hex : ∃ n, s n = r
  · obtain ⟨n, hn⟩ := hex
    exact hn ▸ hs n
  · push Not at hex
    have hrS : IsSupporting μ r :=
      (AhlbergHoffman.Convex.isClosed_setOf_isSupporting μ.2).mem_of_tendsto
        hlim (Filter.Eventually.of_forall fun n => hsub (hs n))
    obtain ⟨φ, hφ, hmono⟩ := exists_monotone_subseq_of_supporting
      (fun n => hsub (hs n)) hrS hex hlim
    exact mem_slopeSet_of_monotone P hP (fun n => s (φ n)) r (fun n => hs _) hmono
      (hlim.comp hφ.tendsto_atTop)

/-- **Quarter-turn symmetry**: under A2, `D` is invariant under the
quarter turn: lattice symmetries preserve `P` and hence `D`. -/
theorem exists_mem_slopeSet_planeRot (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} (hr : r ∈ slopeSet P) :
    ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x) := by
  rcases hr with ⟨G, hG⟩
  let f : grid ≃g grid := gridRot.symm
  have hf0 : f 0 = 0 := by simp [f, gridRot]
  have hadd : ∀ x y : ℤ × ℤ, f (x + y) = f x + f y := by
    intro x y
    exact gridRot_symm_add x y
  have hplane : ∀ z : ℤ × ℤ, toPlane (f.symm z) = planeRotL (toPlane z) := by
    intro z
    rw [planeRotL_apply]
    exact toPlane_gridRot z
  have hnorm : ∀ z : ℤ × ℤ, ‖toPlane (f.symm z)‖ = ‖toPlane z‖ := by
    intro z
    rw [hplane z, planeRotL_apply, norm_planeRot]
  have hmp : MeasurePreserving (configMap f) P P := by
    simpa [f] using measurePreserving_configMap_gridRot_symm hP.symmetric.1
  have hG' := isCanonicalFamily_map_configMap f hf0 hadd planeRotL hplane hnorm hmp hG
  refine ⟨r.comp planeRotL, ⟨fun ω x k => f (G (configMap f ω) (f.symm x) k), ?_⟩, ?_⟩
  · simpa [f] using hG'
  · intro x
    rw [ContinuousLinearMap.comp_apply, planeRotL_apply]

/-- **Reflection symmetry**: under A2, `D` is invariant under the
reflection of the plane. -/
theorem exists_mem_slopeSet_planeRefl (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} (hr : r ∈ slopeSet P) :
    ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRefl x) := by
  rcases hr with ⟨G, hG⟩
  let f : grid ≃g grid := gridRefl
  let L : Plane →L[ℝ] Plane := reflL.mkContinuous 1 (by
    intro x
    calc
      ‖reflL x‖ = ‖x‖ := norm_reflL x
      _ ≤ 1 * ‖x‖ := by simp)
  have hf0 : f 0 = 0 := by simp [f, gridRefl]
  have hadd : ∀ x y : ℤ × ℤ, f (x + y) = f x + f y := by
    intro x y
    simp [f, gridRefl]
    abel
  have hplane : ∀ z : ℤ × ℤ, toPlane (f.symm z) = L (toPlane z) := by
    intro z
    rw [toPlane_gridRefl_symm]
    rfl
  have hnorm : ∀ z : ℤ × ℤ, ‖toPlane (f.symm z)‖ = ‖toPlane z‖ := by
    intro z
    rw [hplane z]
    change ‖reflL (toPlane z)‖ = ‖toPlane z‖
    exact norm_reflL _
  have hmp : MeasurePreserving (configMap f) P P := by
    convert hP.symmetric.2 using 1
    funext ω
    funext e
    rfl
  have hG' := isCanonicalFamily_map_configMap f hf0 hadd L hplane hnorm hmp hG
  refine ⟨r.comp L, ⟨fun ω x k => f (G (configMap f ω) (f.symm x) k), ?_⟩, ?_⟩
  · simpa [f] using hG'
  · intro x
    rw [ContinuousLinearMap.comp_apply]
    change r (reflL x) = r (planeRefl x)
    rw [reflL_eq_planeRefl]

/-- **Countably many gaps**: under A2 the complementary components of
`D` (pairs `(a, b)` with `IsGap D a b`) form a countable set. -/
theorem countable_isGap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    {ab : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) | IsGap (slopeSet P) ab.1 ab.2}.Countable := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  apply countable_isGap_of_supporting (D := slopeSet P) μ
  intro r hr
  obtain ⟨G, hG⟩ := hr
  exact isSupporting_of_isCanonicalFamily P hP μ hμ hG

end AhlbergHoffman.A2.PartA
