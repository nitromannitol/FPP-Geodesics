/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.PartC.Obligations.Sector
public import AhlbergHoffman.A2.PartC.Obligations.Strip
public import AhlbergHoffman.A2.PartC.Barrier.InnerActive
public import AhlbergHoffman.A2.PartC.Barrier.InnerSymmetry
public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceBracket
public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFacePrimitive
public import AhlbergHoffman.A2.PartC.MidpointAux.CornerGeometry
public import AhlbergHoffman.A2.PartC.MidpointAux.WedgeCompare
public import AhlbergHoffman.A2.PartC.MidpointAux.Walks
public import AhlbergHoffman.A2.PartC.DisplacementAux
public import AhlbergHoffman.A2.PartC.Barrier.GapProbability
public import AhlbergHoffman.A2.PartC.Barrier.EndIntervals
public import AhlbergHoffman.A2.PartC.Barrier.SupportDirection
public import AhlbergHoffman.A2.PartC.Barrier.CornerOrder
public import AhlbergHoffman.A2.PartC.Barrier.Back
public import AhlbergHoffman.A2.PartC.Barrier.OuterSlopes
public import AhlbergHoffman.A2.PartC.Barrier.BackActive
public import AhlbergHoffman.A2.PartC.Barrier.Exclusion
public import AhlbergHoffman.A2.PartC.Barrier.FiniteUnion
public import AhlbergHoffman.A2.PartC.Barrier.CornerEvent
public import AhlbergHoffman.A2.PartC.Barrier.SingletonSlopes
public import AhlbergHoffman.A2.PartC.Barrier.RegularAssembly
public import AhlbergHoffman.A2.PartC.Barrier.RegularCutoffs
public import AhlbergHoffman.A2.PartC.Barrier.SparseSlopes
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.A2.PartC.Obligations.RootedGap
public import AhlbergHoffman.A2.PartC.Obligations.Compactness

/-!
# Proof of the sequence form of the midpoint estimate (`tendsto_midpoint_seq`)

The earlier results that the proof uses, from other files and from `Obligations/Midpoint.lean`,
enter as hypotheses `h<ID>` whose types are their statements. The theorem in
`Obligations/Midpoint.lean` applies this one to them.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartC

/-- The proof of `tendsto_midpoint_seq`, with the results it uses as hypotheses. -/
theorem tendsto_midpoint_seq_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hC26 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ (u v : ℕ → ℤ × ℤ),
    Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
    ∀ {w : Plane}, ‖w‖ = 1 → Tendsto (fun k => unitDir (v k)) atTop (𝓝 w) →
    IsDiffPoint μ ((μ.1 w)⁻¹ • w) ∨ IsSparseCorner P μ ((μ.1 w)⁻¹ • w) →
      Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0))
    (hC29 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ (u v : ℕ → ℤ × ℤ),
    Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
    ∀ {us vs : Plane}, ‖us‖ = 1 → ‖vs‖ = 1 →
    Tendsto (fun k => unitDir (u k)) atTop (𝓝 us) →
    Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs) →
    IsActiveCorner P μ ((μ.1 us)⁻¹ • us) → IsActiveCorner P μ ((μ.1 vs)⁻¹ • vs) →
    (∀ r ∈ supportSet μ ((μ.1 us)⁻¹ • us), -r ∉ supportSet μ ((μ.1 vs)⁻¹ • vs)) →
      Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0))
    (hC30 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ (u v : ℕ → ℤ × ℤ),
    Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
    ∀ {us vs : Plane}, ‖us‖ = 1 → ‖vs‖ = 1 →
    Tendsto (fun k => unitDir (u k)) atTop (𝓝 us) →
    Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs) → us ≠ -vs → ∀ {lam : ℝ},
    lam ∈ Ioo (0 : ℝ) 1 →
    Tendsto (fun k => ‖toPlane (u k)‖ / (‖toPlane (u k)‖ + ‖toPlane (v k)‖)) atTop (𝓝 lam) →
    IsActiveCorner P μ ((μ.1 us)⁻¹ • us) → IsActiveCorner P μ ((μ.1 vs)⁻¹ • vs) →
    (∃ r ∈ supportSet μ ((μ.1 us)⁻¹ • us), -r ∈ supportSet μ ((μ.1 vs)⁻¹ • vs)) →
      Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0))
    (hC31 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ (u v : ℕ → ℤ × ℤ),
    Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
    ∀ {us vs : Plane}, ‖us‖ = 1 → ‖vs‖ = 1 →
    Tendsto (fun k => unitDir (u k)) atTop (𝓝 us) →
    Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs) →
    IsActiveCorner P μ ((μ.1 us)⁻¹ • us) → IsActiveCorner P μ ((μ.1 vs)⁻¹ • vs) →
    us = -vs ∨
      (us ≠ -vs ∧ (∃ r ∈ supportSet μ ((μ.1 us)⁻¹ • us), -r ∈ supportSet μ ((μ.1 vs)⁻¹ • vs)) ∧
        Tendsto (fun k => ‖toPlane (u k)‖ / ‖toPlane (v k)‖) atTop (𝓝 0)) →
      Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0))
    : ∀ u v : ℕ → ℤ × ℤ,
      Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
      Tendsto (fun k => P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧
        (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0) := by
  intro u v hmin
  change Tendsto (fun k => P {ω | (0 : ℤ × ℤ) ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0)
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have classifyEndpoint (w : Plane) (hw : ‖w‖ = 1) :
      IsDiffPoint μ ((μ.1 w)⁻¹ • w) ∨
        IsSparseCorner P μ ((μ.1 w)⁻¹ • w) ∨
        IsActiveCorner P μ ((μ.1 w)⁻¹ • w) := by
    let p : Plane := (μ.1 w)⁻¹ • w
    have hw0 : w ≠ 0 := by
      intro hz
      rw [hz] at hw
      norm_num at hw
    have hμwne : μ.1 w ≠ 0 := by
      intro hz
      exact hw0 (μ.2 w hz)
    have hμw : 0 < μ.1 w := lt_of_le_of_ne (apply_nonneg μ.1 w) hμwne.symm
    have hp : μ.1 p = 1 := by
      dsimp [p]
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hμw.le)]
      exact inv_mul_cancel₀ hμw.ne'
    obtain ⟨r, hr⟩ := Convex.exists_isSupportAt μ.2 hw0
    have hrSupport : IsSupporting μ r := hr.isSupporting μ.2 hw0
    have hrp : r p = 1 := by
      dsimp [p]
      rw [map_smul, smul_eq_mul, hr.2]
      exact inv_mul_cancel₀ hμw.ne'
    have hsupport : (supportSet μ p).Nonempty := ⟨r, hrSupport, hrp⟩
    by_cases hdiff : IsDiffPoint μ p
    · exact Or.inl hdiff
    · right
      by_cases hsparse : IsSparseCorner P μ p
      · exact Or.inl hsparse
      · right
        have hcorner : IsCorner μ p := by
          refine ⟨hp, ?_⟩
          rcases hsupport with ⟨r0, hr0⟩
          by_contra hnot
          apply hdiff
          refine ⟨hp, r0, ?_⟩
          have hsub : ∀ x y, x ∈ supportSet μ p → y ∈ supportSet μ p → x = y := by
            intro x y hx hy
            by_contra hxy
            exact hnot (Set.nontrivial_of_mem_mem_ne hx hy hxy)
          ext r'
          constructor
          · intro hr'
            have heq : r' = r0 := hsub r' r0 hr' hr0
            simp [heq]
          · intro hr'
            have heq : r' = r0 := by simpa using hr'
            rw [heq]
            exact hr0
        exact ⟨hcorner, hsparse⟩
  by_contra hconv
  rw [ENNReal.tendsto_nhds_zero] at hconv
  push Not at hconv
  obtain ⟨ε, hε, hfrequent⟩ := hconv
  obtain ⟨φ, hφ, hprob⟩ := Filter.extraction_of_frequently_atTop hfrequent
  let U : ℕ → ℤ × ℤ := fun n => u (φ n)
  let V : ℕ → ℤ × ℤ := fun n => v (φ n)
  have hmin₁ : Tendsto (fun n => min (max |(U n).1| |(U n).2|)
      (max |(V n).1| |(V n).2|)) atTop atTop := by
    convert hmin.comp hφ.tendsto_atTop using 1
    rfl
  have hsupU : Tendsto (fun n => max |(U n).1| |(U n).2|) atTop atTop :=
    tendsto_atTop_mono (fun n => min_le_left _ _) hmin₁
  have hsupV : Tendsto (fun n => max |(V n).1| |(V n).2|) atTop atTop :=
    tendsto_atTop_mono (fun n => min_le_right _ _) hmin₁
  have toPlane_nezero {z : ℤ × ℤ} (hz : z ≠ 0) : toPlane z ≠ 0 := by
    intro h
    apply hz
    apply Prod.ext
    · have h0 : (z.1 : ℝ) = 0 := by
        simpa [toPlane] using congrArg (fun x : Plane => x 0) h
      exact_mod_cast h0
    · have h1 : (z.2 : ℝ) = 0 := by
        simpa [toPlane] using congrArg (fun x : Plane => x 1) h
      exact_mod_cast h1
  have unitDirNorm {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
    have hnorm : ‖toPlane z‖ ≠ 0 := norm_ne_zero_iff.mpr (toPlane_nezero hz)
    rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  have hUunit : ∀ᶠ n : ℕ in atTop, unitDir (U n) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hsupU.eventually (eventually_ge_atTop (1 : ℤ))] with n hn
    have hne : U n ≠ 0 := by
      intro hz
      simp [hz] at hn
    exact mem_sphere_zero_iff_norm.mpr (unitDirNorm hne)
  have hVunit : ∀ᶠ n : ℕ in atTop, unitDir (V n) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hsupV.eventually (eventually_ge_atTop (1 : ℤ))] with n hn
    have hne : V n ≠ 0 := by
      intro hz
      simp [hz] at hn
    exact mem_sphere_zero_iff_norm.mpr (unitDirNorm hne)
  let ratio : ℕ → ℝ := fun n =>
    ‖toPlane (U n)‖ / (‖toPlane (U n)‖ + ‖toPlane (V n)‖)
  have hratioMem (n : ℕ) : ratio n ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [ratio]
    constructor
    · positivity
    · by_cases hzero : ‖toPlane (U n)‖ + ‖toPlane (V n)‖ = 0
      · simp [hzero]
      · have hden : 0 < ‖toPlane (U n)‖ + ‖toPlane (V n)‖ :=
          lt_of_le_of_ne (by positivity) (Ne.symm hzero)
        apply (div_le_iff₀ hden).2
        nlinarith [norm_nonneg (toPlane (U n)), norm_nonneg (toPlane (V n))]
  obtain ⟨us, husSet, ψ₁, hψ₁, hUlim⟩ :=
    (isCompact_sphere (0 : Plane) 1).tendsto_subseq'
      (x := fun n => unitDir (U n)) hUunit.frequently
  have hus : ‖us‖ = 1 := mem_sphere_zero_iff_norm.mp husSet
  let U₁ : ℕ → ℤ × ℤ := fun n => U (ψ₁ n)
  let V₁ : ℕ → ℤ × ℤ := fun n => V (ψ₁ n)
  have hVunit₁ : ∀ᶠ n : ℕ in atTop,
      unitDir (V₁ n) ∈ Metric.sphere (0 : Plane) 1 := by
    simpa [V₁] using hψ₁.tendsto_atTop.eventually hVunit
  have hmin₂ : Tendsto (fun n => min (max |(U₁ n).1| |(U₁ n).2|)
      (max |(V₁ n).1| |(V₁ n).2|)) atTop atTop := by
    convert hmin₁.comp hψ₁.tendsto_atTop using 1
    rfl
  obtain ⟨vs, hvsSet, ψ₂, hψ₂, hVlim⟩ :=
    (isCompact_sphere (0 : Plane) 1).tendsto_subseq'
      (x := fun n => unitDir (V₁ n)) hVunit₁.frequently
  have hvs : ‖vs‖ = 1 := mem_sphere_zero_iff_norm.mp hvsSet
  let U₂ : ℕ → ℤ × ℤ := fun n => U₁ (ψ₂ n)
  let V₂ : ℕ → ℤ × ℤ := fun n => V₁ (ψ₂ n)
  have hmin₃ : Tendsto (fun n => min (max |(U₂ n).1| |(U₂ n).2|)
      (max |(V₂ n).1| |(V₂ n).2|)) atTop atTop := by
    convert hmin₂.comp hψ₂.tendsto_atTop using 1
    rfl
  obtain ⟨lam, hlamSet, ψ₃, hψ₃, hratioLim⟩ :=
    isCompact_Icc.tendsto_subseq' (x := fun n => ratio (ψ₁ (ψ₂ n)))
      (Filter.Eventually.of_forall fun n => hratioMem (ψ₁ (ψ₂ n))).frequently
  have hlam : lam ∈ Set.Icc (0 : ℝ) 1 := hlamSet
  let U₃ : ℕ → ℤ × ℤ := fun n => U₂ (ψ₃ n)
  let V₃ : ℕ → ℤ × ℤ := fun n => V₂ (ψ₃ n)
  have hmin₄ : Tendsto (fun n => min (max |(U₃ n).1| |(U₃ n).2|)
      (max |(V₃ n).1| |(V₃ n).2|)) atTop atTop := by
    convert hmin₃.comp hψ₃.tendsto_atTop using 1
    rfl
  have hprob₂ : ∀ n : ℕ,
      ε < P {ω | (0 : ℤ × ℤ) ∈ geoSet ω (U₁ n) (V₁ n)} := by
    intro n
    simpa [U₁, V₁, U, V] using hprob (ψ₁ n)
  have hprob₃ : ∀ n : ℕ,
      ε < P {ω | (0 : ℤ × ℤ) ∈ geoSet ω (U₂ n) (V₂ n)} := by
    intro n
    simpa [U₂, V₂] using hprob₂ (ψ₂ n)
  have hprob₄ : ∀ n : ℕ,
      ε < P {ω | (0 : ℤ × ℤ) ∈ geoSet ω (U₃ n) (V₃ n)} := by
    intro n
    simpa [U₃, V₃] using hprob₃ (ψ₃ n)
  have huDir : Tendsto (fun n => unitDir (U₃ n)) atTop (𝓝 us) := by
    convert hUlim.comp (hψ₂.tendsto_atTop.comp hψ₃.tendsto_atTop) using 1
    rfl
  have hvDir : Tendsto (fun n => unitDir (V₃ n)) atTop (𝓝 vs) := by
    convert hVlim.comp hψ₃.tendsto_atTop using 1
    rfl
  have hsequenceRatio : Tendsto (fun n => ratio (ψ₁ (ψ₂ (ψ₃ n)))) atTop (𝓝 lam) := by
    convert hratioLim using 1
    rfl
  have hminSwap : Tendsto (fun n => min (max |(V₃ n).1| |(V₃ n).2|)
      (max |(U₃ n).1| |(U₃ n).2|)) atTop atTop := by
    simpa [min_comm] using hmin₄
  have finish (hdecay : Tendsto
      (fun n => P {ω | (0 : ℤ × ℤ) ∈ geoSet ω (U₃ n) (V₃ n)}) atTop (𝓝 0)) : False := by
    have hsmall := ENNReal.tendsto_nhds_zero.mp hdecay ε hε
    obtain ⟨n, hn⟩ := (hsmall.and (Filter.Eventually.of_forall hprob₄)).exists
    exact (not_lt_of_ge hn.1) hn.2
  have hclassU := classifyEndpoint us hus
  have hclassV := classifyEndpoint vs hvs
  rcases hclassV with hdiffV | hsparseV | hactiveV
  · exact finish (hC26 P hP μ hμ U₃ V₃ hmin₄
      hvs hvDir (Or.inl hdiffV))
  · exact finish (hC26 P hP μ hμ U₃ V₃ hmin₄
      hvs hvDir (Or.inr hsparseV))
  · rcases hclassU with hdiffU | hsparseU | hactiveU
    · have hdecayRev := hC26 P hP μ hμ V₃ U₃ hminSwap
        hus huDir (Or.inl hdiffU)
      exact finish (by simpa only [geoSet_comm] using hdecayRev)
    · have hdecayRev := hC26 P hP μ hμ V₃ U₃ hminSwap
        hus huDir (Or.inr hsparseU)
      exact finish (by simpa only [geoSet_comm] using hdecayRev)
    · let pU : Plane := (μ.1 us)⁻¹ • us
      let pV : Plane := (μ.1 vs)⁻¹ • vs
      by_cases hdisj : ∀ r ∈ supportSet μ pU, -r ∉ supportSet μ pV
      · exact finish (hC29 P hP μ hμ U₃ V₃ hmin₄
          hus hvs huDir hvDir hactiveU hactiveV (by simpa [pU, pV] using hdisj))
      · have hshared : ∃ r ∈ supportSet μ pU, -r ∈ supportSet μ pV := by
          by_contra h
          push Not at h
          exact hdisj h
        by_cases heq : us = -vs
        · exact finish (hC31 P hP μ hμ U₃ V₃ hmin₄
            hus hvs huDir hvDir hactiveU hactiveV (Or.inl heq))
        · let a : ℕ → ℝ := fun n => ‖toPlane (U₃ n)‖
          let b : ℕ → ℝ := fun n => ‖toPlane (V₃ n)‖
          let r : ℕ → ℝ := fun n => a n / (a n + b n)
          have hrLim : Tendsto r atTop (𝓝 lam) := by
            simpa [r, a, b, U₃, V₃, U₂, V₂, U₁, V₁, U, V, ratio] using hsequenceRatio
          have hsupU₃ : Tendsto (fun n => max |(U₃ n).1| |(U₃ n).2|) atTop atTop :=
            tendsto_atTop_mono (fun n => min_le_left _ _) hmin₄
          have hsupV₃ : Tendsto (fun n => max |(V₃ n).1| |(V₃ n).2|) atTop atTop :=
            tendsto_atTop_mono (fun n => min_le_right _ _) hmin₄
          have haPos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
            filter_upwards [hsupU₃.eventually (eventually_ge_atTop (1 : ℤ))] with n hn
            have hne : U₃ n ≠ 0 := by
              intro hz
              simp [hz] at hn
            exact norm_pos_iff.mpr (toPlane_nezero hne)
          have hbPos : ∀ᶠ n : ℕ in atTop, 0 < b n := by
            filter_upwards [hsupV₃.eventually (eventually_ge_atTop (1 : ℤ))] with n hn
            have hne : V₃ n ≠ 0 := by
              intro hz
              simp [hz] at hn
            exact norm_pos_iff.mpr (toPlane_nezero hne)
          rcases eq_or_lt_of_le hlam.1 with hzero | hpositive
          · have hrZero : Tendsto r atTop (𝓝 0) := by simpa [hzero] using hrLim
            have hden : Tendsto (fun n => 1 - r n) atTop (𝓝 1) := by
              have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
                tendsto_const_nhds
              simpa only [sub_zero] using hconst.sub hrZero
            have hfrac : Tendsto (fun n => r n / (1 - r n)) atTop (𝓝 0) := by
              convert hrZero.div hden (by norm_num : (1 : ℝ) ≠ 0) using 1
              simp
            have heventual : ∀ᶠ n : ℕ in atTop, a n / b n = r n / (1 - r n) := by
              filter_upwards [haPos, hbPos] with n han hbn
              have hab : a n + b n ≠ 0 := ne_of_gt (add_pos han hbn)
              dsimp [r]
              field_simp [ne_of_gt hbn, hab]
              ring
            have hratioUV : Tendsto (fun n =>
                ‖toPlane (U₃ n)‖ / ‖toPlane (V₃ n)‖) atTop (𝓝 0) := by
              simpa [a, b] using hfrac.congr' (heventual.mono fun n hn => hn.symm)
            exact finish (hC31 P hP μ hμ U₃ V₃ hmin₄
              hus hvs huDir hvDir hactiveU hactiveV
              (Or.inr ⟨heq, hshared, hratioUV⟩))
          · rcases lt_or_eq_of_le hlam.2 with hless | hone
            · have hlamOpen : lam ∈ Ioo (0 : ℝ) 1 := ⟨hpositive, hless⟩
              exact finish (hC30 P hP μ hμ U₃ V₃ hmin₄
                hus hvs huDir hvDir heq hlamOpen hrLim hactiveU hactiveV hshared)
            · have hden : Tendsto r atTop (𝓝 1) := by simpa [hone] using hrLim
              have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
                tendsto_const_nhds
              have hcomp : Tendsto (fun n => 1 - r n) atTop (𝓝 0) := by
                simpa only [sub_self] using hconst.sub hden
              have hfrac : Tendsto (fun n => (1 - r n) / r n) atTop (𝓝 0) := by
                convert hcomp.div hden (by norm_num : (1 : ℝ) ≠ 0) using 1
                simp
              have heventual : ∀ᶠ n : ℕ in atTop,
                  b n / a n = (1 - r n) / r n := by
                filter_upwards [haPos, hbPos] with n han hbn
                have hab : a n + b n ≠ 0 := ne_of_gt (add_pos han hbn)
                dsimp [r]
                field_simp [ne_of_gt han, hab]
                ring
              have hratioVU : Tendsto (fun n =>
                  ‖toPlane (V₃ n)‖ / ‖toPlane (U₃ n)‖) atTop (𝓝 0) := by
                simpa [a, b] using hfrac.congr' (heventual.mono fun n hn => hn.symm)
              have hsharedSwap : ∃ r ∈ supportSet μ pV, -r ∈ supportSet μ pU := by
                rcases hshared with ⟨r, hrU, hrV⟩
                exact ⟨-r, hrV, by simpa using hrU⟩
              have hneSwap : vs ≠ -us := by
                intro hswap
                apply heq
                calc
                  us = -(-us) := by simp
                  _ = -vs := by rw [hswap]
              have hdecaySwap := hC31 P hP μ hμ V₃ U₃ hminSwap
                hvs hus hvDir huDir hactiveV hactiveU
                (Or.inr ⟨hneSwap, hsharedSwap, hratioVU⟩)
              exact finish (by simpa only [geoSet_comm] using hdecaySwap)

end AhlbergHoffman.A2.PartC
