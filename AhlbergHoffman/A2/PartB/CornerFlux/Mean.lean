/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Mean.Ratio
public import AhlbergHoffman.A2.PartB.CornerFlux.Mean.UI
public import AhlbergHoffman.A2.PartB.CornerFlux.Mean.Vitali

/-!
# The mean increment of a canonical Busemann cocycle

For a measurable, stationary cocycle `B` which is almost surely the Busemann function of the
canonical ray family of slope `r` and is dominated by the passage time, `E B(0, z) = r(z)`.
The proof: cocycle and covariance give `E B(0, n z) = n E B(0, z)`; the ratios `B(0, n z) / n`
converge almost surely to `r(z)` and are bounded in `L^{2+ε}`, so their means converge (Vitali).
The `L^{2+ε}` bound follows from `hP` and domination.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

theorem integral_canonicalBusemann_eq_slope
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → Vertex → Ray} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (B : Config → Cocycle)
    (hB : ∀ᵐ ω ∂P, IsBusemann ω (G ω 0) (B ω))
    (hdom : ∀ᵐ ω ∂P, ∀ x y, |B ω x y| ≤ (passageTime ω x y : ℝ))
    (hmeas : ∀ x y, Measurable (fun ω => B ω x y))
    (hcov : ∀ z, ∀ᵐ ω ∂P, ∀ x y,
      B (latticeShift z ω) x y = B ω (x+z) (y+z)) :
    ∀ z : Vertex, ∫ ω, B ω 0 z ∂P = r (toPlane z) := by
  intro z
  have hmp : ∀ w : Vertex, MeasurePreserving (latticeShift w) P P := hP.ergodic.1
  -- integrability of the increments
  have hint : ∀ x y, Integrable (fun ω => B ω x y) P := fun x y => by
    refine (integrable_passageTime_of_moment' hP.moment x y).mono'
      (hmeas x y).aestronglyMeasurable ?_
    filter_upwards [hdom] with ω hω
    rw [Real.norm_eq_abs]; exact hω x y
  -- shift invariance of the mean
  have hshift : ∀ w : Vertex, ∫ ω, B (latticeShift w ω) 0 z ∂P = ∫ ω, B ω 0 z ∂P := by
    intro w
    have h : ∫ y, B y 0 z ∂(Measure.map (latticeShift w) P) =
        ∫ ω, B (latticeShift w ω) 0 z ∂P :=
      integral_map (hmp w).measurable.aemeasurable (hmeas 0 z).aestronglyMeasurable
    rw [(hmp w).map_eq] at h
    exact h.symm
  have hstep : ∀ k : ℕ, ∫ ω, B ω 0 (((k + 1 : ℕ) : ℤ) • z) ∂P =
      ∫ ω, B ω 0 ((k : ℤ) • z) ∂P + ∫ ω, B ω 0 z ∂P := by
    intro k
    have e1 : ((k + 1 : ℕ) : ℤ) • z = z + (k : ℤ) • z := by
      push_cast; rw [add_smul, one_smul, add_comm]
    have hae : ∀ᵐ ω ∂P, B ω 0 (((k + 1 : ℕ) : ℤ) • z) =
        B ω 0 ((k : ℤ) • z) + B (latticeShift ((k : ℤ) • z) ω) 0 z := by
      filter_upwards [hB, hcov ((k : ℤ) • z)] with ω hω hc
      rw [hc 0 z, Mean.busemann_add hω 0 ((k : ℤ) • z) (((k + 1 : ℕ) : ℤ) • z), zero_add, ← e1]
    have hi2 : Integrable (fun ω => B (latticeShift ((k : ℤ) • z) ω) 0 z) P :=
      (hmp _).integrable_comp_of_integrable (hint 0 z)
    rw [integral_congr_ae hae, integral_add (hint 0 ((k : ℤ) • z)) hi2, hshift]
  have hn : ∀ n : ℕ, ∫ ω, B ω 0 ((n : ℤ) • z) ∂P = n * ∫ ω, B ω 0 z ∂P := by
    intro n
    induction n with
    | zero =>
      have : ∀ᵐ ω ∂P, B ω 0 (((0 : ℕ) : ℤ) • z) = 0 := by
        filter_upwards [hB] with ω hω
        simpa using Mean.busemann_self hω 0
      rw [integral_congr_ae this]; simp
    | succ k ih => rw [hstep, ih]; push_cast; ring
  obtain ⟨ε, hε, A, hA, hb⟩ := busemann_ratio_eLpNorm_le P hP B hdom hmeas z
  have hq1 : 1 < ENNReal.ofReal (2 + ε) := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hf : ∀ n : ℕ, AEStronglyMeasurable (fun ω => B ω 0 ((n : ℤ) • z) / (n : ℝ)) P :=
    fun n => ((hmeas 0 ((n : ℤ) • z)).div_const _).aestronglyMeasurable
  have hb' : ∀ n : ℕ, eLpNorm (fun ω => B ω 0 ((n : ℤ) • z) / (n : ℝ))
      (ENNReal.ofReal (2 + ε)) P ≤ A := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · exact hb n hpos
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => B ω 0 ((n : ℤ) • z) / (n : ℝ)) atTop
      (𝓝 (r (toPlane z))) := by
    filter_upwards [hB, hG.2] with ω h1 h2
    exact Mean.ratio_tendsto h1 h2 z
  have hV := Mean.tendsto_integral_of_bdd_Lp hq1 ENNReal.ofReal_ne_top A hA hf hb' _ hlim
  have hconst : Tendsto (fun n : ℕ => ∫ ω, B ω 0 ((n : ℤ) • z) / (n : ℝ) ∂P) atTop
      (𝓝 (∫ ω, B ω 0 z ∂P)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hpos
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [integral_div, hn n]
    field_simp
  exact tendsto_nhds_unique hconst hV

end AhlbergHoffman.A2.PartB.CornerFlux
