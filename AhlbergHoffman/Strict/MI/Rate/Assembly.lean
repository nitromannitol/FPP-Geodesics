/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Rate.GeodesicPolygon
public import AhlbergHoffman.Strict.MI.Rate.Rounding
import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Conditional assembly of the nonrandom mean rate

The hypotheses are: the three mean facts for passage times, their directional radial limit,
the length interface `MILength`, and the lower half of the asymmetric tail bound. In particular
no skeleton, polygon inclusion, or finite-scale mean estimate is assumed. Clipping and
concentration enter only through the asymmetric tail.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Rate

/-- Assembly from MI-A's mean/radial facts, length output, and asymmetric lower
tail. All skeleton, polygon, Carathéodory, rounding and optimization steps are
proved in this dependency branch. -/
theorem miMean_of_miLength_and_asymmetric_lower_tail
    {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (μ : PlaneNorm) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hadd : ∀ x y : ℤ × ℤ, meanPassageTime P (x + y) ≤ meanPassageTime P x + meanPassageTime P y)
    (hupper : ∀ z : ℤ × ℤ, meanPassageTime P z ≤ meanWeight F * latticeL1 z)
    (hlower : ∀ z : ℤ × ℤ, μ.1 (toPlane z) ≤ meanPassageTime P z)
    (hradial : ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ => (passageTime ω 0 (N • z) : ℝ) / N) atTop (𝓝 (μ.1 (toPlane z))))
    (hLength : MILength P F μ p)
    (htail : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z : ℤ × ℤ, z ≠ 0 →
      P {ω | (passageTime ω 0 z : ℝ) < meanPassageTime P z - C * latticeL1 z ^ chi1 p} ≤
        ENNReal.ofReal (C * Real.exp (-c * latticeL1 z ^ (1 / 4 : ℝ)))) :
    MIMean P μ p := by
  obtain ⟨ε, cCheap, Ccheap, Cℓ, cLen, Clen, hε, _, _, _, _, _, M₀, _, γ, hγ, _, _, hlen, _⟩ := hLength
  obtain ⟨C, c, hC, hc, htail⟩ := htail
  have hm : 0 ≤ meanWeight F := integral_nonneg (fun t => NNReal.coe_nonneg t)
  let m := meanWeight F
  let A := (2 * m / ε) * (C * 2 ^ chi1 p + 2 * m)
  have hA : 0 ≤ A := by dsimp [A, m]; positivity
  have hscales := eventually_good_skeleton_scales (meanPassageTime P) hp₂ hC hc htail
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hscales
  have hzero : meanPassageTime P 0 = 0 := by simp [meanPassageTime, AhlbergHoffman.Shape.passageTime_self]
  let D := A + (6 * m) * ((r₀ : ℝ) + 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D + 1, by positivity, fun z => ⟨sub_nonneg.2 (hlower z), ?_⟩⟩
  have hbound : meanPassageTime P z - μ.1 (toPlane z) ≤ D * (1 + latticeL1 z) ^ chi p := by
    apply bound_of_all_integer_scales hp (latticeL1_nonneg z) hA (show 0 ≤ 6 * m by positivity) r₀
    intro r hrr₀ hr1
    by_cases hz : z = 0
    · subst z
      rw [hzero, AhlbergHoffman.Shape.toPlane_zero, map_zero, sub_self]
      have hL0 : latticeL1 0 = 0 := by simp [latticeL1, planeL1, toPlane]
      rw [hL0]
      positivity
    · obtain ⟨hr, hsingle, hbase⟩ := hr₀ r hrr₀
      have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
      have hE : 0 ≤ A * latticeL1 z * (r : ℝ) ^ (-gamma0 p) := mul_nonneg
        (mul_nonneg hA (latticeL1_nonneg z)) (Real.rpow_nonneg hrpos.le _)
      have ht : 0 < μ.1 (toPlane z) + A * latticeL1 z * (r : ℝ) ^ (-gamma0 p) :=
        add_pos_of_pos_of_nonneg (norm_pos_of_lattice_ne_zero μ hz) hE
      have hpoly := selected_geodesic_polygon hP μ (meanPassageTime P) hp₂ hm hε hC hlower hupper
        (γ ⟨⊤, le_top⟩) (fun z => (hγ _ z).2) z hz (hradial z) (hlen z hz) hr hsingle
        (show 0 ≤ (c / 2) * (r : ℝ) ^ (1 / 4 : ℝ) by positivity)
        (hbase.trans (Real.exp_lt_one_iff.mpr (by norm_num)))
      have hgS : ∀ y ∈ displacementSphere r, 0 < meanPassageTime P y := by
        intro y hy
        have hy0 : y ≠ 0 := by
          intro heq
          have hh := (mem_displacementSphere_iff hr y).1 hy
          simp [heq, latticeLinf] at hh
          omega
        exact (norm_pos_of_lattice_ne_zero μ hy0).trans_le (hlower y)
      have hround := cost_le_of_mem_polygon (displacementSphere r) (meanPassageTime P) hzero hadd hgS
        hm hrpos.le hupper (fun y hy => (latticeL1_mem_displacementSphere hr hy).2) ht z hpoly
      have hrelax : A * latticeL1 z * (r : ℝ) ^ (-gamma0 p) ≤
          A * (1 + latticeL1 z) * (r : ℝ) ^ (-gamma0 p) := by
        apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hrpos.le _)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hA
      dsimp [A, m] at hround hrelax ⊢
      linarith only [hround, hrelax]
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg (by linarith only [latticeL1_nonneg z]) _))

/-- The same assembly with exactly the result type of MI-A's
`MI.exists_asymmetric_tails` as its tail premise. -/
theorem miMean_of_miLength_and_asymmetric_tails
    {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (μ : PlaneNorm) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hadd : ∀ x y : ℤ × ℤ, meanPassageTime P (x + y) ≤ meanPassageTime P x + meanPassageTime P y)
    (hupper : ∀ z : ℤ × ℤ, meanPassageTime P z ≤ meanWeight F * latticeL1 z)
    (hlower : ∀ z : ℤ × ℤ, μ.1 (toPlane z) ≤ meanPassageTime P z)
    (hradial : ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ => (passageTime ω 0 (N • z) : ℝ) / N) atTop (𝓝 (μ.1 (toPlane z))))
    (hLength : MILength P F μ p)
    (htail : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z : ℤ × ℤ, z ≠ 0 →
      P {ω | (passageTime ω 0 z : ℝ) < meanPassageTime P z - C * latticeL1 z ^ chi1 p} ≤
        ENNReal.ofReal (C * Real.exp (-c * latticeL1 z ^ (1 / 4 : ℝ))) ∧
      P {ω | meanPassageTime P z + C * latticeL1 z ^ chi1 p < (passageTime ω 0 z : ℝ)} ≤
        ENNReal.ofReal (C * latticeL1 z ^ (-gamma0 p))) :
    MIMean P μ p := by
  apply miMean_of_miLength_and_asymmetric_lower_tail hP μ hp hp₂ hadd hupper hlower hradial hLength
  obtain ⟨C, c, hC, hc, htail⟩ := htail
  exact ⟨C, c, hC, hc, fun z hz => (htail z hz).1⟩

end AhlbergHoffman.Strict.Rate
