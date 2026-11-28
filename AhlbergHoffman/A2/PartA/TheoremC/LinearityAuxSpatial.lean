/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.LinearityAuxEstimates

/-!
# The spatial estimate from the two line limits

The floor of the transverse coordinate gives a lattice point on the test line.
The two-point segment estimate controls the increment from that point, while the
finite-cutoff line estimate controls its error uniformly in the original box.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem theoremC_linear_of_quotient_tendsto
    {ω : Config} {a b : Plane →L[ℝ] ℝ} {w : Z2}
    (hw : 0 < b (toPlane w) - a (toPlane w)) {g : ℕ → Z2}
    (hg : IsRay ω g) (hseg : theoremCSegment ω a b g) {c : ℝ}
    (hline : ∀ positive : Bool, Tendsto (theoremCQuotient ω g w positive) atTop (𝓝 c)) :
    BusemannLinearTo ω g (theoremCSlope a b w c) := by
  let δ : Plane →L[ℝ] ℝ := b - a
  let d : ℝ := δ (toPlane w)
  have hd : 0 < d := hw
  let C : ℝ := ‖δ‖ / d
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) hd.le
  let t : ℝ := (c - a (toPlane w)) / d
  let r : Plane →L[ℝ] ℝ := theoremCSlope a b w c
  have hr : r = a + t • δ := rfl
  have hrw : r (toPlane w) = c := theoremC_slope_eval hw c
  have hB := theoremC_isBusemann hg
  refine ⟨theoremCBusemann ω g, hB, R418.asympLinearTo_of_bound ?_⟩
  intro ε hε
  let η : ℝ := ε / (2 * (C + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hcoef : η * C + η ≤ ε := by
    have hηeq : η * (2 * (C + 1)) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith only [hηeq, hη.le, hC]
  obtain ⟨K, hK0, hK⟩ := theoremC_line_error_bound hline hη
  obtain ⟨R, hR⟩ := exists_nat_ge (max 1 ((2 * C + 1) * ‖toPlane w‖))
  have hR1 : 1 ≤ (R : ℝ) := (le_max_left _ _).trans hR
  have hRw : (2 * C + 1) * ‖toPlane w‖ ≤ (R : ℝ) := (le_max_right _ _).trans hR
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hseg R η hη)
  refine ⟨η * (N + 1 : ℕ) + η + K + d + |t| * d, fun z => ?_⟩
  let n : ℕ := max (N + 1) (Shape.supNorm z)
  have hnN : N ≤ n := (Nat.le_succ N).trans (le_max_left _ _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  have hzn : (Shape.supNorm z : ℝ) ≤ n := by exact_mod_cast (le_max_right (N + 1) (Shape.supNorm z))
  have hnorm : ‖toPlane z‖ ≤ 2 * n :=
    (R418.norm_toPlane_le_two_mul_supNorm z).trans (by linarith only [hzn])
  have hnupper : (n : ℝ) ≤ (N + 1 : ℕ) + ‖toPlane z‖ := by
    have hmax : (n : ℝ) ≤ (N + 1 : ℕ) + (Shape.supNorm z : ℝ) := by
      have hmaxNat : n ≤ (N + 1) + Shape.supNorm z := by dsimp [n]; omega
      exact_mod_cast hmaxNat
    linarith only [hmax, Shape.supNorm_le_norm_toPlane z]
  let k : ℤ := ⌊δ (toPlane z) / d⌋
  obtain ⟨hres0, hresd, hk⟩ := theoremC_floor_remainder hd z
  change 0 ≤ δ (toPlane (z - k • w)) at hres0
  change δ (toPlane (z - k • w)) < d at hresd
  change |(k : ℝ)| ≤ C * ‖toPlane z‖ + 1 at hk
  have hkn : |(k : ℝ)| ≤ (2 * C + 1) * n := by
    have hmul := mul_le_mul_of_nonneg_left hnorm hC
    nlinarith only [hk, hmul, hn1]
  have hkw : ‖toPlane (k • w)‖ ≤ (R : ℝ) * n := by
    rw [R418.toPlane_zsmul, norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_right hkn (norm_nonneg (toPlane w))
    have hmul' := mul_le_mul_of_nonneg_right hRw (Nat.cast_nonneg (α := ℝ) n)
    nlinarith only [hmul, hmul']
  have hzbox : |(z.1 : ℝ)| ≤ (R : ℝ) * n ∧ |(z.2 : ℝ)| ≤ (R : ℝ) * n := by
    have hz1 : |(z.1 : ℝ)| ≤ (Shape.supNorm z : ℝ) := by
      rw [Shape.supNorm, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
      exact le_max_left _ _
    have hz2 : |(z.2 : ℝ)| ≤ (Shape.supNorm z : ℝ) := by
      rw [Shape.supNorm, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
      exact le_max_right _ _
    have hnR := mul_le_mul_of_nonneg_right hR1 (Nat.cast_nonneg (α := ℝ) n)
    constructor <;> nlinarith only [hz1, hz2, hzn, hnR]
  have hkwbox : |((k • w).1 : ℝ)| ≤ (R : ℝ) * n ∧
      |((k • w).2 : ℝ)| ≤ (R : ℝ) * n :=
    ⟨(Shape.abs_fst_le_norm_toPlane _).trans hkw,
      (Shape.abs_snd_le_norm_toPlane _).trans hkw⟩
  have hpair := hN n hnN _ hB (k • w) z hkwbox hzbox
  have hab : a (toPlane (z - k • w)) ≤ b (toPlane (z - k • w)) := by
    change 0 ≤ b (toPlane (z - k • w)) - a (toPlane (z - k • w)) at hres0
    linarith only [hres0]
  rw [min_eq_left hab, max_eq_right hab] at hpair
  have hinc : |theoremCBusemann ω g (k • w) z - a (toPlane (z - k • w))| ≤ d + η * n := by
    rw [abs_le]
    change b (toPlane (z - k • w)) - a (toPlane (z - k • w)) < d at hresd
    constructor <;> linarith only [hpair.1, hpair.2, hresd, hd]
  have hrt : |t * δ (toPlane (z - k • w))| ≤ |t| * d := by
    rw [abs_mul, abs_of_nonneg hres0]
    exact mul_le_mul_of_nonneg_left hresd.le (abs_nonneg t)
  have hrline : r (toPlane (k • w)) = (k : ℝ) * c := by
    rw [R418.toPlane_zsmul, map_smul, smul_eq_mul, hrw]
  have herrline : |theoremCBusemann ω g 0 (k • w) - r (toPlane (k • w))| ≤
      η * |(k : ℝ)| + K := by rw [hrline]; exact hK k
  have hsplit : theoremCBusemann ω g 0 z - r (toPlane z) =
      (theoremCBusemann ω g 0 (k • w) - r (toPlane (k • w))) +
        (theoremCBusemann ω g (k • w) z - a (toPlane (z - k • w))) -
          t * δ (toPlane (z - k • w)) := by
    rw [R418.isBusemann_add hB 0 (k • w) z]
    have hrsub : r (toPlane z) - r (toPlane (k • w)) =
        a (toPlane (z - k • w)) + t * δ (toPlane (z - k • w)) := by
      rw [← map_sub, ← R418.toPlane_sub, hr, add_apply, smul_apply, smul_eq_mul]
    linarith only [hrsub]
  have htri : |theoremCBusemann ω g 0 z - r (toPlane z)| ≤
      |theoremCBusemann ω g 0 (k • w) - r (toPlane (k • w))| +
        |theoremCBusemann ω g (k • w) z - a (toPlane (z - k • w))| +
          |t * δ (toPlane (z - k • w))| := by
    rw [hsplit]
    have hsum := abs_add_le
      (theoremCBusemann ω g 0 (k • w) - r (toPlane (k • w)))
      (theoremCBusemann ω g (k • w) z - a (toPlane (z - k • w)))
    exact (abs_sub _ _).trans (by linarith only [hsum])
  have hlineupper := mul_le_mul_of_nonneg_left hk hη.le
  have hnupper' := mul_le_mul_of_nonneg_left hnupper hη.le
  have hcoef' := mul_le_mul_of_nonneg_right hcoef (norm_nonneg (toPlane z))
  change |theoremCBusemann ω g 0 z - r (toPlane z)| ≤ _
  nlinarith only [htri, herrline, hinc, hrt, hlineupper, hnupper', hcoef']

end AhlbergHoffman.A2.PartA
