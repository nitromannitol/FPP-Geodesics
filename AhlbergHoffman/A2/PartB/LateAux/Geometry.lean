/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coordinate inequalities for the two cases of the late-witness lemma

These are deterministic real-coordinate calculations for the two cases. In the diamond case, the first
gap is proved for `0 ≤ c ≤ 1/2`, containing the range
`0 < c ≤ sqrt(2) - 1` of the argument. Neither a shape theorem nor a geometric separation
statement is assumed in the arithmetic lemmas.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

/-- The first norm gap on the source annulus, before multiplication by the diamond constant. -/
theorem diamond_first_gap {c ε n zr zs yr ys : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hε : 0 ≤ ε) (hn : 0 ≤ n)
    (hzr : |zr - n| ≤ ε * n) (hzs : |zs| ≤ ε * n)
    (hyr : yr ≤ c * |ys| + ε * n)
    (hy : 10 * ε * n ≤ max |yr| |ys|) :
    min (7 - 10 * c) 8 * ε * n ≤
      (|zr - yr| + |zs - ys|) - (|zr| + |zs|) := by
  let t := ε * n
  have ht : 0 ≤ t := mul_nonneg hε hn
  change |zr - n| ≤ t at hzr
  change |zs| ≤ t at hzs
  change yr ≤ c * |ys| + t at hyr
  rw [mul_assoc] at hy ⊢
  change 10 * t ≤ max |yr| |ys| at hy
  change min (7 - 10 * c) 8 * t ≤ _
  have htarget := mul_le_mul_of_nonneg_right (min_le_left (7 - 10 * c) 8) ht
  have hs := abs_sub_abs_le_abs_sub ys zs
  rw [abs_sub_comm ys zs] at hs
  rcases le_total 0 yr with hyr0 | hyr0
  · have hr := abs_sub_abs_le_abs_sub zr yr
    rw [abs_of_nonneg hyr0] at hr
    have hlarge : 10 * t ≤ |ys| := by
      rcases le_max_iff.mp hy with hy | hy
      · rw [abs_of_nonneg hyr0] at hy
        have hmul := mul_le_mul_of_nonneg_right hc1 (abs_nonneg ys)
        linarith only [hy, hyr, hmul, ht]
      · exact hy
    have hmul := mul_le_mul_of_nonneg_left hlarge (by linarith only [hc1] : 0 ≤ 1 - c)
    nlinarith only [hr, hs, hzs, hyr, hmul, htarget]
  · have hzr0 : -t ≤ zr := by
      have h := (abs_le.mp hzr).1
      linarith only [h, hn]
    have hsmall : -t ≤ |zr - yr| - |zr| := by
      rcases le_total 0 zr with hz0 | hz0
      · rw [abs_of_nonneg hz0, abs_of_nonneg (sub_nonneg.mpr (hyr0.trans hz0))]
        linarith only [hyr0, ht]
      · rw [abs_of_nonpos hz0]
        linarith only [abs_nonneg (zr - yr), hzr0]
    have hbig : -yr - 2 * t ≤ |zr - yr| - |zr| := by
      rcases le_total 0 zr with hz0 | hz0
      · rw [abs_of_nonneg hz0, abs_of_nonneg (sub_nonneg.mpr (hyr0.trans hz0))]
        linarith only [ht]
      · rw [abs_of_nonpos hz0]
        linarith only [le_abs_self (zr - yr), hzr0]
    have htarget' : min (7 - 10 * c) 8 * t ≤ 7 * t := by
      nlinarith only [htarget, mul_nonneg hc0 ht]
    rcases le_max_iff.mp hy with hy | hy
    · rw [abs_of_nonpos hyr0] at hy
      linarith only [hbig, hy, abs_nonneg (zs - ys), hzs, htarget']
    · linarith only [hsmall, hs, hzs, hy, htarget']

/-- The second norm gap, comparing to the distance of the annulus point from zero. -/
theorem diamond_second_gap {c ε n zr zs yr ys : ℝ}
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hn : 0 ≤ n)
    (hzr : |zr - n| ≤ ε * n) (hzs : |zs| ≤ ε * n)
    (hyr : yr ≤ c * |ys| + ε * n) (hys : |ys| ≤ n / 2) :
    (1 - c - 4 * ε) * n ≤
      (|zr - yr| + |zs - ys|) - (|yr| + |ys|) := by
  have hz := (abs_le.mp hzr).1
  have hs := abs_sub_abs_le_abs_sub ys zs
  rw [abs_sub_comm ys zs] at hs
  have hr := le_abs_self (zr - yr)
  have hmul := mul_le_mul_of_nonneg_left hys hc
  rcases le_total 0 yr with hyr0 | hyr0
  · rw [abs_of_nonneg hyr0]
    nlinarith only [hz, hs, hr, hzs, hyr, hmul]
  · rw [abs_of_nonpos hyr0]
    nlinarith only [hz, hs, hr, hzs, mul_nonneg hc hn, mul_nonneg hε hn]

end AhlbergHoffman.A2.PartB.Late
