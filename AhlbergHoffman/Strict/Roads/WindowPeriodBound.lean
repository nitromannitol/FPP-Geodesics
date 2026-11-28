/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.WindowDefect
public import AhlbergHoffman.Strict.Roads.WindowClock

/-! # A finite side is paid for by periods -1 through 200

The extra half-period
at each end contains the complete edges in the record. A bound on each
edge's nominal duration places them inside the actual first period cuts.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem recordWalk_defect_le_sum_periodDefect {P : Measure Config} [IsProbabilityMeasure P]
    {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (R : AdmissibleRoad P n frame d r U)
    (q : Config × (U.Index → U.Sample))
    (hB : ∀ k, B q.1 0 ((R.rule q).1.1 (k + 1)) - B q.1 0 ((R.rule q).1.1 k) ≤
      (q.1 ⟨s((R.rule q).1.1 k, (R.rule q).1.1 (k + 1)), (R.rule q).2.1 k⟩ : ℝ))
    {a b δ : ℝ} (hab : a ≤ b)
    (hstep : ∀ k : ℤ, (R.rule q).1.2 (k+1) - (R.rule q).1.2 k ≤ δ)
    {i j : ℤ} (hij : i ≤ j) (hleft : (i : ℝ) ≤ a - δ)
    (hright : b + δ < (j : ℝ) + 1) :
    walkDefect B q.1 (recordWalk (R.rule q) a b).walk ≤
      ∑ k ∈ Finset.Icc i j, periodDefect B R q k := by
  let l := ⌊cutParameter (R.rule q) a⌋
  let t := ⌈lastParameter (R.rule q) b⌉
  have hlt : l ≤ t := (Int.floor_mono (cutParameter_le_lastParameter (R.rule q) hab)).trans
    (Int.floor_le_ceil _)
  have hNt : l + ((t-l).toNat : ℤ) = t := by
    have hh := Int.toNat_of_nonneg (show 0 ≤ t-l by omega)
    omega
  change walkDefect B q.1 (occurrenceWalk (R.rule q) l (t-l).toNat) ≤ _
  rw [occurrenceWalk_defect, hNt]
  apply intervalDefect_le_sum_periodDefect B R q hB hij (by exact_mod_cast hlt)
  · apply (cutParameter_le_iff (R.rule q) _ _).mpr
    exact hleft.trans (clock_bounds_of_rounded_cuts (R.rule q) hstep le_rfl hlt).1
  · have ht := (clock_bounds_of_rounded_cuts (R.rule q) hstep hlt le_rfl).2
    apply ((lt_cutParameter_iff (R.rule q) (j+1) t).mpr ?_).le
    exact ht.trans_lt hright

theorem sideRecord_defect_le_sum_periodDefect {P : Measure Config} [IsProbabilityMeasure P]
    {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (R : AdmissibleRoad P n frame d r U)
    (q : Config × (U.Index → U.Sample))
    (hB : ∀ k, B q.1 0 ((R.rule q).1.1 (k + 1)) - B q.1 0 ((R.rule q).1.1 k) ≤
      (q.1 ⟨s((R.rule q).1.1 k, (R.rule q).1.1 (k + 1)), (R.rule q).2.1 k⟩ : ℝ))
    {δ : ℝ} (hδ : δ < 1/2)
    (hstep : ∀ k : ℤ, (R.rule q).1.2 (k+1) - (R.rule q).1.2 k ≤ δ) :
    walkDefect B q.1 (recordWalk (R.rule q) (-1/2) (200+1/2)).walk ≤
      ∑ k ∈ Finset.Icc (-1) 200, periodDefect B R q k := by
  exact recordWalk_defect_le_sum_periodDefect B R q hB (by norm_num) hstep (by norm_num)
    (by norm_num; linarith only [hδ]) (by norm_num; linarith only [hδ])

end AhlbergHoffman.Strict.Roads
