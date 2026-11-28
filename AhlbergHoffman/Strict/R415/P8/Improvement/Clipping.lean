/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AhlbergHoffman.Strict.R415.P7.Links.DyadicMenu
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-! # Clipping transfer from a link to the physical primary minimum

`MatchedCap` is the per-law predicate, an explicit hypothesis here.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.P8

def clip (J M x : ℝ) : ℝ := max (-J) (min x M)

theorem monotone_clip (J M : ℝ) : Monotone (clip J M) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem abs_clip_sub_clip_le (J M x y : ℝ) : |clip J M x - clip J M y| ≤ |x - y| := by
  have hh : LipschitzWith 1 (clip J M) :=
    (LipschitzWith.id.min_const M).const_max (-J)
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hh.dist_le_mul x y

theorem clip_min_le_link_add_abs_error (M B X E : ℝ) :
    clip M M (min B (X + E)) ≤ clip M M X + |E| := by
  have hmono := monotone_clip M M (min_le_right B (X + E))
  have hlip := (le_abs_self _).trans (abs_clip_sub_clip_le M M (X + E) X)
  rw [add_sub_cancel_left] at hlip
  linarith only [hmono, hlip]

theorem integrable_clip {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z Q) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (fun ω => clip M M (Z ω)) Q := by
  apply (integrable_const M).mono' ((aemeasurable_const.max
    (hZ.aemeasurable.min aemeasurable_const)).aestronglyMeasurable)
  filter_upwards [] with ω
  change |max (-M) (min (Z ω) M)| ≤ M
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith only [hM]) (min_le_right _ _)⟩

theorem integral_clip_min_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    {B X E : Ω → ℝ} (hB : AEStronglyMeasurable B Q) (hX : AEStronglyMeasurable X Q)
    (hE : Integrable E Q) {M : ℝ} (hM : 0 ≤ M) :
    (∫ ω, clip M M (min (B ω) (X ω + E ω)) ∂Q) ≤
      (∫ ω, clip M M (X ω) ∂Q) + ∫ ω, |E ω| ∂Q := by
  have hZi := integrable_clip ((hB.aemeasurable.min (hX.aemeasurable.add hE.aemeasurable)).aestronglyMeasurable) hM
  have hXi := integrable_clip hX hM
  calc
    _ ≤ ∫ ω, clip M M (X ω) + |E ω| ∂Q :=
      integral_mono hZi (hXi.add hE.abs) (fun ω => clip_min_le_link_add_abs_error M _ _ _)
    _ = _ := integral_add hXi hE.abs

end AhlbergHoffman.Strict.R415.P8
