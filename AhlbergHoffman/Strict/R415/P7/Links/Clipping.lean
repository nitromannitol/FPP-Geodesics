/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # The asymmetric clipping function

The lower cap controls
negative replacements; only the upper cap enters the exceptional-piece
loss coefficient. No positive-tail uniform integrability is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.P7

def clip (J M x : ℝ) : ℝ := max (-J) (min x M)

theorem neg_lower_cap_le_clip (J M x : ℝ) : -J ≤ clip J M x := le_max_left _ _

theorem clip_le_upper_cap {J M : ℝ} (hJ : 0 ≤ J) (hM : 0 ≤ M) (x : ℝ) : clip J M x ≤ M :=
  max_le (by linarith only [hJ,hM]) (min_le_right _ _)

theorem clip_le_of_lower_bound {J M x : ℝ} (hx : -J ≤ x) : clip J M x ≤ x :=
  max_le hx (min_le_left _ _)

theorem abs_clip_le {J M : ℝ} (hJ : 0 ≤ J) (hM : 0 ≤ M) (x : ℝ) :
    |clip J M x| ≤ max J M := by
  apply abs_le.mpr
  exact ⟨(neg_le_neg (le_max_left J M)).trans (neg_lower_cap_le_clip J M x),
    (clip_le_upper_cap hJ hM x).trans (le_max_right J M)⟩

theorem measurable_clip (J M : ℝ) : Measurable (clip J M) :=
  measurable_const.max (measurable_id.min measurable_const)

end AhlbergHoffman.Strict.R415.P7
