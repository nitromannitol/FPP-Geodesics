/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.Faces.Obligations.Order.VariationAux

/-!
# Equation `eq:variation`, list form
Part II, Lemma 4.1 and (4.1) (eq:variation); Part II, Section 5.2; Part IV, (5.1).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Equation `eq:variation`, list form** (Part II, Lemma 4.1 and (4.1)). On a metric configuration, for
a collection of represented ends with Busemann functions `B i`, the cyclic variation `V_C(x, y)` of the values
`B i x y` over counterclockwise lists of distinct ends is at most `4 T(x, y)`. -/
theorem cyclicVariation_le_four_mul (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i)) (x y : ℤ × ℤ) :
    cyclicVariation H B x y ≤ ENNReal.ofReal (4 * (passageTime ω x y : ℝ)) := by
  refine iSup₂_le fun l hl => ENNReal.ofReal_le_ofReal ?_
  have hg : ∀ i : Fin l.length, (fun n => H (l.get i) 0 n) ∈ rays ω (H (l.get i) 0 0) := fun i => by
    rw [(hH (l.get i)).apply_zero 0]
    exact (hH (l.get i)).mem_rays 0
  have hccw : ∀ i j m : Fin l.length, i < j → j < m →
      EndsCCW (H (l.get i) 0) (H (l.get j) 0) (H (l.get m) 0) := fun i j m hij hjm => by
    have h := hl.endsCCW (i := i.val) (j := j.val) (k := m.val) hij hjm (by simp)
    simpa using h
  have hmain := AhlbergHoffman.A2.PartA.sum_abs_busemann_sub_le hω
    (g := fun i : Fin l.length => H (l.get i) 0) (B := fun i : Fin l.length => B (l.get i))
    hg hccw (fun i => hB (l.get i)) x y
  rw [variationAux_zip_rotate_sum l (fun a b' => |B b' x y - B a x y|)]
  exact hmain

end AhlbergHoffman.A2.Faces
