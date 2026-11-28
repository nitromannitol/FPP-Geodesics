/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Threshold
public import Mathlib.Analysis.Convex.Extreme
import AhlbergHoffman.Strict.Roads.Geometry
import Mathlib.Tactic

/-! # Template orientations: the mirror construction

The link coordinates of an orientation are `Links.coordinates`; the extraction is applied
separately to every link template.

A template of orientation `o` (`Links.templateOrientation a = a % 2`) extracts toward the
flat endpoint `orientEnd f o` (`a` for `o = 0`, `b` for `o = 1`) in the link frame:
the plan frame `φ` with its coordinates permuted by `o`, so
that the column coordinate of the template is coordinate `0`, as in `Links.coordinates`
(`(y o − s y (1−o), y (1−o))`). The permutation preserves the sup norm, so cuts and pieces do
not depend on it; access's sites stay in the plan frame.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

variable {μ : PlaneNorm}

/-- The flat endpoint of orientation `o`: `a` for `0`, `b` for `1`. -/
def orientEnd (f : FlatFace μ) (o : Fin 2) : Plane := if o = 0 then f.a else f.b

theorem norm_orientEnd (f : FlatFace μ) (o : Fin 2) : μ.1 (orientEnd f o) = 1 := by
  unfold orientEnd; split_ifs
  · exact f.norm_a
  · exact f.norm_b

theorem h_orientEnd (f : FlatFace μ) (o : Fin 2) : f.h (orientEnd f o) = 1 := by
  unfold orientEnd; split_ifs
  · exact (Roads.face_form_endpoints f).1
  · exact (Roads.face_form_endpoints f).2

end AhlbergHoffman.Strict.R415.Recipes.Extraction
