/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblyGlue2
public import AhlbergHoffman.A2.Shape.SymmetryAux

/-!
# The reflected frame for the upper reference

The upper-boundary half of the late-witness lemma uses the coordinates `(r, -s)` only for the sign of the
second coordinate: the half-lines and the annulus
estimates see only `r` and `|s|`, so no reflection of the probability law is involved.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

/-- The reflection `(r, s) ↦ (r, -s)` as a linear isometric equivalence. -/
noncomputable def reflIso : Plane ≃ₗᵢ[ℝ] Plane :=
  { reflL with
    invFun := reflL
    left_inv := fun x => reflL_reflL x
    right_inv := fun x => reflL_reflL x
    norm_map' := norm_reflL }

theorem reflIso_apply_zero (x : Plane) : (reflIso x) 0 = x 0 := by
  change (reflL x) 0 = x 0
  simp [reflL_apply]

theorem reflIso_apply_one (x : Plane) : (reflIso x) 1 = -x 1 := by
  change (reflL x) 1 = -x 1
  simp [reflL_apply]

end AhlbergHoffman.A2.PartB.Late
