/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Frames

/-! # Names for the one shared network frame

The inverse shear is re-exported from the common construction.
-/

public section

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

export AhlbergHoffman.Strict.R415.Deterministic.Slots
  (shearMap shearMap_zero shearMap_one shear_den_pos shearEquiv norm_shearMap_le
    norm_shearEquiv_symm_le_two geometry_s_lt_real networkFrame networkFrame_directionA
    networkFrame_directionB norm_networkFrame_le_two)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
