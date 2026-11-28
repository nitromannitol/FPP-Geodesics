/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Stability.Consistency
public import AhlbergHoffman.R418.Stability.Raise

/-!
# The `stability` lemma: consistency and stability of the extremes

Root of `AhlbergHoffman/R418/Stability/`:

* `Trap.upper_suffix`: the suffix of `G⁺(x)` from any of its vertices `y` is `G⁺(y)`, so selected
  rays that meet coalesce (`Trap.coalesce_of_meet`);
* `Trap.upper_raise`, `Trap.upper_raise_finset`: increasing the weights of finitely many edges off
  `G⁺(x)` does not change `G⁺(x)`, when every intermediate environment is regular.
-/
