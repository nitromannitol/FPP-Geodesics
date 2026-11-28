/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Three.Planar
public import AhlbergHoffman.R418.Three.Main
public import AhlbergHoffman.R418.Three.Narrow

/-!
# The `three` lemma: three rays and narrow crossings

Root of `AhlbergHoffman/R418/Three/`:

* `Three.exists_pairEv`, `Three.exists_tripleEv`: if the selected rays fail to coalesce with
  positive probability, there are deterministic `a < b < c` such that with positive probability the
  selected rays from `(0, a)`, `(0, b)`, `(0, c)` are pairwise disjoint and stay in `{s > 0}`;
* `Three.ae_narrow`: on that event the gap between the first hits of `{s = N}`
  by the outer rays is `o(N)` along a subsequence, almost surely.
-/
