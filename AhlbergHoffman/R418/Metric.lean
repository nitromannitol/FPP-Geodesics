/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Metric.PathEdges
public import AhlbergHoffman.R418.Metric.Tie
public import AhlbergHoffman.R418.Metric.Unique
public import AhlbergHoffman.R418.Metric.Moving
public import AhlbergHoffman.R418.Metric.Box
public import AhlbergHoffman.R418.Metric.Symmetry

/-!
# The `metric` lemma

Root of `AhlbergHoffman/R418/Metric/`: positivity and uniqueness of geodesics (`Metric.Unique`),
the moving-root estimate (`Metric.Moving`), and the uniform and box shape estimates,
ergodicity of the lattice action and integrability of passage times (`Metric.Box`), finite
metric balls and the quarter-turn symmetry of the shape norm (`Metric.Symmetry`).
-/

public section
