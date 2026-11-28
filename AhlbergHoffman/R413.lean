/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Chunk.Corner
public import AhlbergHoffman.R413.Chunk.Count
public import AhlbergHoffman.R413.Chunk.Decomp
public import AhlbergHoffman.R413.Chunk.Greedy
public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.R413.Chunk.Witness
public import AhlbergHoffman.R413.Corner
public import AhlbergHoffman.R413.Fast.Bounds
public import AhlbergHoffman.R413.Fast.Chain
public import AhlbergHoffman.R413.Fast.Conn
public import AhlbergHoffman.R413.Fast.Geometry
public import AhlbergHoffman.R413.Fast.Lemma5
public import AhlbergHoffman.R413.Fast.Sites
public import AhlbergHoffman.R413.Fast.Trial
public import AhlbergHoffman.R413.Glue.Events
public import AhlbergHoffman.R413.Glue.Scales
public import AhlbergHoffman.R413.GoodScale
public import AhlbergHoffman.R413.Grid.Arith
public import AhlbergHoffman.R413.Grid.Cell
public import AhlbergHoffman.R413.Grid.Chain
public import AhlbergHoffman.R413.Grid.Cover
public import AhlbergHoffman.R413.Grid.Entrance
public import AhlbergHoffman.R413.Grid.Hyp
public import AhlbergHoffman.R413.Grid.Lemma7
public import AhlbergHoffman.R413.Grid.Lemma8Det
public import AhlbergHoffman.R413.Grid.Lemma8
public import AhlbergHoffman.R413.Local.Events
public import AhlbergHoffman.R413.Local.Percolation
public import AhlbergHoffman.R413.Local.Trim
public import AhlbergHoffman.R413.Lowering.ChiSquare
public import AhlbergHoffman.R413.Lowering.Coupling
public import AhlbergHoffman.R413.Lowering.Density
public import AhlbergHoffman.R413.Lowering.HighEdges
public import AhlbergHoffman.R413.Lowering.Lemma6
public import AhlbergHoffman.R413.Lowering.Lemma6Limit
public import AhlbergHoffman.R413.Lowering.Lemma6Main
public import AhlbergHoffman.R413.Network.Animal
public import AhlbergHoffman.R413.Network.Bad
public import AhlbergHoffman.R413.Network.Boundary
public import AhlbergHoffman.R413.Network.Detour
public import AhlbergHoffman.R413.Network.Exterior
public import AhlbergHoffman.R413.Network.Fill
public import AhlbergHoffman.R413.Network.Holes
public import AhlbergHoffman.R413.Network.Prob
public import AhlbergHoffman.R413.Reduction
public import AhlbergHoffman.R413.Travel.Lemma3
public import AhlbergHoffman.R413.Travel.Lemma4
public import AhlbergHoffman.R413.Travel.ShapeProb
public import AhlbergHoffman.R413.Travel.ShortCross
public import AhlbergHoffman.R413.WeightedBK.Basic
public import AhlbergHoffman.R413.WeightedBK.Config
public import AhlbergHoffman.R413.WeightedBK.Quantile

/-!
# Differentiability of the shape norm under A1

The proof that the shape norm of an A1 law is differentiable away from `0`. Every module of
`AhlbergHoffman.R413` is imported here.

* `R413/Corner`, `R413/Reduction`: the transverse one-sided derivatives `a₋, a₊` at `(1, b)`, the
  supporting functionals and their one-sided estimates, and the reduction to excluding a corner.
* `R413/WeightedBK/*`, `R413/Chunk/*`, `R413/GoodScale`: the weighted BK inequality and the chunk
  argument excluding a corner from the good-scale statement.
* `R413/Network/*`: bad vertices, filled sets, holes, the usable set `𝒞`, detours, and the local
  test `U_h`.
* `R413/Travel/*`: travel estimates, for all usable endpoints, and the short crossings.
* `R413/Local/*`: local events and their independence, the finite-range oriented percolation
  estimate, trimming paths to usable vertices.
* `R413/Fast/*`: the site construction and the proof of `lemma5Statement`.
* `R413/Lowering/*`: random lowering, the change of measure, and a consequence of
  `lemma5Statement`.
* `R413/Glue/*`: the events `E(s, n)`, the characteristic scales, and the statement
  `lemma8Statement`.
* `R413/Grid/*`: the grid cells, multiscale entrances and exits, and the proof of
  `lemma8Statement`.

The theorem `differentiableAt_shapeNorm` is
`R413.differentiableAt_of_lemma5_lemma8 R413.lemma5Statement R413.lemma8Statement`.
-/
