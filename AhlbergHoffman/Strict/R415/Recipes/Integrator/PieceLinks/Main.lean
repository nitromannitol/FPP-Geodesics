/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.Subdivision
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.Crossing
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.Side

/-! # Per-piece link comparisons for extraction

This module collects the subdivision of a lattice path at the walls it meets
(`exists_subdivision`), the link crossing given by a lattice path between consecutive walls
(`exists_crossing_of_lattice_path`), and the numeric side conditions of the plan (`Side`).
-/
