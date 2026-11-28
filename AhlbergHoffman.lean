/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Main.MidpointProblem
public import AhlbergHoffman.Statements.Main.NoDisjointRaysNoBigeodesic
public import AhlbergHoffman.Statements.Main.CardRays
public import AhlbergHoffman.Statements.Main.AllRaysLinear
public import AhlbergHoffman.Statements.Main.RealizedEq
public import AhlbergHoffman.Statements.Main.UniqueAtSupport
public import AhlbergHoffman.Statements.Main.Ah22
public import AhlbergHoffman.Statements.Main.Ah24
public import AhlbergHoffman.Statements.Main.Ah26
public import AhlbergHoffman.Statements.Main.ExistsIsShapeNorm
public import AhlbergHoffman.Statements.Main.IsShapeNormUnique
public import AhlbergHoffman.Statements.Main.AePosAndExistsUniqueGeodesic
public import AhlbergHoffman.Statements.Main.DifferentiableAtShapeNorm

/-!
# AhlbergHoffman

Lean formalization of results on geodesics and the limit shape of planar first-passage
percolation. This root module imports the statements of the five Section 2 theorems of Ahlberg
and Hoffman, *Random coalescing geodesics in first-passage percolation* (arXiv:1609.02447v2),
under their assumption A1 (independent edge weights on `ℤ²` with a common continuous law and
`E[min(t₁, t₂, t₃, t₄)²] < ∞`), with the shape theorem, the uniqueness of geodesics and the
differentiability of the limit shape. The proofs of the main theorems follow the combined paper
`papers/simplified/Combined/paper.pdf` (Parts I-V), which the comments cite by part and number. The
statements under A2 (`AhlbergHoffman.A2`), on strict convexity
(`AhlbergHoffman.Strict`) and on the absence of bigeodesics under A1 (`AhlbergHoffman.Bigeo`)
are in their own modules, which the library builds as well; `docs/LEAN-STATEMENTS.md` lists all
of them.
-/
