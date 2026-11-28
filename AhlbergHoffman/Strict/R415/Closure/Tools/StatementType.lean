/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Lean

/-! `closure_statement% @lemma` expands to that declaration's full type.
It keeps dependencies explicit as ordinary lemma premises, without an input
structure or a handwritten copy of the lemma's statement. -/

public meta section
open Lean Meta Elab Term
elab "closure_statement% " t:term : term => do
  let e ← elabTerm t none
  instantiateMVars (← inferType e)
