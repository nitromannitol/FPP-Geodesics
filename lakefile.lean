/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
import Lake

open Lake DSL

package AhlbergHoffman

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

-- Lattice first-passage percolation infrastructure (release of 31 October 2026), same Mathlib pin.
require FPPVariance from git
  "https://github.com/nitromannitol/FPP-variance.git" @ "cfe58d1d241d86bd831c2e1b3c61273200fb780b"

-- The Ahlberg–Hoffman Section 2 theorems under assumption A1.
@[default_target]
lean_lib AhlbergHoffman where
  globs := #[.andSubmodules `AhlbergHoffman]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

-- Build-time checks of the strict closure (the closure probe and the elaborated-type audits). They run
-- `run_meta` code when compiled, so they are not in the default target: build them with
-- `lake build AhlbergHoffmanTools`. `scripts/closure_status.py` builds its own copy of the probe.
lean_lib AhlbergHoffmanTools where
  globs := #[.submodules `AhlbergHoffmanTools]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

-- The Mathlib-only comparator challenges and their solutions, one directory per main theorem.
lean_lib AhlbergHoffmanAudit where
  globs := #[.submodules `AhlbergHoffmanAudit]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]
