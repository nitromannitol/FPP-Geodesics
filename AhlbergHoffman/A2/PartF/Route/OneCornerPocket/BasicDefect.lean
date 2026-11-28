/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneCornerPocket

public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Defect bounds on canonical rays

These follow directly from the Busemann specifications
in `IsCanon`, by calibration, additivity and domination.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

theorem Route.F129 : Stmt.F129 := by
  intro P _ _ C hC a r ha hr
  filter_upwards [(hC a ha).2, (hC r hr).2,
    (hC a ha).1.1.2.1, (hC r hr).1.1.2.1] with ω hBa hBr hGa hGr
  intro x y w M₀ hw₁ hw₂ hM
  obtain ⟨i, rfl⟩ := hw₁
  obtain ⟨j, hj⟩ := hw₂
  have hcal₁ := R418.isBusemann_calibration (hBa x) (hGa x).2 (Nat.zero_le i)
  have hcal₂ := R418.isBusemann_calibration (hBr y) (hGr y).2 (Nat.zero_le j)
  rw [(hGa x).1] at hcal₁
  rw [(hGr y).1, hj] at hcal₂
  have hadd₁ := R418.isBusemann_add (hBa x) x y (C.G a ω x i)
  have hadd₂ := R418.isBusemann_add (hBr y) x y (C.G a ω x i)
  have hdom := (abs_le.mp (R418.isBusemann_abs_le (hBa x) y (C.G a ω x i))).2
  have hbound := (abs_le.mp hM).2
  linarith

end AhlbergHoffman.A2.PartF
