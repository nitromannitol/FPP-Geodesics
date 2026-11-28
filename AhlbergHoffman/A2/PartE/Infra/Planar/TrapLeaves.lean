/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Trajectory
public import AhlbergHoffman.A2.PartE.Infra.Planar.PocketDefs
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order
public import AhlbergHoffman.A2.PartA.LabelAuxOrder

/-!
# The four-end algebra of the pocket order

* `endsCCW_pocket_order`: the four-end algebra of the pocket order.
-/

@[expose] public section

open Filter Set SimpleGraph

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman.Planar
open AhlbergHoffman.A2.PartB.CornerFlux

/-- The four-end algebra of the pocket order. -/
theorem endsCCW_pocket_order {Ga Gb Gna ep em : ℕ → ℤ × ℤ} (h₁ : EndsCCW ep em Gna)
    (h₂ : EndsCCW Ga ep Gb) (h₃ : EndsCCW Ga em Gb) (h₄ : EndsCCW Gb Gna Ga) :
    EndsCCW Ga ep em ∧ EndsCCW ep em Gb ∧ EndsCCW ep em Ga := by
  have h5 : EndsCCW Ga Gb Gna := h₄.rotate.rotate
  have h6 : EndsCCW Ga ep Gna := PartA.endsCCW_trans h₂ h5
  have h7 : EndsCCW Gna Ga ep := h6.rotate.rotate
  have h8 : EndsCCW Gna ep em := h₁.rotate.rotate
  have h9 : EndsCCW Ga ep em := PartB.Transfer.endsCCW_trans_at_cut h7 h8
  exact ⟨h9, PartB.Transfer.endsCCW_trans_at_cut h9 h₃, h9.rotate⟩

end AhlbergHoffman.A2.PartE
