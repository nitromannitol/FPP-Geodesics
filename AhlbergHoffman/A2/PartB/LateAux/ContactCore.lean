/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.ContactCoreAngles
public import AhlbergHoffman.A2.PartB.LateAux.Curve.EndSides
public import AhlbergHoffman.A2.PartA.CyclicOrderAuxPlanar
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import AhlbergHoffman.Infra.RayGlue

/-!
# The lower contact from given lattice rays

If the ray `g` from `v` never met the lower boundary ray `L`, the end order of the digital
`A`-west ray `S`, the ray `r` turned into the open `A`-southwest quadrant, `g` and `L` (all from
the cut of `S` and `L` at their last common vertex) would put `g` both before and after `L`
and `S` in the cyclic order of ends.
-/

@[expose] public section

open Set Filter

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman

theorem isRay_shift {g : ℕ → ℤ × ℤ} (hg : Planar.IsRay Planar.squareLattice g) (m : ℕ) :
    Planar.IsRay Planar.squareLattice (fun n => g (m + n)) :=
  ⟨fun n => by simpa only [Nat.add_assoc] using hg.adj (m + n),
    fun _ _ he => Nat.add_left_cancel (hg.injective he)⟩

theorem endsCCW_congr_right {a r b b' : ℕ → ℤ × ℤ} (h : Coalesce b b') :
    EndsCCW a r b ↔ EndsCCW a r b' := by
  constructor
  · intro ho
    exact ((PartA.endsCCW_congr_coalesce_aux h).mp ho.rotate.rotate).rotate
  · intro ho
    exact ((PartA.endsCCW_congr_coalesce_aux h).mpr ho.rotate.rotate).rotate

theorem endsCCW_congr_mid {a r r' b : ℕ → ℤ × ℤ} (h : Coalesce r r') :
    EndsCCW a r b ↔ EndsCCW a r' b := by
  constructor
  · intro ho
    exact ((PartA.endsCCW_congr_coalesce_aux h).mp ho.rotate).rotate.rotate
  · intro ho
    exact ((PartA.endsCCW_congr_coalesce_aux h).mpr ho.rotate).rotate.rotate
