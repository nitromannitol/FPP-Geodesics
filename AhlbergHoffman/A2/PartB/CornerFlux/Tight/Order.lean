/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2FourEnds

/-!
# Cyclic order bookkeeping for the fixed barriers

Pure consequences of transitivity and replacement of the circular order of ends:
two barriers bracket a selected end, and an end in their closed interval lies
strictly between the boundary ends.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.CornerFlux

open AhlbergHoffman.A2.PartA

/-- Barriers `Lx, Hx` below and above the selected ends `si < sn < sj` bracket `sn`, and
`Hx, Bb, Lx` is the order for an exterior reference end. -/
theorem barrier_orders {A Bb Lx Hx si sn sj : ℕ → ℤ × ℤ}
    (hLsi : EndsCCW A Lx si) (hHj : EndsCCW sj Hx Bb) (hAH : EndsCCW A Hx Bb)
    (hAsj : EndsCCW A sj Bb) (hsisn : EndsCCW A si sn) (hsnsj : EndsCCW A sn sj) :
    EndsCCW Lx sn Hx ∧ EndsCCW Hx Bb Lx ∧ EndsCCW A Lx Hx := by
  have h1 : EndsCCW A Lx sn := endsCCW_trans hLsi hsisn
  have h2 : EndsCCW A sj Hx :=
    (endsCCW_trans hHj hAsj.rotate).rotate.rotate
  have h3 : EndsCCW A sn Hx := endsCCW_trans hsnsj h2
  have h4 : EndsCCW A Lx Hx := endsCCW_trans h1 h3
  refine ⟨?_, ?_, h4⟩
  · exact endsCCW_replace_third h1.rotate (Or.inr ⟨h4.rotate, h3.rotate⟩)
  · exact endsCCW_trans hAH.rotate h4.rotate.rotate

/-- An end in the closed interval of two interior barriers is interior. -/
theorem endsCCW_of_mem_Icc {A Bb Lx Hx k : ℕ → ℤ × ℤ}
    (hAL : EndsCCW A Lx Bb) (hAH : EndsCCW A Hx Bb) (hLH : EndsCCW A Lx Hx)
    (hk : k = Lx ∨ k = Hx ∨ EndsCCW Lx k Hx) : EndsCCW A k Bb := by
  rcases hk with rfl | rfl | hk
  · exact hAL
  · exact hAH
  · have hLkA : EndsCCW Lx k A := endsCCW_trans hk hLH.rotate
    have hkA : EndsCCW k A Lx := hLkA.rotate
    have hHA : EndsCCW Hx A Lx := hLH.rotate.rotate
    have hkHA : EndsCCW k Hx A :=
      endsCCW_replace_third hk.rotate (Or.inr ⟨hkA, hHA⟩)
    exact endsCCW_trans hkHA.rotate.rotate hAH

end AhlbergHoffman.A2.PartB.CornerFlux
