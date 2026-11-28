/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.BasicAux
public import AhlbergHoffman.A2.PartA.TheoremC.LinearityAuxSpatial

/-!
# The line criterion for Busemann linearity

Under the two-point segment estimate, equality of the four signed line values
gives a spatial asymptote for this ray. Conversely, a spatial asymptote fixes all
four values. No shape regularity or probabilistic input is used here.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem theoremC_linearity_criterion
    {ω : Config} {a b : Plane →L[ℝ] ℝ} {w : Z2}
    (hw : 0 < b (toPlane w) - a (toPlane w)) {g : ℕ → Z2}
    (hg : IsRay ω g) (hseg : theoremCSegment ω a b g) :
    (∀ r : Plane →L[ℝ] ℝ, BusemannLinearTo ω g r → ∀ positive upper : Bool,
      theoremCLineValue ω g w positive upper = r (toPlane w)) ∧
    ((∀ positive upper : Bool,
      theoremCLineValue ω g w positive upper = theoremCLineValue ω g w true false) →
      BusemannLinearTo ω g (theoremCSlope a b w (theoremCLineValue ω g w true false))) := by
  have hw0 : w ≠ 0 := by
    intro hw0
    subst w
    simp only [Shape.toPlane_zero, map_zero, sub_self, lt_self_iff_false] at hw
  constructor
  · intro r hr positive upper
    have ht := theoremC_quotient_tendsto_of_linear hg hr hw0 positive
    cases upper
    · exact ht.liminf_eq
    · exact ht.limsup_eq
  · intro heq
    apply theoremC_linear_of_quotient_tendsto hw hg hseg
    intro positive
    have hb := theoremC_quotient_eventually_bounded hg hseg w positive
    have hupper := isBoundedUnder_of_eventually_le
      (hb.mono fun _ hn => (abs_le.mp hn).2)
    have hlower := isBoundedUnder_of_eventually_ge
      (hb.mono fun _ hn => (abs_le.mp hn).1)
    exact tendsto_of_liminf_eq_limsup (heq positive false) (heq positive true) hupper hlower

end AhlbergHoffman.A2.PartA
