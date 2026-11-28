/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.EndsCCW
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Gap dichotomy: shared formulas

Formulas used by the helper lemmas of the gap dichotomy: a total
representative of the Busemann limit, membership in the open end interval of a gap, signed line quotients and their
lower and upper limits, the slope reconstructed from a line value, the sublevel sets of rays, and the two-point segment
estimate. Definitions only; no assumption is bundled.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

-- Literal formulas; intended file: TheoremC/BasicAux.lean.
noncomputable def theoremCBusemann (ω : Config) (g : ℕ → Z2) (x y : Z2) : ℝ :=
  limsup (fun m => (passageTime ω x (g m) : ℝ) - passageTime ω y (g m)) atTop
abbrev theoremCInterior (Ga Gb : Config → Z2 → ℕ → Z2) (ω : Config)
    (g : ℕ → Z2) : Prop :=
  g ∈ rays ω (g 0) ∧ EndsCCW (Ga ω (g 0)) g (Gb ω (g 0))
abbrev theoremCSign (positive : Bool) : ℤ := if positive then 1 else -1
noncomputable def theoremCQuotient (ω : Config) (g : ℕ → Z2) (w : Z2)
    (positive : Bool) (n : ℕ) : ℝ :=
  theoremCBusemann ω g 0 ((theoremCSign positive * (n + 1 : ℕ)) • w) /
    (theoremCSign positive * (n + 1 : ℕ) : ℤ)
noncomputable def theoremCLineValue (ω : Config) (g : ℕ → Z2) (w : Z2)
    (positive upper : Bool) : ℝ :=
  if upper then limsup (theoremCQuotient ω g w positive) atTop
  else liminf (theoremCQuotient ω g w positive) atTop
noncomputable def theoremCSlope (a b : Plane →L[ℝ] ℝ) (w : Z2) (c : ℝ) : Plane →L[ℝ] ℝ :=
  a + ((c - a (toPlane w)) / (b (toPlane w) - a (toPlane w))) • (b - a)
noncomputable def theoremCSublevel (Ga Gb : Config → Z2 → ℕ → Z2) (w : Z2)
    (positive upper : Bool) (q : ℚ) (ω : Config) : Set (ℕ → Z2) :=
  {g | theoremCInterior Ga Gb ω g ∧ theoremCLineValue ω g w positive upper < (q : ℝ)}
abbrev theoremCSegment (ω : Config) (a b : Plane →L[ℝ] ℝ) (g : ℕ → Z2) : Prop :=
  ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ B : Z2 → Z2 → ℝ, IsBusemann ω g B → ∀ x y : Z2,
      (|(x.1 : ℝ)| ≤ (R : ℝ) * n ∧ |(x.2 : ℝ)| ≤ (R : ℝ) * n) →
      (|(y.1 : ℝ)| ≤ (R : ℝ) * n ∧ |(y.2 : ℝ)| ≤ (R : ℝ) * n) →
        min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n ≤ B x y ∧
          B x y ≤ max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n

end AhlbergHoffman.A2.PartA
