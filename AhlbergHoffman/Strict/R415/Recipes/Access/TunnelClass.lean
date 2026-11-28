/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Links
public import AhlbergHoffman.Strict.R415.Recipes.Access.Tunnels
import Mathlib.Tactic

/-! # The local tunnel class and its internal improvement

The center-label cost is `H(π)`. The internal improvement is
`-u = β⁻¹ min_π H(π)` over physical paths in the closed polygon `D₀`
with the specified endpoint windows; `u = -∞` when no admissible path exists.
The class retains fractional endpoint occurrences,
pauses and repeated traversals; every segment point stays in the polygon.
Its extended infimum is bounded below (monotone cost primitives and nonnegative
physical costs), so its real value is used only when it is finite, and the empty
class gives the reward zero.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Access

/-- The tunnel class between the incoming road `Rm` (nominal window `[a,b]`) and the
outgoing road `Rp` (nominal window `[c,d]`), inside the closed polygon `D`. -/
structure TunnelPath (Rm Rp : ParametrizedWalk) (a b c d : ℝ) (D : Set Plane) where
  leftOccurrence : ℝ
  rightOccurrence : ℝ
  left_mem : Rm.1.2 leftOccurrence ∈ Icc a b
  right_mem : Rp.1.2 rightOccurrence ∈ Icc c d
  path : MetricGraphWalk (Roads.walkPointGraph Rm leftOccurrence)
    (Roads.walkPointGraph Rp rightOccurrence)
  left_in : walkPoint Rm leftOccurrence ∈ D
  right_in : walkPoint Rp rightOccurrence ∈ D
  contained : ∀ (i : Fin (Links.segments path).length) (θ : unitInterval),
    Links.segmentPoint ((Links.segments path).get i) θ ∈ D

variable (h : Plane →L[ℝ] ℝ) (env : Config) (Rm Rp : ParametrizedWalk) (gm gp u₀ v₀ : ℝ)
  {a b c d : ℝ} {D : Set Plane}

/-- The center-label cost: the signed raw occurrence costs of the
two center arms, the physical internal cost corrected by `h`, and the two center
gauges `gm = g₋(x₀)`, `gp = g₊(y₀)` (attachment gauges cancel). -/
def centerLabelCost (q : TunnelPath Rm Rp a b c d D) : ℝ :=
  P2.rawOccurrenceCost h env Rm u₀ q.leftOccurrence +
    ((metricGraphWalkCost env q.path : ℝ) -
      h (walkPoint Rp q.rightOccurrence - walkPoint Rm q.leftOccurrence)) +
    P2.rawOccurrenceCost h env Rp q.rightOccurrence v₀ + gm - gp

theorem monotone_costPrimitive (R : ParametrizedWalk) :
    Monotone (Roads.costPrimitive env R) := by
  refine monotone_int_of_le_succ fun k => ?_
  have h1 := Roads.integerPrimitive_add_one
    (fun k => (env ⟨s(R.1.1 k, R.1.1 (k + 1)), R.2.1 k⟩ : ℝ)) k
  unfold Roads.costPrimitive
  rw [h1]
  exact le_add_of_nonneg_right (NNReal.coe_nonneg _)

theorem centerLabelCost_eq (q : TunnelPath Rm Rp a b c d D) :
    centerLabelCost h env Rm Rp gm gp u₀ v₀ q = (metricGraphWalkCost env q.path : ℝ) +
      Roads.interpolateSequence (Roads.costPrimitive env Rm) q.leftOccurrence -
      Roads.interpolateSequence (Roads.costPrimitive env Rm) u₀ +
      Roads.interpolateSequence (Roads.costPrimitive env Rp) v₀ -
      Roads.interpolateSequence (Roads.costPrimitive env Rp) q.rightOccurrence -
      h (walkPoint Rp v₀ - walkPoint Rm u₀) + gm - gp := by
  simp only [centerLabelCost, P2.rawOccurrenceCost, P2.signedOccurrencePrimitive, map_sub]
  ring

/-- A deterministic-in-the-class lower bound for the center-label cost. -/
def tunnelLowerBound : ℝ :=
  Roads.interpolateSequence (Roads.costPrimitive env Rm) (cutParameter Rm a) -
    Roads.interpolateSequence (Roads.costPrimitive env Rm) u₀ +
    Roads.interpolateSequence (Roads.costPrimitive env Rp) v₀ -
    Roads.interpolateSequence (Roads.costPrimitive env Rp) (P1.lastParameter Rp d) -
    h (walkPoint Rp v₀ - walkPoint Rm u₀) + gm - gp

theorem tunnelLowerBound_le (q : TunnelPath Rm Rp a b c d D) :
    tunnelLowerBound h env Rm Rp gm gp u₀ v₀ (a := a) (d := d) ≤
      centerLabelCost h env Rm Rp gm gp u₀ v₀ q := by
  have hl := Roads.monotone_interpolateSequence (monotone_costPrimitive env Rm)
    ((P1.cutParameter_le_iff Rm a q.leftOccurrence).2 q.left_mem.1)
  have hr := Roads.monotone_interpolateSequence (monotone_costPrimitive env Rp)
    ((P1.le_lastParameter_iff Rp d q.rightOccurrence).2 q.right_mem.2)
  have hp : (0 : ℝ) ≤ (metricGraphWalkCost env q.path : ℝ) := NNReal.coe_nonneg _
  rw [centerLabelCost_eq]
  unfold tunnelLowerBound
  linarith

/-- The extended internal infimum, `⊤` on an empty class. -/
def tunnelInfimum (a b c d : ℝ) (D : Set Plane) : EReal :=
  ⨅ q : TunnelPath Rm Rp a b c d D, (centerLabelCost h env Rm Rp gm gp u₀ v₀ q : EReal)

theorem tunnelInfimum_ne_bot (a b c d : ℝ) (D : Set Plane) :
    tunnelInfimum h env Rm Rp gm gp u₀ v₀ a b c d D ≠ ⊥ := by
  have hle : (tunnelLowerBound h env Rm Rp gm gp u₀ v₀ (a := a) (d := d) : EReal) ≤
      tunnelInfimum h env Rm Rp gm gp u₀ v₀ a b c d D :=
    le_iInf fun q => EReal.coe_le_coe_iff.2 (tunnelLowerBound_le h env Rm Rp gm gp u₀ v₀ q)
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle

theorem tunnelInfimum_le (q : TunnelPath Rm Rp a b c d D) :
    tunnelInfimum h env Rm Rp gm gp u₀ v₀ a b c d D ≤
      (centerLabelCost h env Rm Rp gm gp u₀ v₀ q : EReal) :=
  iInf_le (fun q : TunnelPath Rm Rp a b c d D =>
    (centerLabelCost h env Rm Rp gm gp u₀ v₀ q : EReal)) q

/-- The internal improvement `u = -β⁻¹ min_π H(π)`; for an empty
class the extended infimum is `⊤` and `u = 0`, which gives a zero reward for every
nonnegative charge. -/
def internalImprovement (β : ℝ) (a b c d : ℝ) (D : Set Plane) : ℝ :=
  -(tunnelInfimum h env Rm Rp gm gp u₀ v₀ a b c d D).toReal / β

/-- Minimality: every admissible path has normalized cost at least `-u`. -/
theorem neg_improvement_le {β : ℝ} (hβ : 0 < β) (q : TunnelPath Rm Rp a b c d D) :
    -internalImprovement h env Rm Rp gm gp u₀ v₀ β a b c d D ≤
      centerLabelCost h env Rm Rp gm gp u₀ v₀ q / β := by
  have hmin := tunnelInfimum_le h env Rm Rp gm gp u₀ v₀ q
  have hr := EReal.toReal_le_toReal hmin (tunnelInfimum_ne_bot h env Rm Rp gm gp u₀ v₀ a b c d D)
    (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at hr
  unfold internalImprovement
  rw [neg_div, neg_neg]
  exact div_le_div_of_nonneg_right hr hβ.le

end AhlbergHoffman.Strict.R415.Recipes.Access
