/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.LinkChargeAuxLabels

/-!
# The link charge bound
Part IV, Section 6 ("Each spatial link is charged by at most one pair per cell ... nonclosing differences in disjoint blocks of one cyclic list ... Their sum on the link is at most 4T(x_t, x_{t+1}) by Lemma lem:variation").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **The link charge bound** (Part IV, Section 6). On a metric configuration let
`gf c, gf' c` be the forward arms and `gb c, gb' c` the backward arms of two lines with forward directions `u c, u' c`
(backward `-u c, -u' c`) in the open half circle `{⟨n, u⟩ > 0}` whose slopes lie in an interval `[lo c, hi c]`, the
intervals being pairwise disjoint and the two slopes of a pair distinct. Then for every pair of sites `x, y` the total
`Σ_c (|B_{gf' c} - B_{gf c}| + |B_{gb' c} - B_{gb c}|)(x, y)` is at most `4 T(x, y)`. -/
theorem sum_abs_busemann_pairs_le (ω : Config) (hω : IsMetricConfig ω) (n : ℤ × ℤ) (hn : n ≠ 0)
    (σ : Plane → ℝ) (hσ : ∀ w, σ w = inner ℝ (toPlane (-n.2, n.1)) w / inner ℝ (toPlane n) w)
    {ι : Type} [Fintype ι] (gf gf' gb gb' : ι → ℕ → ℤ × ℤ)
    (Bf Bf' Bb Bb' : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (u u' : ι → Plane)
    (hgf : ∀ c, gf c ∈ rays ω (gf c 0)) (hgf' : ∀ c, gf' c ∈ rays ω (gf' c 0))
    (hgb : ∀ c, gb c ∈ rays ω (gb c 0)) (hgb' : ∀ c, gb' c ∈ rays ω (gb' c 0))
    (hBf : ∀ c, IsBusemann ω (gf c) (Bf c)) (hBf' : ∀ c, IsBusemann ω (gf' c) (Bf' c))
    (hBb : ∀ c, IsBusemann ω (gb c) (Bb c)) (hBb' : ∀ c, IsBusemann ω (gb' c) (Bb' c))
    (hdf : ∀ c, dir (gf c) = {u c}) (hdf' : ∀ c, dir (gf' c) = {u' c})
    (hdb : ∀ c, dir (gb c) = {-(u c)}) (hdb' : ∀ c, dir (gb' c) = {-(u' c)})
    (hpos : ∀ c, 0 < inner ℝ (toPlane n) (u c) ∧ 0 < inner ℝ (toPlane n) (u' c))
    (lo hi : ι → ℝ)
    (hin : ∀ c, lo c ≤ σ (u c) ∧ σ (u c) ≤ hi c ∧ lo c ≤ σ (u' c) ∧ σ (u' c) ≤ hi c)
    (hne : ∀ c, σ (u c) ≠ σ (u' c)) (hdisj : ∀ c c', c ≠ c' → hi c < lo c' ∨ hi c' < lo c)
    (x y : ℤ × ℤ) :
    ∑ c, (|Bf' c x y - Bf c x y| + |Bb' c x y - Bb c x y|) ≤ 4 * (passageTime ω x y : ℝ) := by
  exact linkCharge_labels_le ω hω n hn σ hσ gf gf' gb gb' Bf Bf' Bb Bb' u u' hgf hgf' hgb hgb'
    hBf hBf' hBb hBb' hdf hdf' hdb hdb' hpos lo hi hin hne hdisj x y

end AhlbergHoffman.A2.EndBoundary
