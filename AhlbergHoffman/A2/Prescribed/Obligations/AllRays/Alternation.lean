/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Core.Ends
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.Faces.Obligations.Order.Quad

/-!
# Alternation at four slopes is impossible
Part III, Section 5.3 ("the four slopes q_1, r(g), q_2, q_+ have alternating low and high members in the dual circle. Lemma quad gives the same opposite pairs physically ... they alternate strictly at level N s ... contradicting Lemma variation").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Alternation at four slopes is impossible** (Part III, Section 5.3). On a configuration with rooted shape,
let four rays have Busemann functions linear to the extreme slopes `qa, ρ, qb, qc` with `SlopeCCW qa ρ qb`,
`SlopeCCW qa qb qc`, and suppose the end order of `ga, gb, gc` agrees with the slope order. Then the Busemann values at
no pair `(y, z)` alternate strictly across a level `t`: low for `ga`, high for `gg`, low for `gb`, high for `gc`. -/
theorem not_alternating_of_slopeCCW (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (ga gg gb gc : ℕ → ℤ × ℤ) (qa ρ qb qc : Plane →L[ℝ] ℝ)
    (hra : ga ∈ rays ω (ga 0)) (hrg : gg ∈ rays ω (gg 0)) (hrb : gb ∈ rays ω (gb 0))
    (hrc : gc ∈ rays ω (gc 0)) (hea : qa ∈ extremeSlopes μ) (heρ : ρ ∈ extremeSlopes μ)
    (heb : qb ∈ extremeSlopes μ) (hec : qc ∈ extremeSlopes μ)
    (hla : BusemannLinearTo ω ga qa) (hlg : BusemannLinearTo ω gg ρ)
    (hlb : BusemannLinearTo ω gb qb) (hlc : BusemannLinearTo ω gc qc)
    (h1 : SlopeCCW qa ρ qb) (h2 : SlopeCCW qa qb qc) (hor : EndsCCW ga gb gc ↔ SlopeCCW qa qb qc)
    (Ba Bg Bb Bc : ℤ × ℤ → ℤ × ℤ → ℝ) (hBa : IsBusemann ω ga Ba) (hBg : IsBusemann ω gg Bg)
    (hBb : IsBusemann ω gb Bb) (hBc : IsBusemann ω gc Bc) (y z : ℤ × ℤ) (t : ℝ) :
    ¬ (Ba y z < t ∧ t < Bg y z ∧ Bb y z < t ∧ t < Bc y z) := by
  obtain ⟨hab, hbg, hag⟩ := PartA.slopeCCW_pairwise_ne h1
  obtain ⟨-, hbc, hac⟩ := PartA.slopeCCW_pairwise_ne h2
  have hgc : ρ ≠ qc := by
    intro e
    subst e
    exact PartA.slopeCCW_not_swap h2 h1
  have hinj : Function.Injective ![qa, ρ, qb, qc] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; simp at hij; simp_all)
  have hgr : ∀ i, ![ga, gg, gb, gc] i ∈ rays ω (![ga, gg, gb, gc] i 0) := by
    intro i
    fin_cases i
    exacts [hra, hrg, hrb, hrc]
  have hre : ∀ i, ![qa, ρ, qb, qc] i ∈ extremeSlopes μ := by
    intro i
    fin_cases i
    exacts [hea, heρ, heb, hec]
  have hlin : ∀ i, BusemannLinearTo ω (![ga, gg, gb, gc] i) (![qa, ρ, qb, qc] i) := by
    intro i
    fin_cases i
    exacts [hla, hlg, hlb, hlc]
  have hB : ∀ i, IsBusemann ω (![ga, gg, gb, gc] i) (![Ba, Bg, Bb, Bc] i) := by
    intro i
    fin_cases i
    exacts [hBa, hBg, hBb, hBc]
  have hq := Faces.quad_orientation μ ω hω ![ga, gg, gb, gc] ![qa, ρ, qb, qc] hgr hre hlin hinj
  have hends : EndsCCW ga gb gc := hor.mpr h2
  rcases hq with hq | hq
  · have h012 : EndsCCW ga gg gb := by
      simpa using (hq 0 1 2).mpr (by simpa using h1)
    have h023 : EndsCCW ga gb gc := hends
    exact PartA.not_busemann_alternate hω.1 (g := ![ga, gg, gb, gc]) hgr h012 h023 hB y z t
  · exfalso
    have h' : SlopeCCW qc qb qa := by simpa using (hq 0 2 3).mp hends
    exact PartA.slopeCCW_not_swap h2 h'.rotate.rotate

end AhlbergHoffman.A2.Prescribed
