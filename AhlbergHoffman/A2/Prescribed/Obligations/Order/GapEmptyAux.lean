/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.Faces.Obligations.Order.Quad
public import AhlbergHoffman.A2.Faces.Obligations.Order.SlopeTotal

/-!
# Helpers for gap emptiness

The deterministic core of `gap_end_intervals_empty_extreme` (Part III, Section 5.3),
at one configuration and one root.  Given a gap `(a, b)` of the extreme slopes, an extreme slope `q`
outside the closed arc of the gap, and rays `ga, gb, gq` at the root linear to `a, b, q` which are the
only rays at the root with these slopes and whose order of ends is the order of their slopes, no ray
`g` linear to an extreme slope lies strictly between `ga` and `gb` in the counterclockwise order of ends.
The three cases `ρ = a`, `ρ = b`, `ρ = q` are settled by uniqueness; otherwise the four slopes
`a, ρ, b, q` are pairwise distinct and the opposite-pair test of `lem:quad` applies.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A ray at `x` is a ray at its own starting point. -/
theorem gapEmpty_mem_rays_zero {ω : Config} {x : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω x) :
    h ∈ rays ω (h 0) := by
  rw [hh.1]
  exact hh

/-- **Deterministic core of gap emptiness.** At one configuration of the shape event and one root `x`,
let `(a, b)` be a gap of `E_*`, `q ∈ E_*` outside the closed arc of the gap, `ga, gb, gq` the rays at `x`
that are the unique rays linear to `a, b, q`, with the order of ends of `(ga, gb, gq)` equal to the order of
the slopes `(a, b, q)`. Then no ray `g` at `x` linear to an extreme slope satisfies
`EndsCCW ga g gb`. -/
theorem gapEmpty_not_endsCCW (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    {x : ℤ × ℤ} {a b q ρ : Plane →L[ℝ] ℝ} {ga gb gq g : ℕ → ℤ × ℤ}
    (hab : IsGap (extremeSlopes μ) a b) (hqE : q ∈ extremeSlopes μ) (hqa : q ≠ a) (hqb : q ≠ b)
    (hqs : ¬ SlopeCCW a q b) (hρ : ρ ∈ extremeSlopes μ)
    (hga : ga ∈ rays ω x) (hgb : gb ∈ rays ω x) (hgq : gq ∈ rays ω x) (hg : g ∈ rays ω x)
    (hla : BusemannLinearTo ω ga a) (hlb : BusemannLinearTo ω gb b)
    (hlq : BusemannLinearTo ω gq q) (hlρ : BusemannLinearTo ω g ρ)
    (hua : ∀ h ∈ rays ω x, BusemannLinearTo ω h a → h = ga)
    (hub : ∀ h ∈ rays ω x, BusemannLinearTo ω h b → h = gb)
    (huq : ∀ h ∈ rays ω x, BusemannLinearTo ω h q → h = gq)
    (hord_abq : EndsCCW ga gb gq ↔ SlopeCCW a b q)
    (hord_aqb : EndsCCW ga gq gb ↔ SlopeCCW a q b) :
    ¬ EndsCCW ga g gb := by
  intro hE
  obtain ⟨haE, hbE, hne, hgap⟩ := hab
  by_cases hρa : ρ = a
  · subst hρa
    have hgeq : g = ga := hua g hg hlρ
    subst hgeq
    exact (PartA.endsCCW_pairwise_ne hE).1 rfl
  by_cases hρb : ρ = b
  · subst hρb
    have hgeq : g = gb := hub g hg hlρ
    subst hgeq
    exact (PartA.endsCCW_pairwise_ne hE).2.1 rfl
  by_cases hρq : ρ = q
  · subst hρq
    have hgeq : g = gq := huq g hg hlρ
    subst hgeq
    exact hqs (hord_aqb.1 hE)
  have hSabq : SlopeCCW a b q := by
    rcases Faces.slopeCCW_or_slopeCCW_of_extreme μ a q b haE hqE hbE (Ne.symm hqa) hqb hne with h | h
    · exact absurd h hqs
    · exact h
  have hEabq : EndsCCW ga gb gq := hord_abq.2 hSabq
  have key : ∀ {h : ℕ → ℤ × ℤ}, h ∈ rays ω x → h ∈ rays ω (h 0) := fun hh =>
    gapEmpty_mem_rays_zero hh
  have hinj : Function.Injective ![a, ρ, b, q] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; simp at hij; simp_all [eq_comm])
  have hg4 : ∀ i, ![ga, g, gb, gq] i ∈ rays ω (![ga, g, gb, gq] i 0) := by
    intro i
    fin_cases i
    exacts [key hga, key hg, key hgb, key hgq]
  have hr4 : ∀ i, ![a, ρ, b, q] i ∈ extremeSlopes μ := by
    intro i
    fin_cases i
    exacts [haE, hρ, hbE, hqE]
  have hlin4 : ∀ i, BusemannLinearTo ω (![ga, g, gb, gq] i) (![a, ρ, b, q] i) := by
    intro i
    fin_cases i
    exacts [hla, hlρ, hlb, hlq]
  rcases Faces.quad_orientation μ ω hω ![ga, g, gb, gq] ![a, ρ, b, q] hg4 hr4 hlin4 hinj
    with hfwd | hrev
  · have := hfwd 0 1 2
    simp at this
    exact hgap ρ hρ (this.1 hE)
  · have := hrev 0 2 3
    simp at this
    exact hqs (this.1 hEabq).rotate.rotate

end AhlbergHoffman.A2.Prescribed
