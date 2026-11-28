/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.PartA.GapCountAux
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.FixedSlope
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.CyclicOrder
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.SlopeSetEq
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.CanonicalAllRoots
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.GapOutside
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.GapEmptyAux

/-!
# Gap emptiness
Part III, Section 5.3 (subsec:grid, gap conclusion for the realized set).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Gap emptiness** (Part III, Section 5.3). For canonical families at the endpoints of every
gap of `E_*`, almost surely no ray at any root lies strictly between the two endpoint rays in the counterclockwise
order of ends. -/
theorem gap_end_intervals_empty_extreme (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (extremeSlopes μ) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (extremeSlopes μ) a b →
      ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x) := by
  classical
  set Gaps : Set ((Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ)) :=
    {ab | IsGap (extremeSlopes μ) ab.1 ab.2} with hGaps
  have hGapsC : Gaps.Countable :=
    A2.PartA.countable_isGap_of_supporting (extremeSlopes μ) μ
      (fun r hr => isSupporting_of_mem_extremeSlopes μ r hr)
  have : Countable Gaps := hGapsC.to_subtype
  -- an extreme slope outside the closed arc of each gap
  have hq : ∀ ab : Gaps, ∃ q ∈ extremeSlopes μ, q ≠ ab.1.1 ∧ q ≠ ab.1.2 ∧
      ¬ SlopeCCW ab.1.1 q ab.1.2 := fun ab =>
    exists_extremeSlope_outside_gap μ ab.1.1 ab.1.2 ab.2
  choose q hqE hqa hqb hqs using hq
  -- the countable set of endpoints and outside slopes
  set Ends : Set (Plane →L[ℝ] ℝ) := Prod.fst '' Gaps ∪ Prod.snd '' Gaps with hEnds
  have hEndsC : Ends.Countable := (hGapsC.image _).union (hGapsC.image _)
  set S : Set (Plane →L[ℝ] ℝ) := Ends ∪ Set.range q with hS
  have hSC : S.Countable := hEndsC.union (Set.countable_range q)
  have hEndsE : Ends ⊆ extremeSlopes μ := by
    rintro r (⟨ab, hab, rfl⟩ | ⟨ab, hab, rfl⟩)
    · exact hab.1
    · exact hab.2.1
  have hSE : S ⊆ extremeSlopes μ := by
    rintro r (hr | ⟨ab, rfl⟩)
    · exact hEndsE hr
    · exact hqE ab
  -- families: the given `G` at endpoints, a canonical family elsewhere
  have hslope : slopeSet P = extremeSlopes μ := slopeSet_eq_extremeSlopes P hP μ hμ
  let Gc : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ := fun r =>
    if h : ∃ H : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P H r then h.choose else G r
  let G' : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ := fun r =>
    if r ∈ Ends then G r else Gc r
  have hG'End : ∀ r ∈ Ends, G' r = G r := fun r hr => by simp [G', hr]
  have hcan : ∀ r ∈ S, IsCanonicalFamily P (G' r) r := by
    intro r hr
    by_cases hrE : r ∈ Ends
    · rw [hG'End r hrE]
      rcases hrE with ⟨ab, hab, rfl⟩ | ⟨ab, hab, rfl⟩
      · exact (hG ab.1 ab.2 hab).1
      · exact (hG ab.1 ab.2 hab).2
    · have hrx : r ∈ extremeSlopes μ := hSE hr
      have hex : ∃ H : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P H r := by
        have : r ∈ slopeSet P := hslope ▸ hrx
        exact this
      have h1 : G' r = Gc r := by simp [G', hrE]
      have h2 : Gc r = hex.choose := by
        simp only [Gc]
        split
        · rfl
        · contradiction
      rw [h1, h2]
      exact hex.choose_spec
  -- the almost sure events
  have h16 : ∀ᵐ ω ∂P, ∀ r ∈ S, ∀ x : ℤ × ℤ, BusemannLinearTo ω (G' r ω x) r :=
    (ae_ball_iff hSC).2 fun r hr =>
      isCanonicalFamily_busemannLinearTo P (G' r) r (hcan r hr)
  have hrays : ∀ᵐ ω ∂P, ∀ r ∈ S, ∀ x : ℤ × ℤ, G' r ω x ∈ rays ω x :=
    (ae_ball_iff hSC).2 fun r hr => (hcan r hr).1.2.1
  have h07 : ∀ᵐ ω ∂P, ∀ r ∈ S, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, BusemannLinearTo ω g r →
      g = G' r ω v :=
    (ae_ball_iff hSC).2 fun r hr =>
      fixed_slope_uniqueness_extreme P hP μ hμ r (hSE hr) (G' r) (hcan r hr)
  have h10 := cyclic_order_extreme P hP μ hμ S hSC hSE G' hcan
  filter_upwards [A2.ae_isShapeConfig P hP hμ, ae_rays_busemannLinear_extreme P hP μ hμ, h16,
    hrays, h07, h10] with ω hω h03 hlin hray huniq hord
  intro a b hab x g hg
  have hmem : (a, b) ∈ Gaps := hab
  have haEnds : a ∈ Ends := Or.inl ⟨(a, b), hmem, rfl⟩
  have hbEnds : b ∈ Ends := Or.inr ⟨(a, b), hmem, rfl⟩
  have hqS : q ⟨(a, b), hmem⟩ ∈ S := Or.inr ⟨_, rfl⟩
  have haS : a ∈ S := Or.inl haEnds
  have hbS : b ∈ S := Or.inl hbEnds
  obtain ⟨ρ, hρ, hlρ, -⟩ := h03 x g hg
  have hGa : G a ω x = G' a ω x := by rw [hG'End a haEnds]
  have hGb : G b ω x = G' b ω x := by rw [hG'End b hbEnds]
  rw [hGa, hGb]
  exact gapEmpty_not_endsCCW μ ω hω hab (hqE ⟨(a, b), hmem⟩) (hqa ⟨(a, b), hmem⟩)
    (hqb ⟨(a, b), hmem⟩) (hqs ⟨(a, b), hmem⟩) hρ (hray a haS x) (hray b hbS x)
    (hray _ hqS x) hg (hlin a haS x) (hlin b hbS x) (hlin _ hqS x) hlρ
    (fun h hh hl => huniq a haS x h hh hl) (fun h hh hl => huniq b hbS x h hh hl)
    (fun h hh hl => huniq _ hqS x h hh hl)
    (hord x a haS b hbS _ hqS) (hord x a haS _ hqS b hbS)

end AhlbergHoffman.A2.Prescribed
