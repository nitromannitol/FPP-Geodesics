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
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.MonotoneVariation
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.LimitField
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.DiagonalTerminals
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.LimitStabilization
public import AhlbergHoffman.A2.Faces.Obligations.Collection.LateDifferences
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.Sequence

/-!
# The limit family of a monotone sequence of canonical families
Part III, Section 4.3 (subsec:means: the limit family of a monotone sequence of canonical families).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The limit family of a monotone sequence of canonical families** (Part III, Section 4.3). Let `s n` be extreme slopes moving monotonically towards `r` in the dual circle and converging to `r`;
let `Gs n` be canonical families of slope `s n`, agreeing almost surely when their slopes agree, each of which is the
prefix limit of the geodesics to a deterministic sequence of terminals `z n k` (which lie eventually in `S n`, a set of
sites of norm at least `n`). Then there are a canonical family `G` of slope `r` and a deterministic sequence of terminals
`ζ n ∈ S n` such that almost surely the geodesics to `ζ n` converge in prefixes to `G ω x` at every root, `Gs n ω x → G ω x`
at every root, and the Busemann functions `Bs n`, `B` of `Gs n ω 0`, `G ω 0` agree at every pair for all large `n`. -/
theorem exists_coalescingFamily_of_monotone_slopes (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (s : ℕ → Plane →L[ℝ] ℝ)
    (r : Plane →L[ℝ] ℝ) (hs : ∀ n, s n ∈ extremeSlopes μ) (hr : r ∈ extremeSlopes μ)
    (hmono : (∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n))
    (hlim : Tendsto s atTop (𝓝 r)) (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hGs : ∀ n, IsCanonicalFamily P (Gs n) (s n))
    (hrep : ∀ n m : ℕ, s n = s m → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Gs n ω x = Gs m ω x)
    (z : ℕ → ℕ → ℤ × ℤ) (S : ℕ → Set (ℤ × ℤ))
    (hSesc : ∀ n, ∀ w ∈ S n, (n : ℤ) ≤ max |w.1| |w.2|) (hzS : ∀ n, ∀ᶠ k in atTop, z n k ∈ S n)
    (hz : ∀ n, ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (z n k),
      IsGeodesic ω p ∧ m < p.length ∧ ∀ l ≤ m, p.getVert l = Gs n ω x l) :
    ∃ (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ζ : ℕ → ℤ × ℤ), IsCanonicalFamily P G r ∧
      (∀ n, ζ n ∈ S n) ∧ ∀ᵐ ω ∂P,
        (∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ n in atTop, ∃ p : grid.Walk x (ζ n), IsGeodesic ω p ∧
          m < p.length ∧ ∀ l ≤ m, p.getVert l = G ω x l) ∧
        (∀ x : ℤ × ℤ, Tendsto (fun n => Gs n ω x) atTop (𝓝 (G ω x))) ∧
        ∃ (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
          (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) ∧ IsBusemann ω (G ω 0) B ∧
          ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y := by
  classical
  have hmet : ∀ᵐ ω ∂P, IsMetricConfig ω := ae_isMetricConfig P hP
  -- Step 1: summability of the Busemann differences along the sequence.
  have hsum := ae_summable_busemann_diff_of_monotone P hP μ hμ s r hs hr hmono Gs hGs hrep
  have hsum' : ∀ᵐ ω ∂P, ∀ Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ,
      (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) →
        ∀ x y : ℤ × ℤ, Summable (fun n => |Bs (n + 1) x y - Bs n x y|) := by
    filter_upwards [hsum] with ω hω Bs hBs x y using (hω Bs hBs x y).1
  -- Step 2: the limit field.
  obtain ⟨bs, b, hbsm, hbm, hbsB, hbslim, hbcov, -, hblin⟩ :=
    exists_limit_busemann_field P hP s r hlim Gs hGs hsum'
  -- Step 3: the families `Gs n` are almost surely represented ends; late differences.
  have hrepEnd : ∀ n, ∀ᵐ ω ∂P, IsRepresentedEnd ω (Gs n ω) := fun n => by
    obtain ⟨-, hray, -, hcoal⟩ := (hGs n).1
    filter_upwards [hray, hcoal] with ω h1 h2 using ⟨h1, h2⟩
  have hrepEnd' : ∀ᵐ ω ∂P, ∀ n, IsRepresentedEnd ω (Gs n ω) := ae_all_iff.2 hrepEnd
  have hlate : ∀ n, ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ, ∀ᶠ k in atTop,
      (passageTime ω x (z n k) : ℝ) - passageTime ω y (z n k) = bs n ω x y := by
    intro n
    filter_upwards [hmet, hrepEnd n, hbsB, hz n] with ω hω hR hB hzn x y
    exact AhlbergHoffman.A2.Faces.eventually_passageTime_sub_eq_busemann ω hω (Gs n ω) hR
      (bs n ω) (hB n) (fun k => z n k) hzn x y
  -- Step 4: deterministic terminals along which the differences converge to `b`.
  obtain ⟨ζ, hζS, hζlim⟩ := exists_terminals_tendsto_limit P bs b hbsm hbslim z S hzS hlate
  have hζesc : Tendsto (fun i => max |(ζ i).1| |(ζ i).2|) atTop atTop :=
    tendsto_atTop_mono (fun n => hSesc n _ (hζS n)) tendsto_natCast_atTop_atTop
  -- Step 5: the limit family from the deterministic sequence of terminals.
  obtain ⟨G, hG, hGB⟩ := exists_coalescingFamily_of_tendsto P hP ζ hζesc b hbm hbcov hζlim
  have hGrep : ∀ᵐ ω ∂P, IsRepresentedEnd ω (G ω) := by
    obtain ⟨-, hray, -, hcoal⟩ := hG
    filter_upwards [hray, hcoal] with ω h1 h2 using ⟨h1, h2⟩
  refine ⟨G, ζ, ⟨hG, ?_⟩, hζS, ?_⟩
  · filter_upwards [hGB, hblin] with ω hω hl
    exact ⟨b ω, hω.1, hl⟩
  -- Step 6: stabilization on the metric event.
  · filter_upwards [hmet, hrepEnd', hGrep, hGB, hbsB, hbslim] with ω hmω hHs hH hGBω hBs hlimω
    obtain ⟨hst1, hst2⟩ := tendsto_family_and_eventually_eq_busemann ω hmω (fun n => Gs n ω)
      (G ω) hHs hH (fun n => bs n ω) (b ω) hBs hGBω.1 hlimω
    exact ⟨hGBω.2, hst1, fun n => bs n ω, b ω, hBs, hGBω.1, hst2⟩

end AhlbergHoffman.A2.Prescribed
