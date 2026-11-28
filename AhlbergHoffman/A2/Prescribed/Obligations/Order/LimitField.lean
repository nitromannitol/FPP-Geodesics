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
public import AhlbergHoffman.A2.PartA.MonotoneLimitAuxCocycle

/-!
# The limit field of a monotone sequence
Part III, Section 4.3 ("B(x, y) = lim_i B_{H_i}(x, y) exists ... covariant, additive and dominated; dominated convergence gives E B(0, q) = r(q), so lem:cocycle gives its spatial asymptote"); dominated convergence identifies its deterministic mean with the limit slope.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The limit field of a monotone sequence** (Part III, Section 4.3). Let the slopes
`s n` tend to `r` and let the canonical families `Gs n` of slope `s n` have, almost surely, summable differences of their
Busemann functions at every pair. Then there are measurable Busemann fields `bs n` of the rays `Gs n ω 0` and a measurable
covariant dominated additive field `b` such that almost surely `bs n x y → b x y` at every pair and `b` is spatially
linear to `r`. -/
theorem exists_limit_busemann_field (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ)
    (hlim : Tendsto s atTop (𝓝 r)) (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hGs : ∀ n, IsCanonicalFamily P (Gs n) (s n))
    (hsum : ∀ᵐ ω ∂P, ∀ Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ, (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) →
      ∀ x y : ℤ × ℤ, Summable (fun n => |Bs (n + 1) x y - Bs n x y|)) :
    ∃ (bs : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (b : Config → ℤ × ℤ → ℤ × ℤ → ℝ),
      (∀ n x y, Measurable fun ω => bs n ω x y) ∧ (∀ x y, Measurable fun ω => b ω x y) ∧
      (∀ᵐ ω ∂P, ∀ n, IsBusemann ω (Gs n ω 0) (bs n ω)) ∧
      (∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ, Tendsto (fun n => bs n ω x y) atTop (𝓝 (b ω x y))) ∧
      (∀ᵐ ω ∂P, ∀ z x y : ℤ × ℤ, b (latticeShift z ω) x y = b ω (x + z) (y + z)) ∧
      (∀ᵐ ω ∂P, IsCocycle (b ω) ∧ IsDominated ω (b ω)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun y : ℤ × ℤ => |b ω 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
  classical
  have hex := fun n => AhlbergHoffman.A2.PartA.exists_canonical_busemann_cocycle P hP (hGs n)
  choose bs hbs hbusrec hmean using hex
  have hbusae : ∀ᵐ ω ∂P, ∀ n, IsBusemann ω (Gs n ω 0) (bs n ω) := by
    filter_upwards [ae_all_iff.mpr fun n => (hbusrec n).mono fun ω h => h.1] with ω h n
    exact h n 0
  have hrec : ∀ n, ∀ᵐ ω ∂P, IsRecovering ω (bs n ω) := fun n => (hbusrec n).mono fun ω h => h.2
  have hconv : ∀ᵐ ω ∂P, ∀ x y, ∃ c : ℝ, Tendsto (fun n => bs n ω x y) atTop (𝓝 c) := by
    filter_upwards [hsum, hbusae] with ω hs hb x y
    have hsm := hs (fun n => bs n ω) hb x y
    have hcs : CauchySeq (fun n => bs n ω x y) := by
      refine cauchySeq_of_summable_dist ?_
      refine hsm.congr fun n => ?_
      rw [Real.dist_eq, abs_sub_comm]
    exact cauchySeq_tendsto_of_complete hcs
  obtain ⟨c, hc, -, hclim, hasym, -⟩ :=
    AhlbergHoffman.A2.PartA.exists_environmental_cocycle_limit P hP hbs hrec hconv hmean hlim
  refine ⟨bs, c, fun n x y => (hbs n).measurable x y, hc.measurable, hbusae, hclim, ?_, ?_, hasym⟩
  · exact Eventually.of_forall fun ω z x y => by
      rw [latticeShift_eq_shift]
      exact hc.covariant ω z x y
  · filter_upwards [hc.ae_additive, hc.ae_abs_le] with ω ha hd
    exact ⟨fun x y z => ha x y z, fun x y => hd x y⟩

end AhlbergHoffman.A2.Prescribed
