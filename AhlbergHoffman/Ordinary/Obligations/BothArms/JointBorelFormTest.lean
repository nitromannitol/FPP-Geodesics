/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import AhlbergHoffman.Ordinary.Obligations.BothArms.JointBorelFormTestAuxEvents

/-!
# The compulsory-common-edge test is jointly Borel in the weights and the form

Source: Part I, Section 11 (both fixed-form tests are jointly Borel in weights and form: for fixed z ≠ 0 the condition dist(ẑ, S_f) ≤ c is closed in f by compact projection of the contact graph; strict thresholds are countable unions of closed tests; the terminal tails, cutoffs, sites, edges and finite words are countable).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The compulsory-common-edge test is jointly Borel in the weights and the form** (Part I, Section 11). Let `φ` be
continuous on `[lo, hi]` with values supporting forms. The set of pairs `(ω, s)` with `s ∈ [lo, hi]` such that for all
finite sets `X`, `Q` of sites there is a bond with both endpoints outside `Q` that, for all late terminals `z` tending to
the contact of `-φ s`, lies on every geodesic walk from every `b ∈ X` to `z` (such walks existing), is measurable in
`Config × ℝ`. -/
theorem measurableSet_compulsoryEdgeTest (μ : PlaneNorm) (lo hi : ℝ) (φ : ℝ → Plane →L[ℝ] ℝ)
    (hφ : ContinuousOn φ (Icc lo hi)) (hφs : ∀ s ∈ Icc lo hi, IsSupporting μ (φ s)) :
    MeasurableSet {p : Config × ℝ | p.2 ∈ Icc lo hi ∧
      ∀ X Q : Finset (ℤ × ℤ), ∃ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) ∧
      ∀ᶠ z in toContact (contactArc μ (-φ p.2)), ∀ b ∈ X, (∃ w : grid.Walk b z, IsGeodesic p.1 w) ∧
        ∀ w : grid.Walk b z, IsGeodesic p.1 w → (e : Sym2 (ℤ × ℤ)) ∈ w.edges} := by
  have hm : Measurable fun p : Config × ℝ => p.2 ∈ Icc lo hi ∧
      ∀ X Q : Finset (ℤ × ℤ), ∃ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) ∧
      (p.2 ∈ Icc lo hi →
        ∀ᶠ z in toContact (contactArc μ (-φ p.2)), ∀ b ∈ X,
          (∃ w : grid.Walk b z, IsGeodesic p.1 w) ∧
          ∀ w : grid.Walk b z, IsGeodesic p.1 w → (e : Sym2 (ℤ × ℤ)) ∈ w.edges) :=
    (measurableSet_setOfPred.mp measurableSet_Icc |>.comp measurable_snd).and
      (Measurable.forall fun X => Measurable.forall fun Q => Measurable.exists fun e =>
        measurable_const.and
          (JointBorelFormTestAux.measurable_gated_eventually μ lo hi φ hφ hφs
            (fun z ω => ∀ b ∈ X, (∃ w : grid.Walk b z, IsGeodesic ω w) ∧
              ∀ w : grid.Walk b z, IsGeodesic ω w → (e : Sym2 (ℤ × ℤ)) ∈ w.edges)
            (JointBorelFormTestAux.measurable_walk_test X e)))
  convert hm.setOf using 1
  ext p
  constructor
  · rintro ⟨hs, hp⟩
    refine ⟨hs, fun X Q => ?_⟩
    obtain ⟨e, he, ht⟩ := hp X Q
    exact ⟨e, he, fun _ => ht⟩
  · rintro ⟨hs, hp⟩
    refine ⟨hs, fun X Q => ?_⟩
    obtain ⟨e, he, ht⟩ := hp X Q
    exact ⟨e, he, ht hs⟩

end AhlbergHoffman.Ordinary
