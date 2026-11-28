/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.EndSelectorAuxChain

/-!
# Borel selection of an end through every feasible prefix
Part III, Section 2 (lem:collection: "the choices determining the words use finite path enumerations ... least feasible ... These are Borel").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Borel selection of an end through every feasible prefix** (Part III, Section 2). There is a family
`H c` of maps from weights to ends, one for each finite prefix `c` at the origin, with Borel coordinates, such that at
every metric configuration in which the single-level inclusions `J_h ⊆ J_{h+1}` hold for all prescriptions and sites
and at which `c` is feasible (occurs on cofinally many terminals), `H c ω` is an end represented at every vertex,
starting with `c`, and obtained as the joint prefix limit at all sites along one sequence of terminals tending to `F`. -/
theorem exists_borel_endSelector (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (hTmono : Antitone T) (δ : ℝ) (hδ : 0 < δ) :
    ∃ H : (Σ a : ℤ × ℤ, grid.Walk 0 a) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
      (∀ c y l, Measurable fun ω => H c ω y l) ∧
      ∀ ω : Config, IsMetricConfig ω →
        (∀ (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a)),
          (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L →
          ∀ (v : ℤ × ℤ) (J : ℤ → Set Config),
            (∀ h : ℤ, J h = {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in F,
              (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
                ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
              ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
                deletedPassageTime ω {f | f ∈ W.edges} v z}) →
            ∀ h : ℤ, ω ∈ J h → ω ∈ J (h + 1)) →
        ∀ c : Σ a : ℤ × ℤ, grid.Walk 0 a,
          (∃ᶠ z in F, ∃ p : grid.Walk 0 z, IsGeodesic ω p ∧ c.2.length < p.length ∧
            ∀ l ≤ c.2.length, p.getVert l = c.2.getVert l) →
          IsRepresentedEnd ω (H c ω) ∧ (∀ l ≤ c.2.length, H c ω 0 l = c.2.getVert l) ∧
            ∃ ζ : ℕ → ℤ × ℤ, Tendsto ζ atTop F ∧ ∀ (y : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop,
              ∃ p : grid.Walk y (ζ k), IsGeodesic ω p ∧ m < p.length ∧
                ∀ l ≤ m, p.getVert l = H c ω y l := by
  obtain ⟨site, hsite⟩ := exists_surjective_nat (ℤ × ℤ)
  obtain ⟨kidx, hk⟩ : ∃ kidx : ℤ × ℤ → ℕ, ∀ y, site (kidx y) = y :=
    ⟨Function.surjInv hsite, Function.surjInv_eq hsite⟩
  refine ⟨fun c ω y l => endSelEnd F T hT site kidx c ω y l,
    fun c y l => measurable_endSelEnd F T hT site kidx c y l, ?_⟩
  intro ω hω hcl c hc
  exact endSelEnd_spec F T hT hTmono δ hδ site hsite kidx hk ω hω hcl c hc

end AhlbergHoffman.A2.Prescribed
